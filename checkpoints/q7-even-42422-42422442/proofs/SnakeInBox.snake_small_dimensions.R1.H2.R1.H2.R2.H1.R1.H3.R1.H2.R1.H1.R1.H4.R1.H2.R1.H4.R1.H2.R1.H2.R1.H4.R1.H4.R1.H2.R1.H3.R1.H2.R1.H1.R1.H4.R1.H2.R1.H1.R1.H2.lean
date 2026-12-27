import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s20577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368640737296) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 7010393326728413020168) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712329) (lf 882809985133166648) (lf 1712329) (lf 1712329)) (lf 8523800639)) (node (node (lf 7379454317793297612932) (lf 819749693805658140) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381381648) (lf 738667308461096972) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 761883) (lf 3162419)) (node (node (lf 12013756563) (lf 9371783751342576058408) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 765693303735009300) (lf 35738356244535) (lf 35738356244535)) (lf 16577798375) (lf 3342709)) (node (node (lf 8191075032088930599054) (lf 123159530176596) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 846766897147379748) (lf 5302198343) (lf 5302198343)) (lf 1990771) (lf 878307491728326696))) (node (node (node (lf 1089541) (lf 136349106503696) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 738665109437841416) (lf 26941055131661) (lf 26941055131661)) (lf 102762089264516544363790356) (lf 3227907)) (node (node (lf 9887652990688889487364) (lf 1008908577555300380) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407757334) (lf 882782497342357516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 778271) (lf 3408193)) (node (node (lf 3691241495) (lf 139649520484396) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117047) (lf 90170691289124) (lf 140200686117047) (lf 140200686117047)) (lf 15638257833) (lf 9663963152)) (node (node (lf 1008894837821472912) (lf 9371954898024021098554) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128106595131529) (lf 801734195516145706) (lf 128106595131529) (lf 128106595131529)) (lf 16443547861) (lf 12483584058))) (node (node (node (lf 13221601413) (lf 9150296712871999160344) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 936823494652854280) (lf 59926403915789) (lf 59926403915789)) (lf 2023641) (lf 3375389)) (node (node (lf 7600770206283894702214) (lf 8264916051025648255006) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11511056563710617518104) (lf 765699907113009166) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 942187) (lf 3424597)) (node (node (lf 88520954929289) (lf 9150539918246993887276) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592317) (lf 114359947362352) (lf 4362592317) (lf 4362592317)) (lf 16846250155) (lf 1116982327987077144)) (node (node (lf 774711505958748292) (lf 9371954912317672259668) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13960298692) (lf 9003056036550084984874) (lf 13960298692) (lf 13960298692)) (lf 2039929) (lf 954870335600754742))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (node (lf 12819161231) (lf 8560226073697495678984) (lf 12819161231) (lf 12819161231)) (lf 6510288921) (lf 3309861)) (node (node (lf 114908697059465) (lf 7822320294045380313118) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010609527555859234970) (lf 855762001774231566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7315693605) (lf 3211625)) (node (node (lf 12550627475) (lf 116560715481146) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 801730896981262372) (lf 614467) (lf 614467)) (lf 1958123) (lf 878296495940796446)) (node (node (lf 31338833174565) (lf 14965735472) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191291231262545068174) (lf 1071960072789655600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056435) (lf 1144024269602144328)))) (node (node (node (node (lf 1138821) (lf 9371702673355143708688) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 7674485120582419595272) (lf 1400875) (lf 1400875)) (node (lf 1712273) (lf 8781505966376422457404) (lf 1712273) (lf 1712273)) (lf 1148555360443678942)) (node (node (lf 2885787659) (lf 1116987273641295900) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 747674507178983436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 2056415) (lf 3211577)) (node (node (lf 10182981044251920580612) (lf 8265096200508301541416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956087) (lf 855765297221992468) (lf 69823350956087) (lf 69823350956087)) (lf 16040911015) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 139653010145376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 6936741474914936373286) (lf 13893165191) (lf 13893165191)) (lf 16577880243) (lf 13087637548))) (node (node (node (lf 1409392645) (lf 9371783738148436525072) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 747672308692598792) (lf 59926403964965) (lf 59926403964965)) (lf 972894631594852500) (lf 3326217)) (node (node (lf 11611021453) (lf 1008911876090232860) (lf 11611021453) (lf 11611021453)) (node (lf 1107989974220161174) (lf 846753699786588172) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1826975) (lf 3260741)) (node (node (lf 12282175639) (lf 8264961094718503436332) (lf 12282175639) (lf 12282175639)) (node (lf 12819325111) (lf 91270202916902) (lf 12819325111) (lf 12819325111)) (lf 16712016073) (lf 878307490117713936)) (node (node (lf 303139) (lf 9150512907644345892928) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 882798990016774186) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8121147447) (lf 13423370312))) (node (node (node (lf 7231862348606289805445) (lf 6715389545532692463640) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 7674647250169005228040) (lf 103915460059277) (lf 103915460059277)) (lf 2023647) (lf 3490077)) (node (node (lf 26939175854089) (lf 102265185058846) (lf 26939175854089) (lf 26939175854089)) (node (lf 33539064487979) (lf 6936714440123032567822) (lf 33539064487979) (lf 33539064487979)) (lf 1990885) (lf 3539287)) (node (node (lf 720660063086346376) (lf 9372062976718496792620) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222010417) (lf 103364830920760) (lf 35738222010417) (lf 35738222010417)) (lf 1639370194860933164) (lf 107213926793244)) (node (node (lf 1026915284114751620) (lf 122606285078542) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13960249484) (lf 855781789896425520) (lf 13960249484) (lf 13960249484)) (lf 113643491687329514818043960) (lf 1008908582051905594))) (node (node (node (lf 40134926082057) (lf 9150449835259330035736) (lf 40134926082057) (lf 40134926082057)) (node (lf 104465014505614) (lf 6936615359831718608908) (lf 104465014505614) (lf 104465014505614)) (lf 15101272277) (lf 3227943)) (node (node (lf 114909770817677) (lf 9371954882630858309662) (lf 114909770817677) (lf 114909770817677)) (node (lf 1548349) (lf 87970862727188) (lf 1548349) (lf 1548349)) (lf 16443580645) (lf 3178861)) (node (node (lf 10478020865789331144716) (lf 109964048269376) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1613893) (lf 90167201628196) (lf 1613893) (lf 1613893)) (lf 17114718415) (lf 878301993499017246)) (node (node (lf 31338833174537) (lf 122608297689136) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712209) (lf 104460852903984) (lf 1712209) (lf 1712209)) (lf 17114816747) (lf 1144037461594194016)))) (node (node (node (node (lf 1138823) (lf 9150359758868735950864) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 666607514862911496) (lf 12550774955) (lf 12550774955)) (node (lf 696403) (lf 1071960072790048828) (lf 696403) (lf 696403)) (lf 8523817057)) (node (node (lf 10403029131) (lf 12885426204) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376418857106) (lf 765688906225369100) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2056347) (lf 3359035)) (node (node (lf 116558434312338) (lf 100067101294636) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823216705567) (lf 855765297222058004) (lf 69823216705567) (lf 69823216705567)) (lf 66527500509225) (lf 3383707)) (node (node (lf 106113677910161) (lf 9150539923744552026166) (lf 106113677910161) (lf 106113677910161)) (node (lf 40136939708425) (lf 846767993437749286) (lf 40136939708425) (lf 40136939708425)) (lf 1675405039932162148) (lf 900827139401121836))) (node (node (node (lf 4630683653) (lf 9371846788543219826704) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 765686706665242632) (lf 33538393350181) (lf 33538393350181)) (lf 729159) (lf 3375377)) (node (node (lf 43432789811215) (lf 1144037459110920220) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737953558553) (lf 7674692288364302270476) (lf 35737953558553) (lf 35737953558553)) (lf 123709958062240) (lf 3424585)) (node (node (lf 12282159239) (lf 8264979109117012951084) (lf 12282159239) (lf 12282159239)) (node (lf 17114325179) (lf 882798996190953514) (lf 17114325179) (lf 17114325179)) (lf 9150634525732254580904) (lf 1144021517400522768)) (node (node (lf 1351843) (lf 9150593972437638709312) (lf 1351843) (lf 1351843)) (node (lf 12175328513094792527882) (lf 801734195918815274) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17114800375) (lf 15033720928))) (node (node (node (lf 4764852231) (lf 9150359763266782461976) (lf 4764852231) (lf 4764852231)) (node (lf 103365704237196) (lf 7231970428395444469768) (lf 103365704237196) (lf 103365704237196)) (lf 2023575) (lf 3440927)) (node (node (lf 44533509398537) (lf 116558836432926) (lf 44533509398537) (lf 44533509398537)) (node (lf 94905178115550791936065562) (lf 6936741461720796839950) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1990891) (lf 3539291)) (node (node (lf 972865490711117960) (lf 113261912113206) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11806208975238779568176) (lf 6936723459416915230756) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1957999) (lf 107214597963804)) (node (node (lf 10847144912192706764834) (lf 14966587440) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 61028197556295) (lf 104457765847088) (lf 61028197556295) (lf 61028197556295)) (lf 136905708437736) (lf 900827140743299136))) (node (node (node (lf 84122371432583) (lf 9372062965723380514840) (lf 84122371432583) (lf 84122371432583)) (node (lf 130854635749518) (lf 7010429357724455305228) (lf 130854635749518) (lf 130854635749518)) (lf 15101272265) (lf 3195179)) (node (node (lf 936836693155233928) (lf 102265856147496) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738221912093) (lf 855771900063236116) (lf 35738221912093) (lf 35738221912093)) (lf 16443547813) (lf 3211631)) (node (node (lf 10478164998020038557708) (lf 136352327729216) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14295834821) (lf 7010564478907416199204) (lf 14295834821) (lf 14295834821)) (lf 17114718415) (lf 1116979577059827742)) (node (node (lf 26940786647049) (lf 104459175182392) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750363153) (lf 130849266565168) (lf 53331750363153) (lf 53331750363153)) (lf 16846332093) (lf 7084234350616960499728)))) (node (node (node (node (lf 1597579) (lf 105562780467216) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 765699906710355976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728659) (lf 1099005860212736104) (lf 1728659) (lf 1728659)) (lf 211114689232960)) (node (node (lf 13624500363) (lf 15033171996) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 801717702841729036) (lf 31339772796967) (lf 31339772796967)) (lf 6241820701) (lf 3244349)) (node (node (lf 1677910035) (lf 113261241024556) (lf 1677910035) (lf 1677910035)) (node (lf 106115691405495) (lf 7231979442191768993812) (lf 106115691405495) (lf 106115691405495)) (lf 13282196222757367775272) (lf 3211649)) (node (node (lf 123705863905425) (lf 7600923351756606799930) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259970569) (lf 8560136018197622521894) (lf 57729259970569) (lf 57729259970569)) (lf 16443662549) (lf 1008913530458210348))) (node (node (node (lf 11074084997) (lf 1116976278524887064) (lf 11074084997) (lf 11074084997)) (node (lf 59927477755949) (lf 74770549178376) (lf 59927477755949) (lf 59927477755949)) (lf 581655) (lf 3375385)) (node (node (lf 10671497359) (lf 94568603549726) (lf 10671497359) (lf 10671497359)) (node (lf 35737953443865) (lf 855760902262603788) (lf 35737953443865) (lf 35737953443865)) (lf 876645) (lf 3457359)) (node (node (lf 10330573011789929414664) (lf 9150485875051465343020) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551833759) (lf 10737877040) (lf 140200551833759) (lf 140200551833759)) (lf 7449960491) (lf 878301993096364056)) (node (node (lf 24741763391493) (lf 9371900862525073948744) (lf 24741763391493) (lf 24741763391493)) (node (lf 15772278987) (lf 8560136020396645777450) (lf 15772278987) (lf 15772278987)) (lf 16577880247) (lf 17046986878))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (node (lf 16040419495) (lf 7674701293364533772296) (lf 16040419495) (lf 16040419495)) (lf 5973385289) (lf 3178789)) (node (node (lf 10035389090457605734408) (lf 9150404802561591132190) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916399648923) (lf 7231970431693979353102) (lf 103916399648923) (lf 103916399648923)) (lf 7315726437) (lf 3440993)) (node (node (lf 3959676955) (lf 139650191573046) (lf 3959676955) (lf 3959676955)) (node (lf 106115624304800) (lf 765702100364902436) (lf 106115624304800) (lf 106115624304800)) (lf 1648386740300103758) (lf 116561319460892)) (node (node (lf 12282290311) (lf 1004407181514620964) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929432590) (lf 882808885621522480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905574121688) (lf 1144021520621748288))) (node (node (node (lf 110512261243017) (lf 864783491727163420) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416572945) (lf 87970325856268) (lf 35737416572945) (lf 35737416572945)) (lf 14564270233) (lf 3211569)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 738671706507608084) (lf 12685107373) (lf 12685107373)) (lf 7047274535) (lf 3482023)) (node (node (lf 10551960982613777399822) (lf 136352864600136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 90167201693732) (lf 117111478853765) (lf 117111478853765)) (lf 15973810384) (lf 1144021518340046878)) (node (node (lf 57728185999369) (lf 122608298065982) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027448465) (lf 855781792983531570) (lf 14027448465) (lf 14027448465)) (lf 16779215036) (lf 864770297587531792))))) (node (node (node (node (node (lf 90119) (lf 7084306408210998558736) (lf 90119) (lf 90119)) (node (lf 92919873962120) (lf 7674476113383164837896) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027399313) (lf 104460852903992) (lf 14027399313) (lf 14027399313)) (lf 8523735103)) (node (node (lf 7379454317793767399558) (lf 837764092583575580) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11215908654132547092496) (lf 6936714439023520940044) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 680011) (lf 3195187)) (node (node (lf 7748434236364146507923) (lf 8265006128515753967656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244511) (lf 765693304271880212) (lf 35738356244511) (lf 35738356244511)) (lf 15638257863) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 136353669906516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893181639) (lf 8781496945983028166692) (lf 13893181639) (lf 13893181639)) (lf 7852679219) (lf 900827139132686376))) (node (node (node (lf 1409359877) (lf 139647641436176) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 6936714436824497684488) (lf 59926672416811) (lf 59926672416811)) (lf 102762974726248130400632852) (lf 3252619)) (node (node (lf 9731940491) (lf 1144016568389681180) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730988573316399126) (lf 76973062094860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1843423) (lf 3547567)) (node (node (lf 10268893331) (lf 6863008545114027376684) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 90170691354660) (lf 12953575583) (lf 12953575583)) (lf 16712016101) (lf 10939924496)) (node (node (lf 1008911880453079192) (lf 9372062984415078187066) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035209) (lf 93462246850602) (lf 128107132035209) (lf 128107132035209)) (lf 1117027414004498644) (lf 13087752250))) (node (node (node (lf 11074183301) (lf 9371657641756916432920) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723149) (lf 74774038839304) (lf 59927477723149) (lf 59927477723149)) (lf 1777815) (lf 3391773)) (node (node (lf 1187857) (lf 9150359766565317345310) (lf 1187857) (lf 1187857)) (node (lf 11511308769138242404392) (lf 87970460073998) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 106994141370981130044981282) (lf 3539285)) (node (node (lf 88520954912905) (lf 9371900847131911159852) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356228145) (lf 127554087092272) (lf 35738356228145) (lf 35738356228145)) (lf 15772246187) (lf 1144021517937393688)) (node (node (lf 1026915284316102818) (lf 9372062998708729348180) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114362766885004) (lf 1098971775352274986) (lf 114362766885004) (lf 114362766885004)) (lf 8121131065) (lf 1008913531129298998))) (node (node (node (lf 22541666230281) (lf 136349643374616) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040583335) (lf 936823496532164616) (lf 16040583335) (lf 16040583335)) (lf 8120901705) (lf 3326245)) (node (node (lf 114909770817679) (lf 8265096195010743402526) (lf 114909770817679) (lf 114909770817679)) (node (lf 9224227824150620029098) (lf 738678309751390228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7852564549) (lf 3228009)) (node (node (lf 12550627467) (lf 123157785346106) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 90163711967268) (lf 1614019) (lf 1614019)) (lf 17114718439) (lf 10940039198)) (node (node (lf 31339370061863) (lf 116011093688368) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297806) (lf 1098981670956531760) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056427) (lf 1008922877850550356)))) (node (node (node (node (lf 1204357) (lf 94567664025616) (lf 1204357) (lf 1204357)) (node (lf 58827831861259) (lf 720657313366704136) (lf 58827831861259) (lf 58827831861259)) (node (lf 15101206729) (lf 882808888305942588) (lf 15101206729) (lf 15101206729)) (lf 1148555360443547838)) (node (node (lf 2885804043) (lf 1144008871808172060) (lf 2885804043) (lf 2885804043)) (node (lf 102816619585683) (lf 6936723446222775697420) (lf 102816619585683) (lf 102816619585683)) (lf 2056403) (lf 3227961)) (node (node (lf 117108257235091) (lf 9150593959243499175976) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956063) (lf 81371108605972) (lf 69823350956063) (lf 69823350956063)) (lf 16577781927) (lf 3219847)) (node (node (lf 88521357598865) (lf 139654620758136) (lf 88521357598865) (lf 88521357598865)) (node (lf 8486430125394151096454) (lf 846767993437683750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846315699) (lf 819749701120606252))) (node (node (node (lf 2483134469) (lf 8265006115321614434320) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 6936723444023752441864) (lf 33538124898317) (lf 33538124898317)) (lf 1098997070630109332) (lf 3178765)) (node (node (lf 11610988677) (lf 1116998268757737500) (lf 11610988677) (lf 11610988677)) (node (lf 1107986125593821334) (lf 855760899175546892) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1843297) (lf 3293509)) (node (node (lf 10671546515) (lf 9150404810258172526636) (lf 10671546515) (lf 10671546515)) (node (lf 105015911309471) (lf 846768000148668454) (lf 105015911309471) (lf 105015911309471)) (lf 16712016041) (lf 900827137522073616)) (node (node (lf 319523) (lf 8265096213702441074752) (lf 319523) (lf 319523)) (node (lf 8560262142083443769480) (lf 93465736511530) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523800679) (lf 13826023502))) (node (node (node (lf 1006706695) (lf 7379472332187444281368) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 846751500763332616) (lf 103915460010125) (lf 103915460010125)) (lf 1826967) (lf 3522845)) (node (node (lf 26939175837705) (lf 105563719991326) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638576115755) (lf 7010501416418004992014) (lf 34638576115755) (lf 34638576115755)) (lf 1925351) (lf 3359067)) (node (node (lf 972865490711134356) (lf 102266795671606) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362575929) (lf 10738303032) (lf 4362575929) (lf 4362575929)) (lf 1639370194860933164) (lf 1335324)) (node (node (lf 1368103) (lf 87970863013908) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 97863783039024) (lf 44535523139655) (lf 44535523139655)) (lf 136905775554793) (lf 1116994973108994106))) (node (node (node (lf 79791760605869319544422404) (lf 8265096191712208519192) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130854635782310) (lf 720657313635139596) (lf 130854635782310) (lf 130854635782310)) (lf 14564368585) (lf 3260711)) (node (node (lf 114909770817673) (lf 9372062969021915398174) (lf 114909770817673) (lf 114909770817673)) (node (lf 35738222026797) (lf 801728704534691860) (lf 35738222026797) (lf 35738222026797)) (lf 15638241477) (lf 3195245)) (node (node (lf 10478164980977407000588) (lf 113262583201856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940559313576148996) (lf 1071946878650023972) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2089199) (lf 878307491057238046)) (node (node (lf 57728185999399) (lf 130856849883184) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412361) (lf 1098982770468175920) (lf 53331750412361) (lf 53331750412361)) (lf 17114816699) (lf 1144037463741677664)))) (node (node (node (node (lf 1204359) (lf 9371720687753653223440) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 6567707497755597504520) (lf 15772000427) (lf 15772000427)) (node (lf 1745107) (lf 1098981670956924988) (lf 1745107) (lf 1745107)) (lf 8523817025)) (node (node (lf 11476770955) (lf 13422362652) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 6936741460621285212172) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1126021966727823514) (lf 3391803)) (node (node (lf 116558232961156) (lf 102266124582956) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216672799) (lf 81371108671508) (lf 69823216672799) (lf 69823216672799)) (lf 13282196222757368004648) (lf 3408255)) (node (node (lf 123705863954577) (lf 9371900852629469298742) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874309) (lf 7010609516003201613862) (lf 57729796874309) (lf 57729796874309)) (lf 1675403390463279188) (lf 954857689941966892))) (node (node (node (lf 4630814725) (lf 9372062961325334003728) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 6936741458422261956616) (lf 26941055082509) (lf 26941055082509)) (lf 729111) (lf 3408145)) (node (node (lf 9961593089371192508422) (lf 1144050653250650140) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 66524816023607) (lf 8560136003903971360780) (lf 66524816023607) (lf 66524816023607)) (lf 123709957996704) (lf 3244363)) (node (node (lf 1253401) (lf 9150422824656682041388) (lf 1253401) (lf 1253401)) (node (lf 140200551866527) (lf 1044928582776586282) (lf 140200551866527) (lf 140200551866527)) (lf 1925227) (lf 878288798956634136)) (node (node (lf 1368227) (lf 7822347338732888768584) (lf 1368227) (lf 1368227)) (node (lf 1695947) (lf 801734199408476202) (lf 1695947) (lf 1695947)) (lf 16712130791) (lf 15033983072))) (node (node (node (lf 9597689991) (lf 9371720692151699734552) (lf 9597689991) (lf 9597689991)) (node (lf 103365704188044) (lf 7674692286165279014920) (lf 103365704188044) (lf 103365704188044)) (lf 9076798002143725928598) (lf 3473695)) (node (node (lf 10035389073414974177288) (lf 123155906297886) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105016045559987) (lf 846754799298150414) (lf 105016045559987) (lf 105016045559987)) (lf 1925315) (lf 3318163)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (node (lf 106115691421857) (lf 7010510435711887654948) (lf 106115691421857) (lf 106115691421857)) (lf 69826438324303) (lf 107215269134364)) (node (node (lf 10847144904496058220550) (lf 104464342736958) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 61028197556239) (lf 7248216112) (lf 61028197556239) (lf 61028197556239)) (lf 136905708437720) (lf 954870336271843392))) (node (node (node (lf 84122371432581) (lf 10603446300) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416605737) (lf 666609717912698892) (lf 35737416605737) (lf 35737416605737)) (lf 16711950553) (lf 3244331)) (node (node (lf 936836693155217544) (lf 105564391079976) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1423172670715166748) (lf 87970863218708) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 15369543845) (lf 3244399)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (node (lf 15369576645) (lf 801730900873592868) (lf 15369576645) (lf 15369576645)) (lf 16040927441) (lf 1116979577060089886)) (node (node (lf 31338833158153) (lf 103361341448252) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448521) (lf 134148204101680) (lf 14027448521) (lf 14027448521)) (lf 2048244) (lf 9150269686876188377104)))) (node (node (node (node (lf 1335443) (lf 113259361976336) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 87970057420808) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 211114286383168)) (node (node (lf 7453250302387237781643) (lf 16643981340) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930791) (lf 76969572433932) (lf 34638441930791) (lf 34638441930791)) (lf 794719) (lf 3277119)) (node (node (lf 2080579607) (lf 116559775957036) (lf 2080579607) (lf 2080579607)) (node (lf 12953575611) (lf 8560145015501272629268) (lf 12953575611) (lf 12953575611)) (lf 13282196222757233557544) (lf 3277185)) (node (node (lf 123708011454617) (lf 9371846811632964010042) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135164195684672269221896) (lf 846767996659007526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16712114405) (lf 1144008874291871788))) (node (node (node (lf 13221568645) (lf 1143997876691763224) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 846751500763267080) (lf 59926672416781) (lf 59926672416781)) (lf 974871) (lf 3408153)) (node (node (lf 113810124972175) (lf 6715389548831227346974) (lf 113810124972175) (lf 113810124972175)) (node (lf 66524816023593) (lf 8560172032700990390284) (lf 66524816023593) (lf 66524816023593)) (lf 876647) (lf 3539279)) (node (node (lf 10330573028832560988180) (lf 9371846803936382615596) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325151) (lf 103364830920752) (lf 17114325151) (lf 17114325151)) (lf 7181262891) (lf 878307490654584856)) (node (node (lf 88255274378863047984037892) (lf 9372062992111659581512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772246155) (lf 846770195682263082) (lf 15772246155) (lf 15772246155)) (lf 17114783975) (lf 17047249022))) (node (node (node (lf 13355835527) (lf 109961363914776) (lf 13355835527) (lf 13355835527)) (node (lf 12819193999) (lf 855758703239348232) (lf 12819193999) (lf 12819193999)) (lf 5973385241) (lf 3195173)) (node (node (lf 79724190736521) (lf 9371765731446508404766) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001394393267) (lf 8560136005003482988558) (lf 138001394393267) (lf 138001394393267)) (lf 7047258181) (lf 3514795)) (node (node (lf 10671579283) (lf 105565599039546) (lf 10671579283) (lf 10671579283)) (node (lf 12953567392) (lf 6936741473815424745508) (lf 12953567392) (lf 12953567392)) (lf 1648386740300070990) (lf 123158389325852)) (node (node (lf 8486322021408760414342) (lf 116010422517808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967695) (lf 936852081955274800) (lf 131405666967695) (lf 131405666967695)) (lf 2056315) (lf 954873085252239432))) (node (node (node (lf 6198790635083801870468) (lf 1008898681950502940) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11215908654132547092496) (lf 87970326347788) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 16711884953) (lf 3244337)) (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 6936714443421567451156) (lf 12953559213) (lf 12953559213)) (lf 7449927751) (lf 3178869)) (node (node (lf 10551960982613777367054) (lf 139651399532616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15369674949) (lf 1071946878650089508) (lf 15369674949) (lf 15369674949)) (lf 1949904) (lf 11275624488)) (node (node (lf 92919941079177) (lf 6051162634893771505672) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448521) (lf 9002866889763781591090) (lf 14027448521) (lf 14027448521)) (lf 1999036) (lf 6346391609265000529936))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8264898028930557345808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580068) (lf 630578721870413832) (lf 127554691580068) (lf 127554691580068)) (node (lf 1843409) (lf 130849266565176) (lf 1843409) (lf 1843409)) (lf 115457101795695841518534718)) (node (node (lf 7379454317793767399556) (lf 954857684640038940) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1466419) (lf 7010501415318493364236) (lf 1466419) (lf 1466419)) (lf 614427) (lf 3424567)) (node (node (lf 1220629) (lf 9150449844055423057960) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 81367618945044) (lf 69823350956091) (lf 69823350956091)) (lf 15638257831) (lf 3449251)) (node (node (lf 8191210140627843104910) (lf 139652204838996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 8560145024297365651492) (lf 13490512007) (lf 13490512007)) (lf 16443662515) (lf 1008913530189774888))) (node (node (node (lf 2483101701) (lf 9371765723749927010320) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 7010501413119470108680) (lf 33538124898341) (lf 33538124898341)) (lf 134704738771141) (lf 3350935)) (node (node (lf 11610988683) (lf 900825483422728220) (lf 11610988683) (lf 11610988683)) (node (lf 855784546461073558) (lf 1071933684510490636) (lf 855784546461073558) (lf 855784546461073558)) (lf 1827023) (lf 3195205)) (node (node (lf 10671562903) (lf 7379517379178834346028) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 90170691780644) (lf 17114341567) (lf 17114341567)) (lf 15638241481) (lf 13087408144)) (node (node (lf 1008911880453079184) (lf 7822320312737077985344) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560262142083443769540) (lf 846770192460939306) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2023543) (lf 12886237248))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 1071931485487235080) (lf 103915460059301) (lf 103915460059301)) (lf 2023635) (lf 3440925)) (node (node (lf 9346855575561) (lf 9371720695450234617886) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308765289750265880) (lf 846764700405825550) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1892581) (lf 3359063)) (node (node (lf 119307280490633) (lf 9150593961442522431532) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592313) (lf 10738303024) (lf 4362592313) (lf 4362592313)) (lf 1126030764498567338) (lf 107212987154460)) (node (node (lf 8412490009117514285188) (lf 950362884595482632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13960298636) (lf 97860293378096) (lf 13960298636) (lf 13960298636)) (lf 66528306077753) (lf 1144021519950659638))) (node (node (node (lf 40133852274697) (lf 139648178307096) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040386703) (lf 8781587002582412951560) (lf 16040386703) (lf 16040386703)) (lf 5973286937) (lf 3162407)) (node (node (lf 88520417976457) (lf 9150539910550412492830) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150619963546) (lf 747685509006147604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852564517) (lf 3309929)) (node (node (lf 837756402512576650) (lf 136351925076026) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630403) (lf 846766893926055972) (lf 1630403) (lf 1630403)) (lf 16040911055) (lf 13087522846)) (node (node (lf 26940786663433) (lf 122608163455024) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125265038) (lf 882809985133166640) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056379) (lf 1144030866671910996)))) (node (node (node (node (lf 1335429) (lf 6715389541134645952528) (lf 1335429) (lf 1335429)) (node (lf 10994736881380184383522) (lf 6051198663690790535176) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 14027399313) (lf 8781532987974186729532) (lf 14027399313) (lf 14027399313)) (lf 1148555359906676926)) (node (node (lf 5033517067) (lf 12214255644) (lf 5033517067) (lf 5033517067)) (node (lf 837769598262853778) (lf 747674511205515276) (lf 837769598262853778) (lf 837769598262853778)) (lf 2056395) (lf 3277113)) (node (node (lf 117108257235077) (lf 9371954888128416448552) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576148511) (lf 1071938082557001748) (lf 34638576148511) (lf 34638576148511)) (lf 15503777959) (lf 3416479)) (node (node (lf 106113677910169) (lf 8264979114614571089974) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 855775192826642470) (lf 1646665) (lf 1646665)) (lf 9224480056519836713138) (lf 878301994438541356))) (node (node (node (lf 4630618117) (lf 9150449830861283524624) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 7010510420318724866056) (lf 59927477723179) (lf 59927477723179)) (lf 9002984002601856041108) (lf 3195149)) (node (node (lf 774698310208405636) (lf 1144019866924613660) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989974220062870) (lf 76973062160396) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 12986944728738600517712) (lf 3342661)) (node (node (lf 12282159251) (lf 9371765739143089799212) (lf 12282159251) (lf 12282159251)) (node (lf 140200551866551) (lf 93469226172458) (lf 140200551866551) (lf 140200551866551)) (lf 15638012073) (lf 1008913528579162128)) (node (node (lf 352291) (lf 9150539929242110165056) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1071950177184907306) (lf 1663051) (lf 1663051)) (lf 8523800631) (lf 14228414548))) (node (node (node (lf 2617319431) (lf 7822194189957278826520) (lf 2617319431) (lf 2617319431)) (node (lf 103365704237220) (lf 936823494652919816) (lf 103365704237220) (lf 103365704237220)) (lf 2023623) (lf 3359007)) (node (node (lf 44531361882121) (lf 109961766567966) (lf 44531361882121) (lf 44531361882121)) (node (lf 94905178124558541550665754) (lf 6936723447322287325198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1990887) (lf 3391835)) (node (node (lf 972861642219094152) (lf 105565330604086) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575921) (lf 103364831313980) (lf 4362575921) (lf 4362575921)) (lf 200118431989804) (lf 1597468)) (node (node (lf 56628540137479) (lf 116009215361044) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535523139599) (lf 1071954575231434800) (lf 44535523139599) (lf 44535523139599)) (lf 136905641238745) (lf 1116999922454822970))) (node (node (node (lf 79791760605869320014209030) (lf 9150539907251877609496) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130853293572238) (lf 666609713886167052) (lf 130853293572238) (lf 130853293572238)) (lf 16711885013) (lf 3326247)) (node (node (lf 936828446616682632) (lf 94569274638376) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35738222026781) (lf 87970862792724) (lf 35738222026781) (lf 35738222026781)) (lf 15638241445) (lf 3244397)) (node (node (lf 10478164998020038606868) (lf 116561118134336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681115941660810297348) (lf 1098968476816900132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1958095) (lf 954870333990141982)) (node (node (lf 57727112241161) (lf 116010422992946) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523123217) (lf 107759387836464) (lf 44535523123217) (lf 44535523123217)) (lf 16846315707) (lf 1144050657881211000)))) (node (node (node (node (lf 1597575) (lf 100065222246416) (lf 1597575) (lf 1597575)) (node (lf 15772115115) (lf 7010429355525432049672) (lf 15772115115) (lf 15772115115)) (node (lf 1728707) (lf 9003056047545201262654) (lf 1728707) (lf 1728707)) (lf 8523620417)) (node (node (lf 13624254603) (lf 13825064988) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 7010528436916257636364) (lf 1499191) (lf 1499191)) (lf 6510321749) (lf 3440955)) (node (node (lf 116558434312324) (lf 105564659515436) (lf 116558434312324) (lf 116558434312324)) (node (lf 11732696719620923932726) (lf 7231970434992514236436) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 13282128667113555558440) (lf 3506559)) (node (node (lf 123708011454623) (lf 9372062982216054931510) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 7231970444888118886438) (lf 44535120437257) (lf 44535120437257)) (lf 1675405039932047444) (lf 954870334929666092))) (node (node (node (lf 9463472261) (lf 10200776728) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 7674611221371986198536) (lf 59926672416805) (lf 59926672416805)) (lf 680007) (lf 3457297)) (node (node (lf 87420906365067) (lf 92369580261406) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339772715033) (lf 846753703007846412) (lf 31339772715033) (lf 31339772715033)) (lf 1013431976446263456) (lf 3359055)) (node (node (lf 31337759285257) (lf 9371783753541599313964) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292319) (lf 93469226663978) (lf 12819292319) (lf 12819292319)) (lf 7449976939) (lf 10939990040)) (node (node (lf 1400995) (lf 8265096218100487585864) (lf 1400995) (lf 1400995)) (node (lf 1925323) (lf 855777391849963562) (lf 1925323) (lf 1925323)) (lf 16712130743) (lf 16644333688))) (node (node (node (lf 10134560903) (lf 100065759117336) (lf 10134560903) (lf 10134560903)) (node (lf 12819194023) (lf 846751503984590856) (lf 12819194023) (lf 12819194023)) (lf 1777753) (lf 3490079)) (node (node (lf 10035389090457605750796) (lf 136350046027806) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105016045559979) (lf 846754799298215950) (lf 105016045559979) (lf 105016045559979)) (lf 1990851) (lf 3375457)) (node (node (lf 2080612379) (lf 123157516910646) (lf 2080612379) (lf 2080612379)) (node (lf 12953567420) (lf 765702099828031524) (lf 12953567420) (lf 12953567420)) (lf 1648386740300103782) (lf 109964249595932)) (node (node (lf 88859811120682653817520134) (lf 14966587500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100948774286038799349235726) (lf 130849266139184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1121531563521933528) (lf 1008913531800387648))) (node (node (node (lf 92919001391241) (lf 864777994168942620) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055115281) (lf 738678309214519308) (lf 26941055115281) (lf 26941055115281)) (lf 15101272217) (lf 3326251)) (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (node (lf 106115557187757) (lf 1071944682177413140) (lf 106115557187757) (lf 106115557187757)) (lf 1892455) (lf 3285391)) (node (node (lf 10551960965571011592206) (lf 116561655005256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490495621) (lf 846766893926121508) (lf 13490495621) (lf 13490495621)) (lf 15973810384) (lf 1116999920575774750)) (node (node (lf 31339370061833) (lf 103361341546556) (lf 31339370061833) (lf 31339370061833)) (node (lf 15101206735) (lf 97863783088178) (lf 15101206735) (lf 15101206735)) (lf 16779215036) (lf 9371630615761105649680)))) (node (node (node (node (lf 1597587) (lf 116557896908816) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 936836692550746120) (lf 26941055131685) (lf 26941055131685)) (lf 64327135043605) (lf 3187075)) (node (node (lf 1155085) (lf 17046683676) (lf 1155085) (lf 1155085)) (node (lf 65425170161703) (lf 846753699786522636) (lf 65425170161703) (lf 65425170161703)) (lf 778319) (lf 3350935)) (node (node (lf 3691192343) (lf 123156845821996) (lf 3691192343) (lf 3691192343)) (node (lf 12953575607) (lf 855765300309114900) (lf 12953575607) (lf 12953575607)) (lf 16712016103) (lf 107212047613968)) (node (node (lf 123708011454609) (lf 8265096210403906191418) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877768) (lf 8781496947082539794470) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16712114389) (lf 1144021519279570988))) (node (node (node (lf 10000375941) (lf 86871619387416) (lf 10000375941) (lf 10000375941)) (node (lf 33538124849165) (lf 855758700152225800) (lf 33538124849165) (lf 33538124849165)) (lf 103367511432038938879508502) (lf 3424537)) (node (node (lf 13892722831) (lf 7084324430306089467934) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023577) (lf 882782500026875916) (lf 66524816023577) (lf 66524816023577)) (lf 942183) (lf 3375445)) (node (node (lf 10330573028832560988168) (lf 9150512896649229615148) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9371810785588751548574) (lf 104464342564912) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16846282987) (lf 954870333587488792)) (node (node (lf 10773348921001831055364) (lf 9372062995410194464846) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027415693) (lf 855777394937020458) (lf 14027415693) (lf 14027415693)) (lf 17114783927) (lf 878307492667850806))) (node (node (node (lf 11208417415) (lf 113259898847256) (lf 11208417415) (lf 11208417415)) (node (lf 16040583339) (lf 9002866866674037407752) (lf 16040583339) (lf 16040583339)) (lf 6510288969) (lf 3227941)) (node (node (lf 88520417992845) (lf 8264979101420431556638) (lf 88520417992845) (lf 88520417992845)) (node (lf 103916399583387) (lf 846754802519474190) (lf 103916399583387) (lf 103916399583387)) (lf 7852630117) (lf 3162467)) (node (node (lf 10671579275) (lf 109963645616186) (lf 10671579275) (lf 10671579275)) (node (lf 12953551008) (lf 7010528450110397169700) (lf 12953551008) (lf 12953551008)) (lf 17114718443) (lf 139651063988252)) (node (node (lf 1384489) (lf 122607492284464) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 1044938474622779440) (lf 131405532684431) (lf 131405532684431)) (lf 8523833403) (lf 1008916280780783688))) (node (node (node (lf 7379382255801213173892) (lf 1144006672784883740) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369129474381414440) (lf 6272631652368769122316) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 761931) (lf 3260721)) (node (node (lf 12013707411) (lf 136350717116456) (lf 12013707411) (lf 12013707411)) (node (lf 105565801365676) (lf 747678905225494548) (lf 105565801365676) (lf 105565801365676)) (lf 7449927719) (lf 3195253)) (node (node (lf 86441664369572064459407374) (lf 136353267253326) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 7010609514903689986084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15973810384) (lf 13087604776)) (node (node (lf 128104447402149) (lf 630578717843881992) (lf 128104447402149) (lf 128104447402149)) (node (lf 15101206735) (lf 1071954575231909938) (lf 15101206735) (lf 15101206735)) (lf 2089087) (lf 86871082516496))))) (node (node (node (node (node (lf 1106053) (lf 9150341744470226436112) (lf 1106053) (lf 1106053)) (node (lf 127554691580040) (lf 6936615357632695353352) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101206673) (lf 855787290541670460) (lf 15101206673) (lf 15101206673)) (lf 140204310388927)) (node (node (lf 1006739467) (lf 1008900880973791260) (lf 1006739467) (lf 1006739467)) (node (lf 11289920815357227327522) (lf 738667311950757900) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 104576584825608356753915930) (lf 3178809)) (node (node (lf 46731190542357) (lf 9371810772940340330536) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356211743) (lf 846758097833033748) (lf 35738356211743) (lf 35738356211743)) (lf 16040911047) (lf 3539321)) (node (node (lf 8191210140627843072142) (lf 136354475212896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 855774096402137124) (lf 15503843527) (lf 15503843527)) (lf 16846348531) (lf 11544059948))) (node (node (node (lf 4630585349) (lf 7084387473004291375120) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 738665112927502344) (lf 24741897609229) (lf 24741897609229)) (lf 1098997070630109380) (lf 3547567)) (node (node (lf 9731940485) (lf 927847081589604380) (lf 9731940485) (lf 9731940485)) (node (lf 1107989974220161190) (lf 1098955282677366796) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 2089183) (lf 3227973)) (node (node (lf 10268893319) (lf 7822239236948668891180) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117023) (lf 765703206855852070) (lf 140200686117023) (lf 140200686117023)) (lf 15638241449) (lf 878301992559493136)) (node (node (lf 1008911880453030032) (lf 9150485886046581620800) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 7969930299079227113608) (lf 855777391849898026) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523817079) (lf 13087801408))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 7010564463514253410312) (lf 95119232770189) (lf 95119232770189)) (lf 1728663) (lf 3473693)) (node (node (lf 26939175854093) (lf 100066161770526) (lf 26939175854093) (lf 26939175854093)) (node (lf 1531963) (lf 855771899660582926) (lf 1531963) (lf 1531963)) (lf 1925349) (lf 3424599)) (node (node (lf 119307817394313) (lf 9371954890327439704108) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362592305) (lf 134151156957232) (lf 4362592305) (lf 4362592305)) (lf 200118431989860) (lf 107213658325020)) (node (node (lf 1026913085091496068) (lf 122604942131212) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13557596300) (lf 846774590507466800) (lf 13557596300) (lf 13557596300)) (lf 8121032761) (lf 954865386523361338))) (node (node (node (lf 40134926016521) (lf 7822284261949826400280) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583311) (lf 9002947931467330224136) (lf 16040583311) (lf 16040583311)) (lf 8120901657) (lf 3211559)) (node (node (lf 114908697043081) (lf 9371900839435329765406) (lf 114908697043081) (lf 114908697043081)) (node (lf 9224227823600260169882) (lf 765699907515662356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6778560549) (lf 3342697)) (node (node (lf 33537050976269) (lf 139650460008506) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 855774093315014692) (lf 1663171) (lf 1663171)) (lf 1958119) (lf 819744752982736926)) (node (node (lf 57727649128487) (lf 116011227922480) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092016033906830) (lf 1044939574134423600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114816755) (lf 1117015865977405536)))) (node (node (node (node (lf 1597573) (lf 8264916043329066860560) (lf 1597573) (lf 1597573)) (node (lf 10994736873683535806474) (lf 6272559592575707807752) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15101206673) (lf 1044938474891575356) (lf 15101206673) (lf 15101206673)) (lf 1148553160883421374)) (node (node (lf 9597722763) (lf 12482723868) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322978) (lf 765688905688498188) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1663131) (lf 3326265)) (node (node (lf 83572884127876) (lf 9372062974519473537064) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216705591) (lf 7010564470111323176980) (lf 69823216705591) (lf 69823216705591)) (lf 1908841) (lf 3359103)) (node (node (lf 123705863954585) (lf 9150422830154240180278) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453701) (lf 91266713255974) (lf 44535120453701) (lf 44535120453701)) (lf 2007157) (lf 900814494413422636))) (node (node (node (lf 2483200005) (lf 9371810759746200797200) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 7674593206973476683784) (lf 59926403964941) (lf 59926403964941)) (lf 1098995421161226388) (lf 3162383)) (node (node (lf 1171471) (lf 1117015860944044060) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 7231970430594467725324) (lf 35737953558569) (lf 35737953558569)) (lf 123709958062288) (lf 3408201)) (node (node (lf 12282224791) (lf 7822257251347178405932) (lf 12282224791) (lf 12282224791)) (node (lf 12819325087) (lf 93469226237994) (lf 12819325087) (lf 12819325087)) (lf 136904835670185) (lf 1116999919636250640)) (node (node (lf 417827) (lf 9371900858127027437632) (lf 417827) (lf 417827)) (node (lf 7181295691) (lf 1098971775351783466) (lf 7181295691) (lf 7181295691)) (lf 16712130803) (lf 14228676692))) (node (node (node (lf 2617368583) (lf 8264916047727113371672) (lf 2617368583) (lf 2617368583)) (node (lf 95119165653132) (lf 7010609499510527197192) (lf 95119165653132) (lf 95119165653132)) (lf 1630359) (lf 3408159)) (node (node (lf 44533509398541) (lf 113260301500446) (lf 44533509398541) (lf 44533509398541)) (node (lf 94905178124558541550600218) (lf 7010510423617259749390) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892547) (lf 3490139)) (node (node (lf 972865490711134344) (lf 109963377180726) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362543153) (lf 104464342941758) (lf 4362543153) (lf 4362543153)) (lf 200118431940652) (lf 100066497314844)) (node (node (lf 10846928731713944436742) (lf 122606553661476) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535523106831) (lf 103358120001584) (lf 44535523106831) (lf 44535523106831)) (lf 1121531563521933528) (lf 1144016570873266234))) (node (node (node (lf 79791760605869320014209028) (lf 9371954879332323426328) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130854635782286) (lf 6936642381429482881036) (lf 130854635782286) (lf 130854635782286)) (lf 14564368537) (lf 3162411)) (node (node (lf 936836693155233932) (lf 100066832859176) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33539064438813) (lf 846764700808478740) (lf 33539064438813) (lf 33539064438813)) (lf 16443547845) (lf 3342701)) (node (node (lf 10478164998020038606860) (lf 123158187999296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11953940565910645915652) (lf 801730897383931940) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 17114718443) (lf 1008913529518686238)) (node (node (lf 31339370061861) (lf 122607492759602) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750412305) (lf 1099005860212703280) (lf 53331750412305) (lf 53331750412305)) (lf 16846250171) (lf 83572547584016)))) (node (node (node (node (lf 1204363) (lf 102264245534736) (lf 1204363) (lf 1204363)) (node (lf 129205167022219) (lf 7674512142180183867400) (lf 129205167022219) (lf 129205167022219)) (node (lf 1990867) (lf 1098982770468552766) (lf 1990867) (lf 1990867)) (lf 8120967233)) (node (node (lf 11476885643) (lf 14227767324) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930803) (lf 765688909715030028) (lf 34638441930803) (lf 34638441930803)) (lf 6510321693) (lf 3506491)) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (node (lf 11732696719620923932702) (lf 846758101054357524) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 108807751456828358694338600) (lf 3539327)) (node (node (lf 106113677861009) (lf 7379562422871689527354) (lf 106113677861009) (lf 106113677861009)) (node (lf 48933166948361) (lf 7674692302657953431590) (lf 48933166948361) (lf 48933166948361)) (lf 16712114419) (lf 1008900885470511148))) (node (node (node (lf 10000343173) (lf 864774695634042904) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350157) (lf 801715503818473480) (lf 33538393350157) (lf 33538393350157)) (lf 679959) (lf 3227925)) (node (node (lf 113809185431687) (lf 9371702681051725103134) (lf 113809185431687) (lf 113809185431687)) (node (lf 66524279136281) (lf 9002857861673805905932) (lf 66524279136281) (lf 66524279136281)) (lf 843877) (lf 3440975)) (node (node (lf 10330428896601853558792) (lf 8265042159511796252716) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325175) (lf 1098971778305130538) (lf 17114325175) (lf 17114325175)) (lf 7315742763) (lf 13087473688)) (node (node (lf 1466531) (lf 9150539933640156676168) (lf 1466531) (lf 1466531)) (node (lf 1663115) (lf 93465736577066) (lf 1663115) (lf 1663115)) (lf 17114783987) (lf 16644595832))) (node (node (node (lf 11208302727) (lf 102264782405656) (lf 11208302727) (lf 11208302727)) (node (lf 11476983951) (lf 8781496930589865377800) (lf 11476983951) (lf 11476983951)) (lf 6510288981) (lf 3522847)) (node (node (lf 10035389090457605750792) (lf 139648580960286) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 103916399648939) (lf 855761998687174670) (lf 103916399648939) (lf 103916399648939)) (lf 8929278100447367282850) (lf 3408225)) (node (node (lf 3959660571) (lf 136351656640566) (lf 3959660571) (lf 3959660571)) (node (lf 106115624304800) (lf 6567806592340562624548) (lf 106115624304800) (lf 106115624304800)) (lf 1648378493627318350) (lf 116559171977244)) (node (node (lf 12282306727) (lf 950363985986175012) (lf 12282306727) (lf 12282306727)) (node (lf 100949364644900102929465358) (lf 855787287454646320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905708339416) (lf 1116999922857476160))) (node (node (node (lf 110511187435657) (lf 11274616860) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416605713) (lf 765699906978791436) (lf 35737416605713) (lf 35737416605713)) (lf 16711885001) (lf 3178801)) (node (node (lf 3422724115) (lf 113260972589096) (lf 3422724115) (lf 3422724115)) (node (lf 12953559227) (lf 738671705970737172) (lf 12953559227) (lf 12953559227)) (lf 7449944167) (lf 3342703)) (node (node (lf 10551960982613777399830) (lf 123158724870216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 855774093315080228) (lf 125908377215173) (lf 125908377215173)) (lf 1949928) (lf 1144003926154002462)) (node (node (lf 57728186064937) (lf 116011228299326) (lf 57728186064937) (lf 57728186064937)) (node (lf 1712335) (lf 7231979458684443410482) (lf 1712335) (lf 1712335)) (lf 2048188) (lf 9663905808)))) (node (node (node (node (lf 7158066364012550996100) (lf 123154966773776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 738665108900970504) (lf 33538393350187) (lf 33538393350187)) (lf 102762974726248130400632900) (lf 3219847)) (node (node (lf 24740957921293) (lf 864793387331960860) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 855760899175481356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1040479) (lf 3375425)) (node (node (lf 3691175955) (lf 136350985551916) (lf 3691175955) (lf 3691175955)) (node (lf 106115691372703) (lf 765702107344224292) (lf 106115691372703) (lf 106115691372703)) (lf 15638257865) (lf 878288798419763216)) (node (node (lf 864779649745617040) (lf 9371900854828492554298) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135754527527676485861384) (lf 7231979452087373643814) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905641205973) (lf 13087719478))) (node (node (node (lf 11074117765) (lf 8264852997332330070040) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723173) (lf 882780298319101960) (lf 59927477723173) (lf 59927477723173)) (lf 1827033) (lf 3522841)) (node (node (lf 13892837519) (lf 7379472335485979164702) (lf 13892837519) (lf 13892837519)) (node (lf 66524279021593) (lf 1098955282677858316) (lf 66524279021593) (lf 66524279021593)) (lf 843843) (lf 3391829)) (node (node (lf 10330573028832560971784) (lf 8265096202707324796972) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581121) (lf 107762877497392) (lf 1581121) (lf 1581121)) (lf 16040943787) (lf 1008913529116033048)) (node (node (lf 125905692598437) (lf 9150593983432754987092) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027366541) (lf 882798992701292586) (lf 14027366541) (lf 14027366541)) (lf 9372063017957968363702) (lf 900827140072210486))) (node (node (node (lf 13356032135) (lf 116558433779736) (lf 13356032135) (lf 13356032135)) (node (lf 16040419471) (lf 7674728314962298044424) (lf 16040419471) (lf 16040419471)) (lf 8120967257) (lf 3260709)) (node (node (lf 88520417992841) (lf 9150422816960100646942) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015911276715) (lf 8781496933888400261134) (lf 105015911276715) (lf 105015911276715)) (lf 7315693637) (lf 3178857)) (node (node (lf 12550660251) (lf 113262180548666) (lf 12550660251) (lf 12550660251)) (node (lf 565315) (lf 765702103854563364) (lf 565315) (lf 565315)) (lf 16040943823) (lf 774708756708950046)) (node (node (lf 26940786663461) (lf 14160429104) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 103361341259824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2089211) (lf 1117002671837872200))) (node (node (node (lf 7379454313395251101828) (lf 11543085084) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369121227708629008) (lf 738667307924226060) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 1007709) (lf 3326257)) (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 7010510426915794632724) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 3277173)) (node (node (lf 105014166282383) (lf 139651802185806) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630279) (lf 7231970443788607258660) (lf 1630279) (lf 1630279)) (lf 1900752) (lf 878301994170105896)) (node (node (lf 128104447402121) (lf 6936606350433440595976) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448465) (lf 1071960072789655608) (lf 14027448465) (lf 14027448465)) (lf 8523833407) (lf 9371657637358869921808))))))
set_option maxRecDepth 524288 in
private def p20577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0c32d870b0d110a1e045820e84c31b4c35541cd98ce19620b3c385003d02261af841d06d9017e02f81da800b29040b38005149a0224529834903fa29843908a35050e0774531853709b231da044c167039a00145268721146a06b414381dd1482092c5318a030a6e0224107866f0c3a19dc13e827f0686031c52c8261141107363908a3518b60732131c6250e0108362e884410bb107360b38005149a29040e68a5906861c8451a81ad050e07740eb8911052e292462082c7041a082e63c866e839b00140b381fd04c615e20e4c67b02c71c0c371402982c6058400f40058e4228bc51a81ad02ce0774526820709da00140148a4905320744333861f0ce21a0c0e48721146a06b414381b10d02285c07b82890982083c0448c5683931c8451a81ad18ba3184164808914a6092c501402982ce07745268a2f0052296414d8a4106861c8451a81ad000a0744332861d050e31d2014c167040e13b40d88029039a0724133803f183907365328a410e4229340b381cd050e077451a8a2f000a14e463c81ad0cca19bc0e98003041d07361a78a40805300145268721145e28d40d6828702ce0774520802914ca14e40e681d103a630fc14a80031412083c33786710c3a187c33b86f1188a0cfc1a48a53143a0b4c0bf833d0bfa15520e6c721146a299429c81ad050e059c0ee8a410cca199c30e861f0cee19c410780891406092c632402982ce00143908a2f146a06b414381dd00520a540e886670c3e19c41338a0901163132014c721146a06b40148c5d039a082c63d41cd8e4228d40d6802918a903d6385862c8053059c0028721145e28d40ee86710c3e199c61f8c62800b29343908a2f146a06b452084bb097e31a45338295053207345248c7b0cde19cc30e86230cee1884622834914a6092c52f8a0301ea03f404480050052285a63dc721146a06b414381b118ba083c1638089051e280c2c2824b0bf531160b3828703ba09f45204a6782ce31a45178a4d0e4228d40d6828703ba290453380030112073c5018665049618746228a5294cf059c51784fd14ca12ec5268721146a06b414381dd1482083c33786710c3a187c33b8667039e013c5334c69945e13f453284bb02ce29343908a35035a0a1c0ee8a4118d200fc5018c1d0112099c1078a590cde0d0c63cc61d18eb19dc13e4c7389da3162634c1670362081c27681c898c7099c5044c618e4228d40d68c55850e313662d820e988b19dc6314a679412099c6304a5f945e29040d8828d05ea0b4c52c8a4d06860a6c4a6427b818e09ea390c7210362299c27681c9007e307412d8a5f14b1307650182871482282407680c71015297e0b38a6703fa28bc526828703ba29041a18a5e94cf059c53382068e432904526824514a60d24143816703ba1c8412b825b145e296452fc27d18be3072390ca41149a09145298349048e280c0b3828703ba282407680c70e4209ec33b861d0cca297c51781fd14cf09642bc4a5f983a013c52c8c4d03a50a1e5268a4114be298c11c8a53044628d4263821b036208ec501809304320b5452c8c4514920b1c2788a6709da29840b381dd0b8a0a1c1a1829718a9313627e825d14c930760d5829b03a2073c27e804f14ca097c5044287835e160c14382970532296412a8a2e94bf086c52081b114c608ec62b46ff8c3e1bac2a346fd8e061bb2354c6fd0e161b821b7c35f09c610741b74681836230720b3c1671482298c11d8239140631c4529463f8e121a02313c6270c7d059e0b38a4c8d3312341e241678a0e29046398a53069231a45338a6318ea31e450181b114be059c50b8043038d164e1af836f0b260bce35486f50dfd059e016835f09ba059c20e82f306de313434c4c79836200fc63a81c698ef152413e8c6f0dd531d6276857e98e7141c1e48c71836200fc12581c098d331a463682470a0e0f22637c70b0cf131b627881c38362070a634c4f10362070c27881b118da28d45318537035a092c2838a0314be022426f8c6898db094401f81c6988706c46214c4183623102635c0fd189531a62a586e90c3a19bc10746ef8c4a1bba633c7090cc9141e0d8804709e6071a1eec6230cd1016e1b2805b07ba141c1c54c45844608e46228a3498cb294c631c34904f9317610d8c5c98c329641a1827c98bf1994384867698bb083462dc53714c531660d881c898af280c01f81c898ab0b0c34087090d0d314e1b1804709e60df2628c1b109da070a627c7090cdd313638186a6989716141484c498362011c27981c4988f1bb42a1c7030cb902662a180990431311616b8a52988713c42c2829100160722620c28d051e002c26481c8987f06b402781d2987b1c443264c3b887a194438286c698732084431806512f130de02684f903a530d62518473096117be25288a08bdb17bc2f684d6986711e40a7451b8e1a1afa28cc51b096e1462618c6c10e0a1912617c49702d612b4616c6430e1a1b5a615c4a507060ecc1f983e091430e0c1f2471587660f02171c64d0e2218e216ec47b029d054632a86db0e2905260a884430291025e16e809704310b86171849105c1221e095815b03110bae61588a105d6221a615c2ed05e224c2614c4a102aa308a613c15f0305309603c83a898470c1c60f4c2190c625c41588956983f04840bb4091812202542494c1d8086072260dc1a90375) (ReplayFast.packedGroup 6 0x1936326847118c1192e351864a8c9b19346528cc9183e11a4661893d0c26214449c88c1128124f6429893b12862306034880f8932041c09b8a351491193623a8c6085d70ba42fa42bb922a0b4c476893d194632a464b840b12620bac0ab864d05762512326c40b1262230418184a10bbe129c2b586090b7a24a466b8c23101e333c3264c978bbe129c24d86171266230c0ab82ed060633641578c971255336646185df195e15ac19b892b1846335c3268811199f1c4413c8cce99af10342bd4ccf8d3e0d42654c915127a334c65148a18ada2282651c40b18c33184651894498c3185c654493d999e129c630893c9963177c6584cd58bbe334249ec2d3122a24f448e4cd38bbe32ea667c2d3122a24f448a8c27183d332649986131269307e6548944927b32942ef893d0c2e24e249ec617199e055c66885bd092e126c49583011976230c60f864d0e221b5462a893d1992204265dc4a70ad632ea668c4a7196524f622e84970936185c25683eb1279333e30b8932999b191431e8136999716d42eb4c6f8946064c6374c978b7a325a664c4a70ad2182422680bd07c9187625483390c3932ee19d860c914312a44504c7f814e007a450c0bf1141109e208842085a7109c0b982d318fe32ec663c47318f13316198860a997732ec65b892098f3128c63c84b099870aec15c8850997732ec48a4cc1820e1aaa65dc613123d1a8632186a098ff0b4c23a84a3095e10141694c79833e103c257432d87020e72169c42711da32ec48a82d318fe213c15c811b065a1934388863918f21154232845b126e24fc2ce8a58865b05542508c2902ee24a4185832d128d31e663c813b127e0414215c46d085531fe65d89150bca185463f892085a70b4c48e468789321a1a530c47b0ba50b4e65d891508f6298430a85e50f0e1e241698920993b16c42e94a618f0e1e2430a8a0312410b4e64e8a6105a617ea65fc7950f26280a65ec2e90bed32ee48a8cbb128a184c65b8946997732ec65e8949196f179465b4cbd8c2a245265dc617122932e608d813a996f0cc46574cb589420c4c60f432d894e0cb2659c56b0c1132c617f8cae994f01dc0a44a658706299263fc3311939212e3218632884f109c45c884b18d311cc613c4a318c11ad638886b490972454476884b0576247a425c9150bca22f41978c27032631a44768279109531a640884a318d2184c409484b8816212a613c4a3184e110c258484b91da001c51c806300ce212a09fc091006a02b209bc13f086604da45ec4a3031e31fa213c5e5194e230421388bd196632746584cb3994e230445e8331196318544624a618b62280c2e78a610bd1109e21388bc995f129c6344ca78bca2454653891d195e32746564caf866632b630a892097ab180c5ea4cab88020f22215c413085529662098a588c43104c3104ca7922a12a42f28ca7128a32ac3098c69128d32ae1998ca98c26251a653c4a90bca329c30b861518d22522653c333194b185c651c6151291328622184510ba5327e2d9851d0b9d109e30b88c286ef0ddc2134c9d894e16c4305442b8b3a10aa64dc0b9034d326622d8c788bdf0fec2f74c97866e182a64ac10702d9324e254812f02be0622648c44f089a0aa2647c3b3092532362cc84d6854f0ecc1e242a5854a11441534c8b8932041c08d86aa991304a4237814a990f128c63f4c85894631ba641c07300e2007a640c4a70bbe16f4190860a8d271c343494c7f88ea12c22b7c56f0b751b1638886c5087916ee2db85bb09ad102e251840b08e212ba35cc6f90d7131f620483c498f7019409e4c79820e04ea63ac4a3096131be20784b298d70c9c25485df18d315ac3064c6589520ccc61343e587fe0f92631c5b50ba5318620284ae98bb148c62b84d694cf0bdc5334c5b80ca04e262bc5e30be5315622e83f1095931362a8826e8caf1a8c32b429f8ca20a7c342c7050d09311636c863d8e0a18f260ec5b30b5e135a533c5e50be929962b483de8d071a0c3264a6388c2126c0ac8a0902ed298620b85e70b19297e209842a94b30dc42134a538826109a526c0fd051929260ab82ed02d929060b68a358c8618ea332c155023619940bb4a0985c604ea042c11b0d7d020e253833b1411001e0418007010917a629185e8940716c425385970b36177c5014a2f820e1a1e2088686943b16c450bc4a71413177c3054a038c121c862ae856309ad1c3e23d814a8d071c4436a415d88f61a0a05ac15d016a0602355c45b08221aaa380c5b50de711dc29485d68de31c4438746e38a5215fa369c0c502d5187e2f285f6865b0cb430f46bf89420c0c0ac81768d5f1afc38686ae8d831c1436046ab884604ec344c6bf0e1a18ea343c4230d821c14322816c8bd316c4253851d09ae17a42ae86088d0704a40a546738b2e166c26b46558db61952338cc2d02d9190e38686428cdf1934388869e8cd30554614866582da197632687110c8118b60928c268c4b11b42e9462388c212b20ddc033037518861b884288a1b0af4233813c8a17143428584528c3f17ac30ec5bd0c15017e0d9850d00bd176604980ac8ba3197438186ed0a9109260da809304920862260c6690c061c0c3798554897f11dc2e9438598de196a0e7c1a90d0e1a3438486f50cca197c0e881cf096e00040de436d836e31aa1a4c539050d0d0e2ef85f48593)) (q (ReplayFast.packedGroup 6 0x1a409c43a588ee14a41d24945928a1a1a659c155020e126421186db0d7a0ba461e8cb306a9353e20480ec9273116c083811b10161b4c2c78a671aa624cc2058cef1272353c3284d558b1e354e2398c628da7046c0aa845b020e126461784230d7a1b0c61e864b0da605d26a7c63d18b5353636486409a670c9450b4935823605540838499056e33cc35586390c76163c61e864314ce33ec0b6893505d20d0a175c107093235346a788130d5618ec2ef858f0c860baa408c19d102234cc4094d51807e02b26a7c80d19e620426a5c6d90c7a1b5c321810709320ba417b816d02ae352a6a6c80d056e20426a5c93319e6248a6a4c94919e624b26a3c3271439351605f83e69a87280c50e83530bf5214e1fb857a90a321444294d41863a0d521cec6d7073a1b62428c61110a122264448611111534fe2b683f707c534f61b384929a7705dc17f83549a730c6c1aa4d37892a12b269ac56907bd34ce2ef8a1d06a617da698c03f18b134be0eb82049a5b30f46774d2b923e18444904d2983ae081a242c0b1090a0f5a693c0b102e933be0ac8cee9a4b047408d880d032222ea49fcd25109a118449f4d2588b6115c4274d2388ea309a35dc6090c16154417f86bb07b132d60aa8cb49a4305540bb438b8716114a35dc6bb0cae05e2680cd0102e91c1e32b87069a2b167468a4d1f811e02b21c1c38307bd347616985f29a3705540b64d19881215fa68bc4510295345623d8cc29a2702c40bc4d1188f6343e29585d68bf333a42fc471587ee1c52686c6830959342e2ef8d098b621822683c125029d340e68184229a0b109c681c51b0dae12b2680c43907a933fe1f484ac99fb0ba40b84cfb861a05646684cf98b5e0a3a242c48502e933de2ef8cf58b7a0cdc3054cf3823a0adc64c4cf18672060a677c311126133b6228818299d714ac1064c2f985e108a238c47118e933a624683c699cf014c03e45eb866617ac3054ce585a6124a382c7050751338e01d80350791335e233811d056e335c355863b0b1e146c2f98427091a0da41e04ce1891a0f141e0804106f90bae175816c99bf00f405646af82be062220fc017021d0e7e1cf86af083d33762dd860899b70b4c2fb4cd9993e0b4c2fa43b7876e0f0a66bc11d056e04f2375c38107a904c609886ea998b11cc2574ca9823605540ba4c5d88d231d21cec51b0d6218f421181390b1e10e41ce468f8b220b0c131868e896b11cc25a4c55890a0f521cdc6af073531162a18c1a986f177c3064c2f8d1204e2532c1d704e128be0eb82ac8e3711a42574711808e13cc62c470d8ad21c2e2ef86088e13125c6674705889a175a381c1d705490e76662839c8df30ad462246f7806e00ec21446f586f6294a375c12d003d1b9e28e8c5c8dbb127465446658942199236dc499145d164e271859287cb126c617436b87f62992144c4a507c90a1e24d8c548377139c0dd420f83560a1a0f6c1ed186d05e62508178835f06bc14441d38356074a0e8c1ab03a106b60d6820e86bf0d7c1b543d5893a0f52211c4110845107e208841e82fb12840be4175894205d20bdc4a102f5181624f860487b312741ec43d7893a0f5a0dec1a903791b2e36d86ca8c931b6c32446378e0618da345c7030d151a9638586a48cb71c2c32d46d18e161baa31ac6f90c691ace38286b28d8f1c3436346c98e221b22348c7110d211a7634e86f68d9f1a7437346ad8d3a1ab2366c6f50e351a6e37a869a8d1b1bd434644c38e12130a317c7090c5d130e36e84c2890f1b4424346cb8d9e121a364c6cb090d1b1e3668486887b1b2421e46b38d8e10f21d8c6b3076107560d581d499a304840bbc4a102ed333e23084ad893612b2665c017052129662358a58984712846114cc988f6332a450c3fb1141324e2ef8cae949b06dc52644b1894e12c21b7c03106dd0d260d68348989706dc62541c78362071a1bec36306f9163620b858c812f06d404b41038832040a0e2c1b1038907060d881c083b706cc0ed44b3894612ca257c4a3095d10be209842e8853104c214442d882610b21f0c4a507c112d625184b487170d941c54219836a08621f1c4a507c50f7e25283de87cf12941f34609894e1822306c4a70c190a460db8290852706dc149428d836e0a32147c1b7051d0b7609482dc830f12a40c34181895206020c1c4a90305061625481848c17129c305460f894e183a195c32b192502660da8098910f12a44434cc58a1e0832661c5d3041a327c2d78c5c831312a40c44cb385fe24c2654c175090a0f52622c11d0c47118424d813d188a188a531c11b14c5329601a807a86ef104c2d083768e4316842cc87209947177c30e4c978a0214c2630c5df0bed30c6349864e983f16c404140b5895202d237ec2b5023a1aaa353c54b0dfa1a9a4a2c58f041924f625385eb198924de52081368c5b128c0c7862c9263128408d8176918312640838a488d470fac196464d820a052a169c5e30bc2135a15dc91505a623b415d88c1087e110423d846d08e611dc49886a30c991ac638286b0884310440838a4918621082498c937126224fc427880f80d20ae4407464d8c9a0ae430a88528c9b193430a893c91830aec46089438bbe16c466849418a5210342bf48c1922a32b4613891c8c9b185449a42bb922a0b4c47682bb087e110432686a38bbe32ca350c6a106a1) (q (ReplayFast.packedGroup 6 0x2edc11a8ba29b0b08741148bd2984b11e41b183650a5a3092689c3111a25360e1fb8d349b030fa469ac36306ce0f023f6c36306ca01dc23c83a68fb30ffc69a47d78fae185c30a87ec8faf1f5c30887d89aff0d8c1b383c69afb2a6c5568223152134d61b383651a690e961b18365074935ee24a89931a6d35e60ab86da9aef11ec20a83650b6a04a42294d75824a1c3a043c08702ed35ce1b18d249ae30bdc18d83569adf0c9464946db88b61b6a29ec4ff0a7a135a258c4750961248e1898311124535b62b3856109ad27563ec87d50c221f5a0f6c9af135618444d641ab835607b24e8c4ed007e07124e7c9cf13aa08d44e8426384c6198a485c615121535ae0ac89309ad313b41008039038935960ff8d6491570e8c03f48a9915222ac30888ac9acf02c44e44d658a0a015c0ed4d638a6e06b26b0c5350a95357e24485f69abb05443024d5b839a35624d2c45d134921f627285830b2121ee43d861510f9354e0268d528117022c0d641d5809a07526a3c4a50952023c06d8d469ab3013c6a94d57809e074a6a9c4fd03a5352e02784f903a5352636a8d3788ae34da367c6cf0cd9351e02980c098eb11ec2eb479b86461e6c63a807a9a87009460d4d3b98be074a25bc4b70976152a3cdc32303221e6a195c0bf06553496236859d14a5340e2b2838707bd33f61bd83c099c30e84275803b06f91a0e2188439095a1a0c0bb4cdf953a2d941208bde942f13bc2fd456f942e177c2b74cd782ca124a603ccd7180e2e1c11c8b7c980f08c411a8c0699af2d9c5f4823f17ad330622b8d029967171c5544c75831a060a043c457010d0fd61fa84ae8337066c63a4c45902e09d44784c2f892e0146028864e985b14fc1244bb584762ef25d9cb77043a2ed25d0c23516b12dce1118bf496af024466f4a09978a2f441658ba2932730b40b74947813214fc04b8492927f24fc4a38bcb043a2dca4a3c22304522d8249fcbb3174208d45ab493b8122245c05641718f121d3404f872482d305a42408170927316842f943d787ae24d623e84ac924b15fc1ed8576808f010c02384288e431c842bd44838ca61ae432884a101620e04359848307a901165298a5f008a043a310c46b0c41245e01e80410851182e305856f8ade1832311c3f10c4523161fd85690af906160af8184889f110c22783a887130f0424685f2816f0e2405b83e0917f08d45ae48bb89a2168a409cc31059920460ad812b030508461088250901b0a0c2708c450cf51fee308899285c30844170479d823a046c46343cf823a0f3a3cdc0b903091e3e083845b02aa1e3a0c3c3230172061a3ccc56b0aed1e5e24c811d19811e460aa89308f1f04845048cd08ec30c3446b475f843a08d41188bba844b08941148bde8e33010c355c4f118b118e608d8a091261188e03286228a07048408e88408a03140c28084528c5f1254211462b89d217ea313c11d02750f3e08d88d885cb0c6c10882e485d71014259402d923600b442340a18816101467085f680a3190c0b7402d922a00b40ca819d10fe028445c845b00a224e4659858f14ce244c08ac11b19de19442e1863d193102862058107032a067424c811518d2028445d88c30ff622fc032840519ad028608d80a10b1e299c17585c3193218e461e8cef196a248a175c107093224ac189866505d217ea08ac107032a067424c811505d6231445d88c30bbe047415b86ab073b163c2f942eb820e12640aa811b05d61b4c2c78a67073a24d4488439d9256252449985df061a17d41748664822b06542e084730ebe2044369858f193e083464e85230f361e7468e40a1820e126422d84230d7a30f43698cb5101900b60168846810f1a0c69b402d927e21fc48a802d010e247449f80a0822304540058110814302841e7811b0b6a1bcc0838499073a22e21e7c5b50de6041c24c83cf073b0644405839d122d0f3e2da86f3020e12640d083cf0b1e32cc61788bf00d223b42958d18879f17ec17482f71172244c1888664810f247448a80870143184448f4087810e0644050811d12210286083849910160e74050858f084630bc28d80630dae23b425680f58a5602ce1f4857e81430834294851d0a461e443c78d1c810f06840618d25010e163c65988b8810f0834295851d0a4623b404382b50141021e08384990822326431c863b0c7a146c36c8427095a021c050c78b0f1a3472043cc3d093e16b465a86c5071e250445f402d90fe24fc48a80a1005a01466408920805b24740168051023a334c49640518932041c0288087084630bc361851b0c4e192c36b8d49095a0c9c0668cfd06a9021e2c78619124101460c8880a805b06840618d251172244424c80f5095a32cc2c7861902aa126c0838499082235244a486390c7600b42d48c3d0d8a190c315817500a20f3c0b5862f010e02ca30cc5df0be503d60aa86d51a9630f469d40a1922a21fc49f8107093217043b080a1190216d4379893b073a204c0c8875f023632cc30c858f0e32083407a852b005a354a3b0c7990f2e350c4a340a1922a02846a389208143245443f893f0b82041c0d080c31a4a1d7c65986190b1e1c6410680f50a5614a4476802d0272326403482b5124900b60aa84990c7218ec61e86430a3605d40b58427010e00b4050475f918a1d7c3b08d429aa7354c476439d80ca0a1c1f8839c9aa7) (ReplayFast.packedGroup 6 0x319c6278c3f0976083a701c1d30d9e144a199c333143938062dd8cd49bff0c1c181898e85cf06dc0da82e6882f105c148417d890605f26d6c22f16a92d6e2728dac887b1044460864b087908965ad875f044a2e925adcb651702088c5ad4dfd813e01421c1c55f07051afe21986bf0c8137ee24b866885bb16d4154403782ba0b7401b81129bf30ff42bd4df7864a0d526e5c44119a9342615682a918960db40ec800b00fe05322f4c2fb06a9179e2f485e71a1104ee08e82b70275028620285f70bf602842468dca9937179417c85f6814b0294055801e831304bc0c1c183193606226e3c27d0cf60f746ac431b863608622cac2ed1b8d0df6275837c811714dc04542f3872a0d7a02fc2f30b29017602f81db00ba114a6fac98b12e6185c4c44d5b9ab606f26f6c89b190f184444c4b159bda23f257dc011001201ea019cafb005e00cc58a4afb95f600c45bf4c7b81ee04220d7c583035d075614c81d48ceb19b433a81ad83a6000c0d6468b89220622313c30b0cc90ede1588626874f13ac29843718332321a1b0c46518f5059e082816081c304940a78d9b01c2056c0c0410b8d160d82024c07708f20dc4310840300920e9c085816701460eda2c9c41d0b06164a07dc0fb02c937ce0da81b1049937c6192835a83ab319c31f81d5097a06ba6f7c5a70b5225626f6c8ff0c2223ea6f5c0391bd313b40e34de7864606341ad4d2d86460d6a078c585051d02d609280b5030203c40ad8c82991b24e464685f29507192c0b4423184622a0a08ac45b09320454696842299bf150410c4c558b6616bc26b867318a908f612282d71bb60a4400b8bc28463379c11e823104662ad211ecde7154608f466f4de7847e090411a8a9c9507379c5418a7f0486337a541c2391505379e5b48a87046e2e026f2c33f1b4630826f1c5ad054137866b685769a031ad461e8d009bbf03ec0874435886a0f443634ddd87de37441eb817b8daa05ea6edc00b00120b5c122821909a20a426ecc39906bd299e2ce8a66896b103c25a4d338b62344231cc1070c71344e08386649407056418181788d7304a42da82aa8ca714a466445758aa21202242ca030c31120620085290ae905ee0bd817908661202218c6b5187a12121ebc65307ae1ae421883d88deb167c23686f4995f0bdc30f462f864a32ba0b0c4570c5d040e0b081028e9f036c3a7493b882624ea241c3ed09050e7e22c839e998316c4699468383ae33021eac31102b202c41f78d130d060f526e9c45d1ba5375e1f78d369ba70fc40588dd28a8b0ed42a24dd588da16746314949926633bc4a44d4987de37446a44dd387020f52196c0670659175629185d48077338401d837d09de17526e8c3ef08711b761f780b108ba0a1c1c086d507aa1ad436e4a8384762a0a1bdc6ab06f631626e7c28b0551130e26185909b9b018c15a813c9b9713bc1e04c558a46083221cc6b5187a02c40bd8179087231526cccd9910b1372615e88648a3f149428f84d69a7b105469e4c8f88020f02081c28b020502f605e83f907660f8a252c4a5191d34fe0578935876634fa242c0b1090a10e41ec43f387660fcc1c143d58ca630f435c86d5126a0f52240c481095934060588d0087af194c61e86b90daa0f5a1c3c0e90afd0a261c3828882a305440be4dc785de2452211c1070845371604e8168920f003400d810e9207240c30889068663009427081bc85c30cc417c82e09b8709045a24dc189e60df26dfc69d0cd936f60548da8821b010c0e0404988f204340244dbb8ad636e6204857a9b6f07946a946bf987a1afa6dac0b70051016602c81da86430c841ad40f380ea03ca283c507078d36ce6be822f04762e8a618cc31059d36c6029801e9b5f10240794dad804a06f223ec47d02dd130e26186fa9b5710241e4437b86f610ba6d4c3b307f20f1237bc1591a250de604f816e80930de437b8917008e0122644c1051911369e26b8215876a08542a24da5822e05da6d1c2b3057a21526d0c3fd0e35367e2b683e282cf0d940b34d99856e253206bc63101ad349e0eb82028c1316f43044d1b807e2312285c50b03b5345e15682a50b720a42556c2331559337604c849299830a94156812d0521306608d8d2697df163c17a48c589e2071a0ddc5690376231424683b90a4a33723b4c3fb0ed122ee26388ba8a1b0c0c08d8d6b05c614325f1cb69044a2eaa5e1c219098e31625e0c365082a114a5d7cbaf046a08745e14baf97e608a45d74bbf97de30641118bc0976b2a9c20e8a6c97532ea411d8221177d2ea65f6822f1751040e09181028eb3110468b42ab836e06cc155475784422ed23a8cbd917c61074583474f80a600d403f406f8eae1d6400f406d8ea21d3c00f400180da000403747698ada0e0a3b3c7670ed2007a0c2c32f0309182e2ef89390c15172623385c885eb12546604225843a0892172c2f505c90ec624b8d1a86c30d841d84cf1894e36620c3c191030d0dae0978cf08377129c1b541a9835206ea682c457092a34126cec4690851066e23a819a86ef11ac1bb45c98b520adc2e44d9b831604940a780b51905366620a836508f616c42294d9788d2294a6cac4910bed1fb620687ec9b270d8c1b28479075130ce2278c329b230bec1ae4d8f8a5a15da6c6c00f003202b46c5c4091a6934b669686bc9b1304843e14d879b0a)))) (q (q (ReplayFast.packedGroup 6 0x1b4e2c786d28f1b004438d802d09651e2e0cf82ea8f1306cc0d882048f0f372c63c46e58932325236fc2fd18c11ab6008805f19a9182629c834b011116ce15887968abf055436d40118abe00442d9847b0f0e1e24661455f8c12248448e8615122a1ab42d9859b0b3a163c43f801108f60aac3c4891b0f0e115c33982d30dbe244c0ab855f024a06343878105197a1a1a2afc6df1226247422b880b10fe125c45c83d51232157c42946df923a185465789148d5b1e1c3c485b3002211ec35682ab0ce5061e09281868cbb05541d8865d02ed1ab62b08db88c4b0f041e280a706f916ce3048d2b12391456688852b18aa15842bb44eb863a0d6a0bdc0b11ba637440bd42ab8b6614742eb4079947228a40ef8a208023247400889150c1232b2008c33f002200b4304807912390586692859d08560834312836309d6241c2d98d1c80f31e1c3c486e11a55004648e884708c20d7417b82e90022058415582b512261e1c3c4887f11da1b840ab852b00f2251448d42ab85ee0d6c17f83231172244c3c3878910fe298c370807882c3182469540119222247400888b9067e0c7c155816086870a4415442ab8c120aaa18cc19106b50aae6ea8d2a82c300b41ad4011923a1824008892102c2184448f833f1baa00b44268319125e0564677864f0c8635041748885092e01e40b64161867e106c01683190c1205841a18d41067e106c016849505d2222408886ad02aa05b457686db0c82170c61e894882c30cfc20d802d063216d46a082e9108e1ab436f81610b1e328415587890a291b7e35e86c3187a192c1d8888b19de220a28ac20d0a46147468e431985ee0c641ab40118c1200443c5878d0dc2249c28a86de8dc311b42ce8cc28dbf21244968923067e106c24a802d1102344c174835c8c63065c1ae46098c6215ac30446ad820e21fa340cc470351182648e86171a16177c30682ff0c1224ac3408cb719a624cc46181590242021c354c3e90af51a063408d6f123a245430b891e8d0316c434086250f2a1e4c24246818b3a32fa337c2b1023a18e64608a35193118c66b789148a4b16c449e44298a4a15fa087c10f085118be0cb835a8c5305d436a843309590c860cb83208b8b0d443378c288a73055422d86388a2f01e443f4515867e299c0168d7089e7118425ec11d1b990e4e692859d142e33621c6c3270c5e020c2488cec86df006400e81651a79004600889288687214442741eb8b1e0d0a0a2cc6d0bf5036e202871a811312646894079820e246a02fc441184d00464958611125900065968001002201e2025c61510c900c627c81eb0095004600880010446075459f40118002088c5968b21002200041118b43000208bc318821b164d00461b48001045e088c596821b00620e341cc839300be2c84021871914f2286c5a080e7015a004400b807d02260514529405f8002088c5748b2d0002017c03cc2231641017e26f8001044634045a3841d1672171402f836e806301e4000822f04462cb40188b2118e229e2018c001165a00c4010802703ba137c117822304362c8450d86ab03f602245a38b291672171427c8517187d00c6000822f04462cb410d80db097a13e45908a79165200fc0fd86ab1672286c0188b4681b7137c06d81f98dc21a941af40db83ba137c28a408984362c8453c8ac30072036a03cc001044608b459d40318b8a137c0fc85910d521462000cb2f09e600045968b1f043600c40e081c3008600e42768ae7143230cc59981f9026a2112018cb2d163e13cc59884df00020e340ee821b0c6618c401f86ab166e34c42768b330b8a146437086a500622b9c0118a1900f22964088403180620222279cb2d163e075610d871081ef03dc0ea4001965a2c7c10d86330c6200fc0e0821b165a2c7c3198631007e1aac59b86df14320774000868109da13cc5998b310732008c13086e514ee1462011c0270a71000610d8b2d163e18cc318803f0dbe2864573800116620dec6e040018046077410d8b2d163e18cc318803f15821ab43148b2f026a00041cc8b33164f13b46984ac18046086c5968b1f0c6618c401f86ab166e1374044839918e62cca36fcb2d163e086c01c8d691666136431986310d562cdc70181dd03f62c9c59784f90b8a144c36f8c671aae2b0406dc0db1a3d380e10d803903810a4e14a8292965b08d41148b2c80d713e4025c04f1c05000603580010096030c68f8ac09a03086c2788d3116b718cc31846cf89f2380a131c26316b5145e367851694ef171459742db85b6162c14846338c6608ec1178b2c8c672cd41108b448c6329e453d822314ed11f60588155013e09dc06a86310c663404321847c98933124216490b9216243a382c4770e09187617d85f686d70dac248861c8f1f0c1c158878e9c171264083830305da1992069c06507da034a0bec1210b5a0c4c0be43d987020fb41ec4e098c2a184c4c34e078c2225c2316c32f0c59109e08384269c0b16742f94c9d8b3a11b464e44238932108a0b5c499020e05aa297c52f0755377e17c85f48d5f0cbc3574dd9893e12642088157118217746a644b182921d641d18c74891f063c2584199833212c2201c23b14a90f0e03a814c830b02e40c24049878618840248dde8787123c2018375014e0f0a1d5c477075506de0db81b3054914e626d8dd8835b13f429c81ac841f) (ReplayFast.packedGroup 6 0x1b43d5817b063205c430b87b282f705ec30b86130fba1dbc3f585df08c60e041f6830302b202c40bc86bb0b4a16f46c4848282f71f9c3ba87df07de0c0c0bd43199b161cba132c2650fce334c3eb42658c2e184c66987ea831f367438c8d9682e301b40b8891913a905c616384a70bbe334c1b740858daa1ad41ec40818bbe129c1b7406f82ae125c384809f05de264a036cc690f66021439b87ab010231a4036806f0f4e0fbc1b18d250f5e333c36b851b0c861184061874d02ae05ac211809d02e2163c17d85f881a7056460c408181021eec6b7806d0e520214036873b18d21f543d5875301a6248c3e840d386c60fac0694081810a31a4036836301021f5439d87531b02034e69287d3092a11841b18157020e1c241f282f50dae02742c7864302da0ba42fc408181a60994040818f18d21eac037800f003a006400a834306320c8c18e876686330c643b243438e4e1c7c38e831d025e1c04254815706aa246c39582e9103a0fac08386711a6d034e0c7826501021c9406981db0e89034e63487ab0bba11842d6830f00de047424e81571b02333c36a86d70de2181421a86c50822034c0c8832313a509960408c690e5a076c3b74081831e31a43d580810686099403785ad02360c440ac85dd093a0ce4208845b19de193c32886570d8e1acc38b83d10c090996188815918d209921a1c31102b231a43e1826588c224c461e806f0daa0992040c08109d509966c084ac8103063c18e817318d202140d08cef0ca21ac432786930c8616d418881590bba0d5417482cf059a082414282a9054a110c2eb808104de038c2bd40818a1e075c03787ab001e005413285730e020204076809d02de1d6c3a3875500d21a8a0edc1911a59063e39b808583b602140c6884d1ae9035e6928112810b035c251834318d2362c04287ab0eca04840c7892b0e59063e03783430eca02c409080850f660fbc36e8ddd010e1544240818e894735bc0ed43d386a6324a1d2c55b16ce2d741108a8486870c34187877883b701b43d340d79b1611ec634806d0f56006400a80d70e521ef46bb88b90ed603040d28d6681af362c63480d703b60c743e187270f560fbc17f800f003a006400a8c250f7e05ec29c41db81ae362c63482c70f56003c00e8019002a0f4c3e1872707de34cc6128de70f8a1efc3b3831102f5035e6c582c709aa00741d28de70686133c00a877f03b61c9c63487c30f56003c00e8019002a03043b380d7062233043e240d781620fbc56b8acf1ba207a40f180d6874b362c63487ab001e007400c801505fe0c743e1872707de0e9422881250de61d9c0bd87be874b362c18e872718d21f0c17f87ab001e0054251807f08020e9229cc3230ecd128e1f7847b001e007400c8015029e06343b3817b0f7e14a46c943d389aa00741a143959a1a34821a1c1290b6a0d0a069c36301a50cde5b78bc5043a2ec2037c06f0eb6126419c418f86c634943ed406f892e1254037408582b2055c3a2406d98d2063c19b80850eb60bb4036873f02b20c0c19f82c70f56006400a8d8b034a030439680b102f22b1c4e48c3d1aee1a7c3e1833d1a661e14157827906a1063e042806d072a063c3d9439598d21cfa0c7c18f18690cde0428c690edd034e692876c810b0214069861512861de2069c0d30606056430a8d81066e250c3f24337810e045c67887ba81a701b4042873302b20c0c1b18d811a4a185439e8743010e287409083370e71021630a8c1f0f7501b63d5808518d212a41ca81170876047403684a30f8622e448d84770fc61f7446086470c6a190437882ed02ae1b6c2c78ca31a6a17cc6bf87eb0812176c04e83051bb2181439683d301a5128e0428c69072a047403681170c2a128c46086430dae360469b44a389521f942d88bc108da328c3e04395872a35cc3d74395810a31a422d84a3052a22e423b806d05da055c36d88c1020e126431c858f0c8a190c21082b90c7a1b5c10681390a561e143c183951a6d01b63ad861500da1d72251c74d05da055c36d86390b1e0ac415c8ceb0efd021629c82c712520214251836f0bbe1f94705875c810b021419c8e0b0eb502160428c3d0daa230c0378d810e11230e0ac83030236230a495c3631a4a230c40e49298a721de4493c5df094e0b1c1b7453982660cfc30a8539198e1dba29cc133067e331c30a875b0a720ce2491c40d07491f961b18d250fc90ce61b18d250fc501be1b1800f003a006400a8d2500dd01b6007801d0032005403683391439247e1588638923711b42da8bc09233101469a49118bbe0dba426cd73001e2132476c2011bd5230e6c08086917316d4254812f17811a8e22e86a280a3055424b835b06ba0bfc17480511261222e29a888989c215246238d428ab7156c1198227174d156e54f821d1529156617783788977156425d855a85930b240de42d7976e0b2c5fa4245848a0b5c5e1488584b60d52441c0cf0505220654d8a81043a2a421c9cd730725213e2958576872711b41c9484d803a044a424c52b0afd202e05f89348987108c21384e309851e3608386268d5b049405c81808023004440586ad0c2624540cd84050f191ab6356892087371264232839b084d202e405891e896b064c25a480b98d200423cac5b51a1d189e2328c5a8a731264083830b0c4e0d2c29c42e385c60d823c9c0470d55)) (q (ReplayFast.packedGroup 6 0x1c5c1678605041215441378ceb0a3a016413543cb831a20d415a8ceb10ed054622b849508220c3c2d685dd093e056467d80870c9e19441f486c70d660eb41bf83cb02a2225232ac2b7106a066c64344e996e208d45fc426385ae22320fec88d061e2f445f58bc90e7a170c5c6889b041a359451e81fd10ee31440f98b6683fb07740fe8b6704c621f219bc2f7111d0b8e2cb859b0a56378216bc2f7111e0d4c22282e30be20a9434182f705f60ba42ee870318da1f0416b878509d20cdc3e889e917d208a4120889b174e2a7c16e8099012604b40978cd6866f31b42228b6713b22e1c11187b70132124c0a982cf0d2e195444d82dd1b4a0cda3e9cb57032203ea274c5c10c22171c3e984e917091f4e3e88be709d313a42828531081622623e8c1ef10ed0b5e6368311066e0b5c44d433785ba04bc43942d786220b5c4398877031a0afc41a42d7854a1f1412c833705ae28241658ba08f8b2f543e1c60316f608d460247c185f600423dfc7b7170e1ef610e8bbc8f6f088c45f47ab89e234c23c2cbd1180608d45bb42e386a61dfc44d8353054a1a0c17b888f05c618442e185c71132066c0ce8195081620d43fb887311260afc188806510ee29740ff8c1485c7184444c819b033a065420588350fee21cc4498cef02360b8a3c1c1fd18a11dfe65082dc8ef3088c5b982cb18051dd66318cf90ba51dbe0bf8588851f0a3c14684d1002e0862341c3d31139112604c841701e204042c2849308921a0a3b6cd8517451dae08084928ecf2c14589822316050df6020837c8ebb15b4429475b989a18123aac21907491d4e3a98235047627ea3a9ca27046628121c5cab9046a2a1207fc01301fe0e2a3a3c11b08c20e52350c19700e605221efcce11b5505461ef83e10aa202bc0a886048b130a3c078858914c1089e35a8b691756089c55145c98d4217223a2c89b05da25923a1cdff11b20c0446f473f9136261c46a8dfb12ad025e04b8cdc8e7b0a6c14c8bc88b1b165c2c6473b891a33f239cc2b705522552399c83d19f62152398c58f0db5107e004841e8e5f0fbc17a472d88120f02395c497050d1ca62eb8c7508e6068a393c24d044a0042223c2310021105e20c841682ff11ec63140e382fe038c0d24445888a111c15441e783ce352a20ac035082a10640478db08e3f087c55a422b84561c7c547822d15391c7e121822f174908ae5518bab04562f7a38ecdb31afa08845db47079b662f4a35ac6b5046608ec1108b5e8d6b1ad4543821d152d1ad6111823514f9181e226860707bd1a3e0cf81a485b306a416c8c0a890b2ed455044679102119c5b1822116b1119e119822717450b161608613058904ee233813a884f116c21344238af21212179c4df05e5022e111808a848b376c12243b988b6108a1c1c3b9070519c63ec80148af3360c00a43738a3e10042bc83c106e635b2314c4010dc517e60ab809d015205bc177892086eb0fcc2b283b318561c541e2837506e6347c2f5c2d30c390e5624b83948b930bc41bc455b913a0bdc17d82e905fe17242ad89888bb7048432e45c98336317443280891309156e24b82ff12ce055c2ad816f0c8230f4668831d12b1156e490809f0ab6208a2d8c0351a3d156e04e8c7d013218ca29cc5dd02ae0ba41a98197031a207c469809f062205bc3208c3d0d221bc40bc82cf0c0a02bc1048c4c89bb2194083889c899f26143088980896713742e1868e890308c424044a38482089c5d5449d9602089c536448184a6004223ec0350126039c0564463868e09f221fcc6d18910b662708c1a82030b640808c4a886b08d411d8a7487b30edc119823515190ede5c783b715110f5e11d8a80876f0904008438d83860704263800904310d0e2708d42864f04bc68b41d184fa317c0e842e585ee17946ca82e4833f12cc2578475033d0c8622885ea863305540bc421185e211f20c3c3130b5a357465a417d85f2084200acd8b002a003c00c8d7f193602b200ac0150f4505c62288d10821f0bfc69040d3820e0eda036c49702aa0fbc05883d7086218a200ac06d002a1eda040c4971929005618c8d8b02e200546b7849c802b05f424b845f010205c43d583ef095a1b5461e8611021e00543a18c6b19020f643994015892e117c1f784ad0db218f436a8c3d01a61eec007801d003200546358c810eda33cc3b3410f892e117c1f784ad0daa30f4163818701a6043c21f832118d61eea190c9110ef1061e1638743094e31ac488417d82e218446b7875c810305c4040831902fa12040cb8df082fb0c6404081710f560c840c3849708be1fb40be86110ef21f843e28cfb07d634320c3c081030e05c2190c32106860c9c31743438fda1e7c3b2849708be33ec61e87a90daa0fac256431992321eca0bec31d0c5d020621a891901021d6c0ab872d02e21eac1b183670ede02c449387eb191e35fc3ee8d8d08c60bec0be8342810305c43d5838d086a020417f8d7f0bd23632040c3ef08be0b1c2518497095a1b5421c80810631128e1638081090318443ae438d82e2120438f818d071a1276308873089030b1c0b9861101021cc221acde702e10f6667d873901a61c9a1e8c7070b910d0e6a087c2863318443bc417182e20d8c1b38c8e821f0d8c007801d021d099615e8065126d05c648c817082f7102405483c882e305c4036826502e2) (q (ReplayFast.packedGroup 6 0x42e046809506a62d9c18880f10c062dac18782fb00222d8c17482bf0216017444d87f700c606e2085cb63057e055c085819503fa20844c3806f07de15b44be41fd96c605840888af7020e04d44a981b98372287a085c2bf118e068446a8d5506d903c60618197032220f443980f111a20444080c10715ed0256174809510ee1df43bd8101032e06740c8884511f622d4308831111fa022437088f88203025443b82fb0022200408588b5031a065408088448217025417d8353011a0044400887702ae177417483110eba2e1c47b822318621bda04ac2fb06a60234008810b06222ddc0fb81e303ea2e145a98a2500ae0764072803500fe02b404a83a1191d07661a983cb1509042e17d808d002209d417480f1021606340c8819502221fbc40e881f0fee118408381570d0e2be42e181f5056a20845068815037316d43798006821721cc3fe88d102ae065c0ce8499022220f44698081020e19143218af90d821b5c0fa84271a6e28341b483e901ca0f22078c0f10eca1ff43b186e1033a235430888d281e306340c8819502c22084308881e811b0bec00882f705f602340788311066e042c0dc8877116a06340c88195108a200447d806f07d20fbc15388f6837307bc0f083d9027e089c301825917e104fe1208229151e180c12c8aa482170bdc04680f1066e0c44187810b027e07cc0dc81d901ca290c1148603146230b452241d981e20d4c17b82fb0be617842f18249175e07f4056801703b20a440c688c70efe170c46a41fd801600f401a8041052228dc5088593147d076600b8afb052228dc1658a30827f21dc45a818d03220654422880111f601bc2f983ef07e2123447b876911e9042e0f78877116a06340c88195108a2004080c8fb00de1d741f788f681e317cc1a982f705f6178c07882330b9a0e2c0498cde81e32fa4120822905a209245d3408d87a60d4c17b82fb05d217c40fe80f1050a016408084e903b202340f781f313ce2fa451e824105a2039409f408d8b1e22d40468197033a211447d855f0c2223e42ce88fc811b22d40ab85dd093e200404f82d1088a23e420884990db605bc3208c3d0d221b2466886f7059e0b1429d808d0215111649d846908de0682168c38b153d07660ab858f031a06440ca81d9108a1b6c58a859d11f107660f781e103e62fa45c68a3d0482015c03d8035153d0406142805902ae17c42c7835305ee0bec174830f06220b2c08081ef03e6128c0ec86c7031a111442a82bf0db60b42222c4a906a61114097809105520b740568441006a245c51888bb012d1b1e463836d107a066c09488d305ba172e30888d483b30ba42c7805902ae0c3c18882fb06a617c408084a303e607840f781d907b1128e0cb8191107a231c1b6c2bf0db623546ea88d083b30ba417d83530b1e17c402c830f0622040417b81d9118e1ff4222809f151e271c4a38603154907660c6819503b22154430812f05ba184443141d982ae163c15f86db03b20b464ab859d12a5076609782dd130e20840ec809f00de27f41f48ce300f504060ab88ef116a12a40c68191032a04bc422880111f60aa436d806f07de110447c83e911ee24ec15340f185f60bdc0fe85f10bba0d4c168836d01e204046258013002e002c09686c70622128c0f78877116a06340c881950f36211440080ad11f61d4c068806e89470d4c3638c4b0016005c0fe85cb09461c641148b0b044e02b40cb819101ca20f409a8a428b97312c00b80990432172c29f860313d51c6654780ad0322039445a81f314611b1e27485cb0132173432acbe904522e9a2e6c2350f7913a64fc823513d10db649f836d0c0613a45e4436d86da08d44f78bfd13da251a1b6c9dd13b6251c5e642d185ee0ba4082836d00b224fc10482d083fb0d4c19b81fc85a3055c16886970c9205a4119824117950cde2e6833707af08d455642d796c62de416b83d68b9b0cdc5e982411535172e20b876a874b147433943379b0e30b43e242d796c62dec5bc8223185a2d62131c4c70992332c10c405d80b21a0c1a982f705f603c45268c41051a0a3c00b800b04c61dbc3ba842b08e6223419f802d111e20d444b8899061e04740a883a500ba21ca131c2f700b20bec1478c410d060d4c446887f111e226c187865517662f4202ec1910159016634182d7066e0164187888c80b301642f88683066e177416b835305ee0bec17481fd002201745f489e713d2223432a873d11362e341318b67045209045d3826f153e02644398093092606340c887d3106a02b45848135006a28f2131cc6d0e221e0c0fd8be517ce1c1451e83991125017617d835300b207f42f882d70d060bdc13184e907960e2c36382350f6e275c4ec8249128e132c44686550532226c2bb8b530b9a172c295805c8d8f0bdc1a982fb0d060b5c02c81fd04c617c45c389f913ee08743e8888d0caa2ef444d8947109d0f2e119823b170d098e0d8871918da1aac3d5800f0072098c58e8ab914b604d40658835032e1fda131c23b14e2280409a888d0caa20d428a889a83fb2f44601801104761e143d58aaa80b31a0c19b85dd05ae0d4c17d82e903fa098c187887f00b21de41378873032206543fb889904ea184443b8ceb113509be0ac8c3119f5016619b83530d060b5c131830f0b5a17741748655113608341e5887302b233ec32786570d26) (ReplayFast.packedGroup 6 0x177404682fb05d2087416786930e2618142a8802f0216042611a85cd0af6095c23e8ae10192296a017c02b0262076404e82e9052a01740db85dd02ae087416786970c9205a4017816f0932125c2d686950d0a0d4c048808d05f60cfc0ee810b0502072c33d867d0c6e1b3430d82b718f6042408f82a283b307641198202837302341a982fb021606cc0dc420382620d4c16841b9826202341a982f705f604fc00c84d31b1a1d520dbc091011a0bdc3d087a3036e0adc42b819b0c22258a098c3d305ee04c402e8097039e0c3c3d081b8839f252c18888c7031a06440ca8855102a255403783ef07e22544450894e83730bdc1e9813100ba025c048808d061e0c4c3d188c9031a215c15b81b792ca04fe1718cea826302341a982f705f6075c381813104ea0b142f9413185f60d4c046810b0d6a00aa085c2030262039401a85d88057024404681dd06a60cfc08581b7027e2da4551802b03720a540e7827517e613942e182c8839f06e41a98703011906e6085813f15460d4c5f481b701220f4c17b82fb00ba0a3c04b809f03722f2a09fc10b036e024404681dd07a60d4c17b82fb067e089c1208a9f051a08a41478097153204fc14b83b71296073c18882c3118e18440ca89548453042c0db822706a6090454f8091011a0f4c1148aa50c0615dc295898b0b861c0c13a8aa684530a540da8091011a07741a982f705f60cfc12c853f054a081410c826304ea13fc00c84d704522a9a146c35304822a7c17b868300ba223c301813f06222a94439825f110e0c9a113c10b036e0d4c5b382270d060174301828d16d5089e0858a7f06a62d9c17b82fb036e026404883d3013e089c1468b6b0c0631f4411428d852a06d4048808d03ba0d4c17b82fb067e096429f82a5040a0864131827509fe006426b8b6d045316042594227851e025c5b081b9852e252c40a83110322231a0dbc227036e09046d641b794fe08a4547410b86a6042c0db865516cd06de04682fb06a6042c09881d7037206da098c203026209a20dcc55101220f4c17b82fb00ba025c2ff81b9061e061c14b88c9127e0644078828c8373252c18888c7037206440ca8855102a2554037861107e2255c314894e836f02341e9835305ee09ac0eb805d012e180c5b58bf104522eb2085c08d07a60d4c17b82fb185a0924268810b01e206dc1488b6716d6016438182d682170bdc616810a836f0bdc17d8093049214cc2688c2d011a07741e9835301e202b4148802100b21c0c0db8be917e20b5e3018096836f13840de81018cc61bbc2a34091811a0f4c1a982f705f60044080809116c62f4c6c3833704821a0c04b8a9b03ae30b41018a65026303942d840918122040617d801106a61e12048c08d06a60bdc048868300ba223c1888873031a0402048c2fb00220f4c17b8091012e180c09887c3185a361c1b6413185f6004417b8130812f259c4ac80950ec1024617d8011011a0d4c17b81b706ea1c0c0eb84170522080c68b84d109aa162c2258091012e119a098c3d705ad02462258035012204c21bac08d05f60dd407880e51a4d0dd600b82fb002202341a982f708ce337c38182750be50db65ac822316f10b162f08ccb19bd09d617b82fb0be211220acc49706f104060c88d2f03ae14b410183270026002c03e40d58bba0564188881319dd023606a808d05ee23c206ac08d05ee0bec17480d51226223c080819b031a065c4b188c9102e125c0aa809f02de19043218c3d0dae32d4308872b129605d64b2870112b9040617b8353011a03540ba810105f6244c13a833717a109d642b888f12260ad415f81f303c2252c4b28dd5022225840838b0914222bf43018057161a096424e80e5194905d604682f7111e0bec48980d505d231140cb819d0322215c4b188c902aa0b144b08161027b18444b24101911e2d9c5b1860316d604f442b82b5057e252c4b28dd5022204044b0413d8c06066c0c6819712c6232440b806d0ada257a06ac08d07a60bdc4b3408d87a60bdc17d82e9011a1a0c0ab80d5124223fc04a827511ae208c0cb819d10ca262424b82c5130a05844c582bf027a05bc11d823316f104f6230811b0c8a18f409e81f102e90b16230811b020e0204322863d027207d465c41fd8a0214c20bacb7905ae08ec2a88a81021703a42bd40f1802e002c05640d5811a1a0c0ab83d305f60ba4490809511ae03c40cd81971312208c24b809f02de191c32186350dae1cac4bd810b01aa0fbc3ae897e821702bc0588c2b12fd03c604683d311fe2194078819d1046018c205800714720afc634898a81e302341e988650d060bec49080951312068404683d30d060bec490809511ae1ee43dd88ff05ee0ba43ae897f081234642bd84ff0aa203c438483eb12f610a431482d313160afc16b89e113be251c3b640f18812125c08d81570daa1b5c61e864302ea17e41d88081015e0f246a78105130a0e8421583a6812b1ee43dd818d032206544328823131201bc1f483ef07e225fc1ba897a811b0d4c046809516ce180c187831116d603c40dc810b10ee22d4422819503fa23ec30888fc8373066c0c688d30eca1d8c463861111aa15842b385b50ce62982085c08d012a0d4c5b3831101e20bec00882e902161cdc39a883d0fde20d40ca809f02ae218424b861102de218c3ae86430dc2217436b8dd710bd))))) (q (q (q (ReplayFast.packedGroup 6 0x23624b816f044208bc5f4407d805e0634009829500ba0bec17b83d300c30a540308097124101861878313119100be0378013052a017417b82fb067e0ba4016807d093e16b4017811d011a0c3c189896111921044083845b0322065440b8963013e05a432086450c861b1431e86d706fe04ec09c8627097a34dc4b2806112ba23c41f4852e811b00bc03e806f02220bec19f802d00260a5402e835305ee0ba40468b110122041c4b085dd02ae09bc16788d10d2e06440ca8649103a05644c0408d805e01bc0888013052a017417d82f7005631041a982b7011a025409a8107130603545168299148d035601c8d690d56083204acb0f05322bfa046c013005e0adc15a82fb06a600ac03781110e221e0c046813516322c6c01384db073207e428c408d85f600ac06a8013005e0adc15a8353052a01bc088805d0362285408387af11f204fc4c1402f80fa0bec19f806f005a004c14a805d00561c441a982f705d2215c42f85dd061e126404a810901220a640178b8d17ca1e0c06a8be7147a171c1cc88630e0a216a017c013012a0d4c01582fb067e01bc016807d05ee215c18782e9052a01742ee885f09320424048829902221c4407e808d005e170c20e8863173e1e0c106410982ae09bc167883d0d2e064432483790fdd03f6009829500ba01bc42f849900fa0bdc42b830f02ae177417d833f005a00ac388835305d21eac07e86410d220b3c1108223157103f642b815702de1d5c04c83c6812b004c14a805d00de217c24c841100fa0bdc42b830f02ae177424f811105f600ac620871106a60ba458782cd17ee1a5c20e86cb17f60eb43d583c680fb01bc17d833f005a004c14a805d05ee0f4c174886512ce261404b80950112235a037c013052a017417d802b0e220f4c1a982f71a4a063c00b845508de11ac037898b131221944bd8967124216a415b849b023a025404b88d713e2300467d87470ca20e3c359406f85f600ac009829500ba0bdc1a982e9002e11ac237844308821c440c78d2500fa0a5462080110bba055c187806f10c225dc4c3811d0e72024413782cf11a61a540c8863d06c2207a037c61100de218a00bc711002d01be308830f0bba01bc46a81870e8e09bc2a883e9041209ac3c1857c80df0644410806f07de0fc44be88a112f1035601c81fb038102465e88223180502365f58223182d01661318ddb18b100be58482231639005e3c98a5280270bec015871107a60bdc1748011002601744a58959002e255c6928953039e00bc04f8815032e064442a8089118d00be17b802b05d20bec1a983d30022004c02e89591296005c4ab87111a4a073c4a984990bba055c0b78641187a1a4437882cf041200bc46381791a4202bc21d875a805f0d4c17d82f707a600ac008801300ba25644a5801712ae1c4469281cf12a61e7c0d8818d10aa0444083813f18e229c200bc9591bde00bc00b8814805f06743088954802f18444aa840b033606544a78855118e11943ce811519de254c2418da112a1004e00982fb00561c441e9835305ee0ba46368c51021a070c0e08c71071a0834264800b00720a4402c801702ae02340488443025204bc227843f005e262c431898311aa0c44044409198e202340ab8c91038200e46368c51041a043438882e90552110421f814d075200bc47e8863130625e40838069142a283c1658a12805f00bc47c82bf10bd023638e8706805f0234422885b0a222efc017841d17522aea046c1070db600be2e18766802f070c26481c100160a4401c838d021a23c44b280170552110421f814d12c2215c08382bf0ecd005e47881c100720434628871105d2110c094812f089e10fc42b88c912ba258415f815500d21264083893680270bec01583d306a60bdc0eb87031886004c00b802f12ce01f609e8962805f0d4c0eb82fb05ee00ac3818c43002e004c0178ded0d05005e2da8ca10559004e17d82f700560d4c3818c43033a065400982db0be5004e38181d70026005c0968245055a09ac134844101820f6c257402f82ae0bec17b802b06a61c0c621828503ae1c441e982e9005e26244c385a700fa218406a88d3032204bc193881f055a005c07880fd013e11041228d7d085a26042e186da80fb0d4c09485391a2e126407e842f130100be17b802b06a61c0c0eb802f031a065c09482ad1a2e16e40098017047a09ac134856d018100be17d82f700560d4c381828503ae1c441e982e9005e068403e808d0c9e184443288d7195202bc1348271185a36aa046c49702ae0bec015871105d2190c0b7809d1b5501f64c588d501aa218a017c2fb05ee00ac1a981d70e2206441938013001603c462c84ed1a5232ac03e402b85f60044046835305ee0bec174802b0262076404e802f0216024402e894b036e205408f85cd185a04220dbc157032e06740c8885512aa231c6178d6a8123075c085402f805604c40ec809d07a60bdc174829500ba00bc4b3809502ae235c67d864f0c8605bc23f849704de262410e819d023e208a017c29500ba00ac09881d901220d4c17481b9005e047c0db8197033a06440728a250406261c46a88630a0604d432e4203856e184443041b790420adc30887ef0336207a08fc02b02620764046835305ee0bec08587bf185a095c2bd8acb08fa0324512402f805604c40ec83530b5a06dc14a805d02ae) (ReplayFast.packedGroup 6 0x133428e85a2803317dc08485e519be024c00c85e30bc2177c016807d021a15da03ec5fb036a02641d2823110a101862cb80d4805b025c03e8061081200b204cc5fb09e206d426b8521038a0d54004831a805b04240da833f0af615fc07f853f04be18ac04c80ed1ad208c4016874901f6135a04cc53f012634e410c409786ba01f60848061012e21fa030ccaf013201f40aa849708c2042403082e9005603bc1f484ad0dae190c0b680170a2d03be2bd825f185a03ba030c109013201f400985fb0b1e042c08781730e8e0bfc649835900c2254a03ec07d0133042404c8113802e004204cccaf0bf617dc2d08cdf0012024c62c844680fb02642fd802b00fa15dc12e835a80fb02642fd81110056042403e88d1020e2bcc5748011047608d45358b2715c5026624b84610b1e026429f857b07d212b436b851b0772076c4684099821232bc10c8093013231f2087c3e90af6043612e83548217046c1dc86bd06aa30f4087410985f60d5412e8db881ff15ec27f857e81fb03a41c384ff0af503ee2f085990be9006e1b2801b002903ce267898281e3239c30888e481ab15b400a8d6c802713ac14a80131a8102f6076825f0af502562468d0305a502461158091012a088438f409581222eec11b8a96812308e411d8223152502362e588d680a30bbc03740498222241c01d401b87fe0f82006c00d0036044a01dc2d3191900be23d82ab0ce6315453040178056005c642802f012e055c02480950bba01f417d82e900761d8c3b2883d11a6023432086910c22235431782ff059e082409f80510121023664288d3092e02340b7403b8056005c642802f012e055c024807d05ee0bec17480bd10c2023407e864102de05a424c8105081200ec05389810af60dec6168090817b005c017809702ae012404a802b05d2125c30880d502de0ec404e80bd020a218c2158d1907be36ba06ac4970622055c2ee849f0c82190c61e86f10dae33ec0bb8319086610dc21d80af095a1b2430283e9075a0f3407840bd802e00ac17d808d813a00ee2048d1901e631440464017805e025c0ab8049012a177424f807d00560bec17482eb01aa005c3fe87250e46207c1888611104211ec15586e1103a115c05e809d1986163c3398687076a04141e283c70eb20524258803a817b104424b815702de35ec32083e9187a1b2418c83ad079a02bc6cf881a802f055c04f80170ec61d94469849702de191432186c10dae1cac30888cd11aa14a463a820d0dc21d642c7816711a1005e04f81570bba0c4407d8017092e18440b786410c8630f46e886d7063225f439580af0ada17bc4bc4017813e055c05e864f0c861a4c0b782cf093208244c0846f002e024207dc15701f61ec43d986e1130212640b7864101fb30f405e40fb8622055c2ee849f092e05bc3208643187a1bc46e886d719f605dc18c8433086e10ec05784ad0d9218141f483ad01e315441f184eb12a103560ab85dd107a1fbc4308311013e125c308816f10c6190461e869102ee1ccc1668117063a0a1416e40bd91a633ec2758954812f00ac1758095005e01f44398899012e00ac275874b0e9a223409081510dc2225a04bc611113502566b7807d0056025c46b405988de005a028c1c1021a1a82024c051041201242e08133005e055c03e802b05ee0bec17480bd0222025424c81070db605b457486450d82109c27180f115c601641c68aeb03ba160c1ad80d50b22095412e8a0b0df62b9457a8c671aa503c611a8af2817b02642098d2508561c4420f80fb19be273c249409591a235bc4c285dd012a0c44137831d12a501460158b5b005600040248c35026601f404e816102222bcc08388d100a22602048c00101222d1410e8b24812b177467783110c9e2cf434982cf04462d3a024c02b00920824000807d012a23545a582b709d6231a04acd6f00920824017802b05d2025404bc55b06b502566b78001026633bc188864f0112190c04a84eb05d601741018b4a812b055c4c18c5d130e125c319816e809300ac048802b06b60bdc17d8099036a01f46b7831d04ba02541248093098e132c26885411a6216fc2f989cf1176104c249816501e2012405e80ff084a1cb204ac2fb05ee00ac04c808d0e220f1a048c001166902360468435164a08cc53d408d9642370c53c407d805634b202ec95512b218444ab402f85ee00ac0178d2d119100be17b888f02aa00ac174805d102e01f4017864f187a190c36a8c8512c6125c1d8816f020a0274046895d0c4225840408ca710ad023622e808d095901f617b802b00f902361f483eb054e257a03ec4eb129501760aa809f00ba258462e8963092e05bc3208c3d005e252c6408dd500df04f44b3405d82aa12640b786410c8a30f431e802f129632044b3805d12c6066c238885712ba046c3c6405d893205bc32186d70c221cac0ba402f82aa32d46688cb112cd00ae17b82fb05d20f4c009829500ba01bc017818d032e0044015896712c2232440b8499196a05546fe402b85f6004c017818d0022065c0cd806f052a0174015871105d2055c03e88d10ffa234c04f8d7b07de1c54467407d80260a5402e815705f60f4c0178011032e066c1748cfb0c9e190c03e898902b2208a03ec01319f6193c321829500ba055c17d802f002201f40cd806f06a60ba42d685dd04de023429c84991301)) (q (ReplayFast.packedGroup 6 0x2bb41a2834b15e22bbc17c82d515e6000400840b5816a21943c78958816b210c2d988da8037041c0b5400d8162034c05a800d018622f40a981ed031218540c48499003606040e1833f023e23ec3d9896304f200bc0ab819483db054c092847b0b6a0cd40bf86f31a1106260c4819109320cfc4b387bb0f7223fc4ac8157005e09e415781958b92178c2b08177057506264b3830112b106060f68954816b057c2f280b480370c24182898c801b003400d88bd0c2a207a0a9c52b1a2233ac3c4844d0b5e166c28a80d506ce351400a40b5865e02d41738015005e158410a401b9046003620d818b0172006c00641378a1e0cb2069cc69016207e409b861501a6218209bc86501a7054c30a815300d3034c0c880690b1e1b6c0ab896680d306442da845b093217cc67584bf091a01a446084210c860da436b8cff078101a608384991202266c15c8069026e18ec31e86430a361b640b48427050e02741b48dab1051034e0c880d312b105ee2c7838882a7070c20d8111044e0cfc11582fd02f6163c36d8153031105ee10d833f045604bc2da8107093217cc25f848d0922065432286c10772109c1b484e302f60f1c0d3824b01562bcc0c08ae315d2339c2a78a0b0dda07c42a18d42832b17cc2f0857914921f240ca422b820e17dc2fd8aef091a163c0d383b918fa1b0c04e8a82844f070c4aa80d3820e16cc08e80d30562163c113863b0be60da4321848d1b8a0f1a0fcc0b103f208ac116c61510c108ae05881f90c2a057c19f81890bca17cc2c785b312a907e6432815f067e06244ac833f0b66163c650817483d717942d981eb0b1e377a0f5c10701a628d405f419185da259a070c0e110dd05ae304834102aa12640b686450c7a116c332834519710566194815881c323a470589a0819b04e4066816a817f076c0c88010816b02fc0fc400d824a11ec387800d01c202e405a4189866a06220acc1290b6a05620ccc5ad093e32d40908c3a81a7116c069417582be0cbc0c140b1928602c467b8956816305d44a18cb7033220840f5848f11aa25940ab84750bbe308c09083f5081625f40588978833307ac0cc81759b76250c669898711aa208465b8965060635240ba897c8163116405885a5090507ee13981fa84531b442a441eb99ee250c4318cd3196e250c1e7874303d6022411441eb92860ba4176898f056207ac3cb422991b2247c46f4227893232643448426844b041c43142218c1e1834228868a843f093409e8250843b093468d825081db09340764203883604440838aed069e2ba20fdc2af06a107b615788fa83b3234c4b18155093205b435f868683870bb44b141b9880e12ba0c7c18f0372006466987868373260c0ec86131309063e00c81b9031e06e400c81ec8373334c00c81b903da063e0e18613031e27020e1c9bf0c2a270a0dcc0190ad636ec40e81fb196e070c0dc861711c62674286806300ca24246c789b48387070c43541b9837226fa0fdc019037226aa0fcc1250d5d076e178801083b300644b64185832606120e0c2f7027d066e0b3831f038100660dc80190336260200cc01905d606e44c040198056028400c40b181620e041f686ba803300ac0dc8019027e238a04ac3f70e2a285c04a401982e600640d041d78afe0f041be83c481b305a442580d8837303c444b417784261512042c0850e5505d61d983f70ad21c343038c3681e303c40bb40f38d7215e40dc40f181e603c40ba41cf881205ec670857e81e335bc6f3849703ae15e406e881d002603c43278c3d0c861b540e2872b00220bec30e848d0bc617840e78df306e5073e4db8611137103c607881cf19f61fea0ebc47b055615e406e875d0c5220740eb802b0bee17ec6ca848b091212342cd87ad19c9075e24b835b06ba0bfc17d8011038a190432186d70e5623846e889b2839f264467d88e4838b055c2ac40f381e605de0c6856b1a1605da079c0131ade03cc42f413f86460d52079c0dd103a15e424b80f312a618a408e89750f5a188c15a813f11f1070e436861710cd03ce25580f2837316d4379802f037233220e0c02b06a906e61da81b682f310240bc41b7881218920cbc3e700290656373820c831f065430a818e832b26b430889ae831b06344c2417998fa15fc2f983b50749028e0518c7e82eb05e40ba8176831f26bc30b89c282eb063c0ba4191813e05a20c7c179031b18544b64179995e25820bac1750f8e108c4cf41779306185c4b64175996e26120b3c31f06b505961908c6482b3373c01b404b809621820a8c1df172105262b28288827b00fc6f441318ce617ea087c10f121504b66fa8e091c0e25ba08fc7a50f6218543dc411592062412087c6170c26243207ec05d11aa048444d8979130e235422e839481bb0064318809185f6044a00cc09100320bec128824d0bf613c40d8810f01fa037400d85ea821f3644048c011002e0242085c03f02131aac2fd409181223462077c0e506b9006e1b3801a812303bc008862b003234c404840ef803203b60088097844a025c076821f04722d7a076cb69045a2d5204bc2250ebe08fc5f1407d8122004200cc0190212025c642807d06b9025e0848d6f0032004c015819d03220d5417f8097005634e204cc09319be17da04bc209123a255446989891132258c2ee82ef04dd01f600b891c803300640848112805b) (q (ReplayFast.packedGroup 6 0x25540068001003602fc2d4812118520c1c03b865111f61a1415081cb03be07942b58cd50f3215ec2068c9709da01e40758b22830b006c40f417782ee05f667b816a82ef05f400d81811312255400d81c300ee09e413b88fb0022006c2ef8cd50ad615dc29387b10f6605dc2dd4181803605c4469417d803632dc4c441718002184c08c8cd302d7006c4c4411789fa074c6df8554817f0acc4aa405f8002185c430801b8002184c06d800d00be02fc1b8818f003605cc19f878710c901de00082b300ed02fe02f8173067e10140cf405f81a6017c20784af0882335402f8c6f11ad017e02f8d230bbe0cfc65d878680bf348c05f80db001a063c0b588290ffe1fd43378825066a000415e8639022e19bc412840b1062203c404805f145d05ae05f80db001a063c24c8001081625ec4b3819110ca13740ab8264817f32dc05f862d11ad02fe0b58cb70816326c0008865104613746e4897b017e0194666416b81b600340c780db117a32dc473415d8476220a0a9c4fd0aad00b6262802c829b16bc2c641298932109a013c02705e5047e1fd83828233185c000400d8b82003207bc1e901ed040e6d18b4881b317b46b68da681a7184c00040b582420a7c61440018002003406980b51a46063a069c0db016b02d400080f1001a0cfc0968cd301a60cfc08f81a508de040c66a84510c9a046406c800d0e8a1cfa06cc00d0232036467b8615001a0cfc08f81a501a623ac4198c890606125c0068a490c8230f46e88a031a7e26f206cc7cb0f9a036430a89a2823f003430a8dbb1315046608c800d196e262a08cc6150169034e0698103801a03e619f812c81c310242f9873b01fe3472069ccf701a503662de870b0ac615742ef8c8c81a7034c6698cb101b1037e17c801081b3003465b8745001a218c006833f11aa1e4461e869f18420d42069c0b5094e0004006818f068e0d3466980d3058e037c2ef893919aa0dbc22085b701b21d043f98e0101aa09dc0bb801081bf02d4000800d031e19c466a844110c6036624b88d50cca1d1c08283e914be1ed439040d3801a32dc4b240b9867615ac05c8220816b00344c340b186ca0d9c0cb40698676182a006cc69001901162ce817e801b0034058846d0b3a10ac6928c57193e0d8c02285b502fe01a40244045808a125c05a8615193a10ac08289590f7219a41748392816b011464e80b50c2a1dda05acd2506c61b82022cd2506c60112058c00113020cfc4a1818c80ef0c1c2e2407184260872034c46d0b3e1752030c52900ed00366348001001a185419c8981008b1ec4370403b8b360182006c00d000201140348c9d02c201c424b842b020a208c0588a490c861b5c143859d08da327c62b8d2506c61ee44bd8377007502c669283630f9e3452038c069193a058469283630fd23452034cc1f13090116000802906662612006c4b5001a0004022859d02c2062c35684910be5011630a8980801b000425a84a9183e003437a859d0fca17cc24880450097062c35640458bc610ac2ce846d0826011448380f905a6307428085ce80531794702400d81e22702000c00d1a46003419f804b0f1601a4014800d00021014613845510c6126403884211bb200de1b4803680e300044b2402980d20004058887100520cd409780b100d200044d1800d184e102c22089bb101e28bc487404b80d2003463780710002012a04dc3ad1a9901c603880010ee61dc442088df0cde376418285dd02ae0bb446086410d220b3c29d86db059a160c32286c10de2126422d842109c6127c2c884c30df616ac31f8605035e13ec08c843c80e3000405889a310e2382c4754029800202c44d1802910e101a6006800100d211d43168371193612bc00883e907fa208446a821112f901a600680011936102c0ed801100d22084431822512f230e40f58277013e006c06c895711aa0fb4195897c80d30034000818511aa012e00d8862806f0eb41e040298cde2652006c00d0c2a00044c3400d800202c44c5400198d200a4000800d016200dc30a81c3016a126420d833f009605fc2c780d303b1012e4b185dd03860c2c19f833d12aa30a40908669030e09bc32881050aa20824342804b030201a46f1403780520034000861508360cfc03880df0516026c01b4071816a0c2c0aa89551852193c61e86430d3e01c44aa8499067e05b40b78105013a012c47d81fb02fa247206fc1290b6a0ca4154407780ee10341d54069839609aa014c001001a02c463480690052064420d833f11ae05540bf858f1312115c34380d3820a057404dc0f3034901a66348068805331a419f806911ae05544c48457005201c6174861e805305fc2c781290d7211ec34387bb020a00bc0ae8103029a069403880df01ca01cc6418029042e0eec04d40699312235c22b89590f721eec1838121005e0e542b086a8809705c423d83c3034a1c3a000c00d01620004034804b067e331c116406990ca012e034833f198e382c025861512c5012e19f8cc7009501a619f8cc700d2034c19f8cc70346080a034c33f198e210c025c06901c1000600680b1067e0004663811f06161824025411f867e331c05a40d38c2a20fa05ac61511a500062f28001016a219447f82b9073a322a05ac00108360cfc42188b7020e0ae4634811103462bb2000c41b067e14ac675811109ba163c05a85b50e52) (ReplayFast.packedGroup 6 0x7dc4768b98816b001c0a381fc80ff00e403f8b8a8073053c01c81c903ca02d20e4ca3b03d22f3a0a7c14f17162d440f78b90829f07240a78b64839307840ef8bce807300e446285fa83871a642fb41af995e02620d6c5f70c3e337a0d4ccdb0bee285c24683c0833f067c0cac00111e50456385862b192d00c62e38030821f043c08a418d8bc218ac29e418384ba15ba098c5670ada158400a813080af13fc2958183030900ee01d8195080a15fa01dc5fb0312015c01d818c833f21ec43c4185830a17ea0c6c0570ad6015c0c681918bf606240cf8190834b00542b38cda833f13c40cbc0d106a905060a3814108a50656315818900ae064606a85e10bed0636454818d0c2e1854459418d915e184c4584189836206d4393400f89fe04f46f4807d001e060a0c2c727043a05120c1c1b50a7e04c20c0c1b10ada00542b0835504ba01f468d820d0ba6148c60e40d184ba1c9a002c00501a2032c558417d89aa03520b9c3f7002a336a03dc4fd0a6a27441df821b048e2f645d284df0a961ba43778c4f0cea0d240f48ad30e9e28ea02bc57b00ae15dc1fb807b02e317ec2fb848d1a36141a03dc01509da06c42908cda80ab015403d814106b9054640388090c222012067c15104ae00540658a8b155207941a7825b0ade0452002c9ff019e00120a9c25b02a3034c4ff80c7140d01f6128807c8203100c4ff40d38192032c53440b583c6292a03fc1f5172101e61fd80150a3d01d65198a57145609f433d867707ba313c0d6405780ea01e45b2807f00ae2e2c0f08bce80ff02d403c81010901015e05a8057090200d403c89e313ca01d40ee8727012606d403d807f08f2102c1f98015003e048c285825704aa2cec4438d41034902d603c8b6500ea28ec0f98bce80f301d42408079016a034c5a8814f83c62dd2069c1ef02a102d62bb80b50af501e603a8079144607d45ba407980ea07c40f78a4a80eb01d403c8a3b01a615ec10d848108fa1c9a080c0e51675034e2bd848100f202be5ef8be10a6a2d9427083bf0a961a045ec407980f215ea055c463172501e62408079170605cc0694079890201d43938079043602ac23e8a228157086c2408727046a11f452a407989020efc393807917022dfc29a84df0a961ba43778c670cfe118c5be825b1592356412a8b5080f301d424083bf029e00441de87270aee0fdc20080b5015602fc08084e102fa01e437481a918ce356456c40ab802a02a40558093036a02bc6a380530e9e030400f85210a4e056c672414f94aa2944340817c81a70efc60681a90cb619e4069827c8257288c11a8a54820713dc2e3834f0a26072413e410195ba302c6ac81cd035102fe5ca81a90cb619e413e834f172102be20a89c480f314d42e840758af601d45b28bdf17c214d42708101066101d624083bf00ea00440b98079017e2e045bf8ac90a6a137c06480af16a236dc37f8666815f102405740bf802212041df8025046a053c60584e7017e356c5cd40bf8902004411a8153019202be008872704aa301c1aa83470ff101e6008817307d21c9c03c8b8104ae14d40b88b5080f300440b98727004a08d44fa89f31816139c12b8b9b1b6e01e433386a506be0e441cb8db70cd61a6c05780110902024c12d8171180e14cc1d78553068e086437582c70d6e0c5c18a8121053a1aca03ac481077e086c03a8c11170630341a186590cc6319c37784b702562e7405f810315bd04ae02681d280eb086c393812b17022dfc29a84df0a961ba43778c670cfe36dc03a8b5104ae2b22095c21b0e4e009416c86590cc6196c63386ef0cf236dc03a812b02fa095c5cd417d89c235820bbc88b17c105ce6088235170505c627e825b1aa61304603407980221c9c03c8c111b6e19b434e84bb04b6180c6034079846a2e0c29a807882d7086c0b8816b02e62b7c5c18075004a0e1416c41739b6e199c633865b0cee0d0c03a8ac882e330445c08db7004a073416c416b843605ac5bf8b8309be14d46db82290ccd05ae10d8727004a0b6432c865b18ce19e46db846304b63022099c13316a1054e0748b4c829f2b4c11a8adc82672e2c11a8b9a82572b6456f8add09ce358207ccb8b16a22e6c56680f90685046610d872704ae2e2c5a88b9b0686196c33c846304b62e4a081c1a901f3196c33c807481a70d3c5ff40bf84ae1c9a05ac05703fe02d2011c6a7004502d601a80e7115501e66db8dbf02a501d6064827e80d301a444f8311115901a61858303114500de2088129006e121a02fc46f0031006e1fc83b31b6a1292006c42b12d9000603481db00ea006c02f8133067e01e40b981a300d20004006833f05fa040a006ccb7001901e608c818080d301a403accf7001b006c00680f880d3000400d861712aa017c099800d00ea19bc0c780010c2e034c02f801b000226243d987b100d215ac30c88d30aee163c614850f07a101de095815b030501d6000801b0c2e258c65b801b0002185c3098c9b1341017e08c80010c26017c03a816b19ee0bc400d81c30036000405f8955123a0b842d48307050a02d203ac05f05da05c400d88e9196e237202fc17d02ee06040b5805f0036000405f818500ee32dc4aa801b00020cfc2d4812118520c1c3d886510d0a0a840e58671192615ac66a844108a21e642bd85271c021b7c03a821304da038c0a740778036)))) (q (q (ReplayFast.packedGroup 6 0x2272011cd991841008608d81550932041c5208c98803f3254322864b0d8200da007c571002a06d40c1400b8ce612fa002ca6f155e107455b40038006001412c87270a1206cc2fd84f1008100162bb862b000615dc28281b30081000e00281dd007600040018b9b1716003c2e0802300162e6400f807d1516221411d8acd004209ea00fcb9909b20814103835506ba2e445c581dd003d008e00785c100062e6c5c5803b000200140ee8023151608ec0058b990042057413d8b97159a2cac07180aa80431364013400f80062e6c5c5803b000200140ee8025001e01f4545823b00422e6426c8b91110a171c566827b004f19ec33c81630da212dc289402197362e2c545823b090200ec00081dd040228ac0658020803f03940038b89004e088c13381031739003e0128003173600ec000800503ba003c00f857f0aee039c102800706aa099c013cb8b1712088c566820b0115007e0018b8b000a07741008b5102660d5400f83bf017d00960018b8b00760004002800f004601f42408a8b04022e642bf85771722097c2e38acd018e1024416402380062e6c5c5803b000200140ee800b1732136401280231712088c29b8c7680430a0c33c86d10041008e0498247035900862a684b90a9d000e0108577004601f40868002804300142908023090213b401040238006003c0778003001e008c0c88576804700d4001803b000200140ee82010e4e0d741aa8093110a02b410d801f0ae60efc057832304fa068433d81430a8600cc16c8ac91b8e2e0a00fc07f0e4d003e002800b040d001e04982471aa1000e00380030812070a003c003090201f40c4803b000a0774007857f0aee0fa429f825f000e33ac2c784f107ee005460e85d71a2211b40d38b3b0046007c0638ac4803f000441587f1103a041c17a40078aee01f42bf825f0aa200ec000840107ee001c00f8023018e2b6c56a85c71362269c04289a880472acc55a8a6919661364035401f905620b43088c61105d001e5ef8bcf17ba001c569400f800a000c2938521031205cc0e14003800602a40858727012606b2001c03b0002062400281dd001615fc2bb8025007e00c410d8247037e003c0018925011e014c6a38415002a007c0608401077a099c06a807702b6016c40884930b0e0502001c02704fa19ec33b83dd189e008c1078add15b6358c27c800303a5008e5dc81e715a1003e2bf803b0002003c1df8023009a09f433d867907ba1b440d581d3096e303a011cbdf174a2f745ec84d90a6e008a018c00b02160096102800480430624020400f94762954519827d0cf619dc33c83dd189e1b446b18003096e074a005c0050a420092003c4d9009e0082002c005001e15fc01c80310072003c2bb800b000a00f43148006807300e40ca803a807b0d5423d818101a1003e007800a806303ac1ae400f8a3a0092005c00f0aee15ac00785770072002c087402797be2e2c5ee8bcf15a613640184025831204d2007c189001e13fc2b9856d002a06a2007c0050af60e8c08a80050af60e8c01c810f11da18ac06e8481006a17dc02a8d5f091602d41ae400b821a0612002c00f000a06240984005800a15fc204800f000a00e40c4802514562e640058027100e171c5c840278bf613c45c580c9159a24940d2400b971600ec00087270016032412f8acc804b00143cc802700720014012803b032a05442fd83551a36054c03e4027807600e40078197032900965ef8a3b17ba13640268bcf0043171c367400f800a15da005cb8b173604cc0b58b50800b0014515803902e204cc008811901f1001601c80050016003c393810d007600043c08056801705c42bd84090072001401281890076000400584810e4e062401d8001035e0d5401e802101ee03a452a40258af628ec2048b650e4e12040c4803b00020094005c7810bce067a002c005007204aa002c027001600e401d800100ea15cc03d8005100637dc0a8407580ea009c00584ed0072062401d800100f601f4062835504b6034c1928150818b1e040878803022a06ec067407b80ea0134013800b09da274410d8039031200ec000857919b613d469d827c80eb009c005803900760004525807509fe13b40c4817d19b501d652b84fd00ea01f40808dc703a2281c14d825b149d01d64e8821b048e01d2013c027001636e42b9813d017a01f2013ca3b001600e40138573027a070a013cbcf009a2f7c5f0857b0a6a009c5eb807b00fa2a7412d8ad3018a05442fe811680f7100403d41358c5601062bc8cda804f14d43018116804b00945ef8093035e053c10d804105b2222c5ec866117c209842b9802717b5002e01c800b025703740a3400b8072002c09a8a55028e0d542408727031200ec00081af025600f209ac0390016051c09a835482d7009440641358072051c3938481031200ec00080dd007a008407481af0257097407bc481008205aa074ca230256138460d86630dde153a01ec62b012615e40568cdb043613d412d827d0cf60f740e98d57009a281a005c727090228ec5e7814706aa0d742fd8bdf16ca138401d8001001600f4074807e807b024c056821b111214d412e8be080170094005803d160e04d40de86590cbe03dc3468bc70582161416f8292829f2f7c2fb80ad0af2063410d8176828f3184087407f84ba15ea01cc14f007201fc5158b8b1722) (ReplayFast.packedGroup 6 0x235c3dd800308be048418685a1072a187416983e901fd000e6b7800d002e1d74009800305f617dc2fd85e10b4618ac2bb855100da25f4308897e800732bc6b7800d0956004408980510005004e6b7800d00160232006ccaf0956003404880170032004c1aa858905fe019400e8d49003e00866f985fb0b3603542bb852b043e096c10980b1005d007e008804f0f4201544af401d8956002c04888c90eca1d8c027802f0a2a17ec0388010801b12ac0058017018600640d0800d020e3304275802b10a90036255800b002e030c0d0809102222bbc00684ab0016005c06181a1003236441ab807b05fe0072006c4ab0016005c06181a1001a232200ec15508ae046c4988747020e193c32886430c7a033200bccaf002e037440b4017802e35bc06e8032802f005c06e84ab009e1c8c3928011005e0bec2f185f6802f002c25580dd034200366c8801e8017002c65b8001001a25cc005800d0bfa12ac09685e502be15e42f985970b360cbc17380d901aa14742bb400b8016003401a400b8002002c00687a48017334c005801709560034096859d1a4a315c1b1802e802f334c255800d025a005c006800b092e000400e865312da1e9c4b9894d08ae17742d6830f004225ac08f802e80430fbc25686d50de215d4302401d802e007400680010076055c0058497093625b44b48973129a10441f8872b0bba16b418786d50db21b2437886b1075a18142a8802112d60fdc0eb40218f4e14542bb813711e50076006800b08f605fc66487950b1e143c24b800112da25a447983f10e56019c36c839f0d620da4351871512d5005e66984ab001a04b4006800b0002206423d818b024a341c0a58073002e366c0ad804a802f00741b180d6801b379c005c4ab0016000400b81a7092e206442c800d02ca0dac4ad894d02ae047401289710046188c4b4802118c20ba401b81050c410086000811112da0084576402580021e94211400d8002005c42c800b103212ac0d3812d001a00940af85e5005204444b689cd0be612942c7872f12d5009600b8001095604b43d3802508da167421586f5193e315c02440258002005c4b98859095604b40068461001620644ad81570bba069c254811112da27344e5802500a6202c4b583ef07ca01ac682405382ae125c24d807f0136124a012c4911b2a17cc1748730802f31ac65784ab002e01bc027801105f604fa00bc00b004a066c02d80170a5633ac0b0858f0032041c05982f4803f013c0084017802e004417d85fb0b1e167410e8019036a041c17a83e907e215ec37180ff0a7e1ea43394017892e12ac00b804f0f42252c02988f1072618ec03186f90a360fa400f405b892e12ac3918815102e00cc027801105f60e4c2fd80190b1e041c37e82f501ea2002029c8f109e6252a027c01700a500ce4118611104100960e08c6b004a006439a84ab10ca1844431803305f60e4a012c00b0fde009442a8c6b0057215c39a84ab0056217401982fb00a900ce42b8077108e005c001402b90ca125c30888630bba0c3c2d687370e6a0fbc69b86d50dae1bc43218605038a154400885770c3a147429182d2804b0c7c42b84ab02ce17a401580770005002e05c800a803f00cc078400b804a002c06e8497095600040968973129a003400f895b005225b43d287a70812013c424858f0dfa23ca00fc0010f4a1e9c2ee86e100021e943d3896d02ae125c24d84090102165400f400b81ba12ac097817501ba12ac09685b501ba009400087a512b6016c4b6800b12d6020c25f858f1af20ba403a859481070374000896d004a00343d287a712d20fac5f7804e8017037400087a50f4e16d405d814900160ecc0db8d188017047c005402581ba0092040c40901521a640bc405b8b3a016a03fc157092e003465e816c801b00040828107001901ee42b807785de211a03ac0a90812073c05e825080d70da404e8ce880ab01542fb40239bca008a034c00f014101962f0814c80b715e40704057801e336a02ac5790129014e1778002809f17cc2f086e71a310136208810702521b141c8813880830ecc1fc8da9016e028a01ecb0b17da10745f9403b88ae269201cc155010100de520813a806b00044ad402786260222010c001020e2162007cd23004e32140dc819d08e6003c0108839000221a2010c00f004e32140ce8021004b000442c4021801e009c0dc8441190a067441b861319aa20ea007c027037211cc642819d001e00840008970804306e4239889a801f009c0dc8473080e1c6c007818f190a064c0ce82e900420004465400f804e06e42398441190a0674203871b081600dc17e80a907921a6462985f309de003c012818f082200d2007c0a90e16003c1274037804e06e42208c85033a224449e8024804300842af4035990a064c0ce88750236128420588a5113e06e422a8069115a35ac2d385dd0ca2195c35987170702181445385511bf100c621886030871009e63480268043170c0104027804e00ac17540278816309c2028469004e0ecc0eb4027880a309c234840b05d2009c0c788910062216408380330d86192c372816902ae02744cb899907920da4413838100ca0fb41cd403382520ee41b4817a8063063c64d85e5122a17cc2c78859020e0ee4361864b02d2027c40c4027804e000444d402785d610143478c270882020c00080258c26)) (q (ReplayFast.packedGroup 5 0x31840964021801e187a00ec0dd0027004c00e800d103d00760008819001e00540198393003900060008013801e3182000c001113a18540098898802f00b4001401398d20004309889a801f003c0098091002d004e00780210122009c0248023008e055424b802f0122004c40c802105d2037c04f816f0c82190c61e86d70e5625a423b852512e632d44a680290ca614a42da896d10b21b4c2e740138122004c010800f004f32dc0964013804200a4017809112da115c208894312e6003c023800b004e068c01180f3129a06641bf806112d20e040094027804232dc01080350052009a01ac0910069009e017809112da115c2088973008e002c011815505d200e44a681210626009c0cc808710b20dfc030896907d6004e009896a807302440178973008e25b422b800b00460554010849b05d216d40ac8859023600e404486db0c821914300858f0c7a1b040268040804302440178021004600ae0058890804300bc010897108be256c30889731122177c67a894d02420c341ca83e90ad615ea010c02f012200844b6804b007a250c4b9831105d2224424b842b020a19942ed8859008a2532010c04b007a00bc048894312e6005420d8457092a00ac010881907aa25ac1fb83b30dc6075a025c0230093002c023c02f01222242020c4bf12d100f6017809112b500d6007812c805f000430b889b1286185444e4023801e234c00a80911196185430b88d70846235200dc035111d004e00a83b3005e31f40158023014e179420c801a8023086c009400380060042010c021002100ee10d8058806f086c084402f9b7a0042016c21b063500ae10d82fc8033000c008842d000a0062012c09100060512002c005004a08dc11c8abd157e10745394025807a090c24240058ea2001411d8b171816107460940238af20102010c5790101006e2bc801a803f15e428a4015802a02440018011036a06c404b401792de000444c40158f4a00043a540138462026404b400381ba0bec09f800305f617ec2cd8df3002611cc00a8cc48027000c17d85fb0b2e0d546c880210341000e001800d81b601a2001c2fb003e0d5417f8d410646008c6f9800d130e35bc00180fb0b4217dc06a85e30aee15ec03c83e901f9003617d82e51ade008c6f9835d06aa0c8c0d08d41003e00344c4805d11a6258c3d985dd030e15442bb862b004a11bc2fb8cdb0026005c29081270246071c0528252804b18ac3d9802d19b5003617d82e51ade0d541918d410c220174006806e804735bc44d8c871139007e17d85fa803b000c3fb401585560ff400a8056802f122c244850105a5004e023891704a5003617d85fb1312) (q (ReplayFast.packedGroup 3 0xc00881d50016003c00a802506aa00ec00f80370012010c00b88bb0006001402f80188023003c00080031a720042005c0010016004c061800f03420d72005c001001e04fa000c001001a003c005896918c218a4096400b80022244006896f0016232c009875d12d60fbc24b82870dba1b54090894d19ee00c44b940138002007400d88cb002631bc015896e803700740008891000200740098023003625044b4401b8002007400a800f003601544b5401b80020074006896f08ba0054011800f004e0e4c4b6841112e6125c009838107d60664256894d0daa03cc61e885919de008400d40279286008e006801d001e) (ReplayFast.packedGroup 1 0x340038005001e03b401f80010006003c01b4007800a003c03e40058026030c00880070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20577 : (runProg 6 (evenMask 217) (s20577,get4 s20577 0) p20577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h87 h88 h90 h92 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4786 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,Z6723,Z1031,Z1031⟩,⟨(R u120 (R u102 Z2087 102) 120),(R Z7741 u92 92),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,(R u64 Z3218 64)⟩,⟨⟨Z191,(R Z5090 u78 78),Z191,Z191⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z6936 u92 92),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,(R u45 Z2301 45),Z3553⟩,⟨⟨(R u65 Z449 65),Z5372,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1573,(R Z7215 u88 88),Z1573,Z1573⟩,(R u113 Z2603 113),Z3849⟩,⟨⟨Z772,(R (R Z5638 u26 26) u90 90),Z772,Z772⟩,⟨(R u43 Z1789 43),(R Z7457 u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2893,Z4276⟩⟩,⟨⟨⟨Z35,(R (R Z4835 u26 26) u90 90),Z35,Z35⟩,⟨Z1098,(R Z6783 u92 92),Z1098,Z1098⟩,Z2177,Z3321⟩,⟨⟨(R Z270 u38 38),(R Z5143 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1385,(R Z6975 u88 88),Z1385,Z1385⟩,(R u45 (R u43 Z2395 43) 45),Z3615⟩,⟨⟨(R u43 Z531 43),(R (R Z5442 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1605,(R (R Z7295 u16 16) u88 88),Z1605,Z1605⟩,(R u120 Z2661 120),(R (R Z3997 u26 26) u90 90)⟩,⟨⟨(R Z825 u78 78),Z5746,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1879,(R Z7567 u88 88),Z1879,Z1879⟩,(R u126 Z2989 126),(R (R Z4426 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4934,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z6823 u88 88),Z1114,Z1114⟩,(R u107 Z2229 107),Z3451⟩,⟨⟨Z348,Z5217,Z348,Z348⟩,⟨(R Z1434 u26 26),(R Z7055 u16 16),(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u49 Z2499 49),Z3710⟩,⟨⟨Z596,Z5496,Z596,Z596⟩,⟨(R u64 Z1629 64),(R (R Z7337 u16 16) u88 88),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u113 Z2725 113),Z4110⟩,⟨⟨(R Z930 u90 90),Z5856,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),Z7625,(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,Z3052,Z4492⟩⟩,⟨⟨⟨Z141,(R (R Z4986 u26 26) u90 90),Z141,Z141⟩,⟨(R u87 Z1191 87),Z6869,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u43 Z2249 43),Z3495⟩,⟨⟨Z386,Z5279,Z386,Z386⟩,⟨Z1513,(R Z7148 u118 118),Z1513,Z1513⟩,(R u49 Z2529 49),Z3794⟩,⟨⟨(R u109 Z663 109),(R (R Z5602 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7423 u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u120 (R u87 Z2817 87) 120),Z4196⟩,⟨⟨Z991,(R (R Z6456 u88 88) u92 92),Z991,Z991⟩,⟨Z2044,(R Z7657 u88 88),Z2044,Z2044⟩,(R u126 (R u109 Z3137 109) 126),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4798,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z6742,Z1042,Z1042⟩,⟨(R u120 (R u102 Z2091 102) 120),Z7773,(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z200 1),(R Z5099 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1278 u26 26),(R Z6947 u88 88),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u109 Z2320 109),Z3582⟩,⟨⟨(R Z483 u26 26),Z5403,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1579,(R Z7230 u88 88),Z1579,Z1579⟩,(R u113 Z2614 113),Z3866⟩,⟨⟨Z776,(R (R Z5646 u26 26) u90 90),Z776,Z776⟩,⟨(R u107 Z1828 107),Z7492,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2934 113),(R (R Z4320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,(R Z6796 u92 92),Z1102,Z1102⟩,(R Z2203 u110 110),Z3359⟩,⟨⟨(R u102 Z289 102),(R Z5152 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1409 u92 92),(R Z6992 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 (R u107 Z2421 107) 109),Z3637⟩,⟨⟨(R u107 Z548 107),Z5449,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1609 87),(R (R Z7308 u16 16) u88 88),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u120 Z2671 120),Z4012⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5771,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1887,(R Z7571 u88 88),Z1887,Z1887⟩,(R u43 Z3009 43),(R (R Z4436 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,Z4954,Z87,Z87⟩,⟨Z1129,Z6833,Z1129,Z1129⟩,(R u107 Z2236 107),Z3456⟩,⟨⟨Z359,(R (R Z5236 u26 26) u90 90),Z359,Z359⟩,⟨Z1471,Z7073,Z1471,Z1471⟩,(R u113 Z2508 113),Z3724⟩,⟨⟨(R Z612 u92 92),Z5507,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1636,(R (R Z7353 u16 16) u92 92),Z1636,Z1636⟩,(R (R Z2756 u56 56) u62 62),(R Z4132 u78 78)⟩,⟨⟨(R Z934 u90 90),(R Z6108 u16 16),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R Z7635 u88 88),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,Z3076,Z4534⟩⟩,⟨⟨⟨Z161,Z5018,Z161,Z161⟩,⟨(R (R u87 Z1195 87) u88 88),Z6892,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u107 Z2269 107),Z3501⟩,⟨⟨Z394,Z5306,Z394,Z394⟩,⟨Z1519,(R (R Z7176 u16 16) u88 88),Z1519,Z1519⟩,(R u113 Z2550 113),Z3810⟩,⟨⟨(R Z692 u16 16),(R (R Z5608 u26 26) u90 90),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1731,(R (R Z7430 u88 88) u118 118),Z1731,Z1731⟩,(R u120 Z2821 120),Z4208⟩,⟨⟨Z997,(R Z6464 u88 88),Z997,Z997⟩,⟨Z2049,(R (R Z7663 u88 88) u118 118),Z2049,Z2049⟩,(R u109 Z3145 109),Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1070 87),(R Z6752 u88 88),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7791 u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5117 u26 26) u78 78) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1305 u90 90),(R Z6961 u92 92),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u109 Z2327 109),Z3589⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5431 u26 26) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1588,(R Z7249 u92 92),Z1588,Z1588⟩,Z2648,Z3881⟩,⟨⟨Z811,Z5695,Z811,Z811⟩,⟨Z1841,(R Z7522 u92 92),Z1841,Z1841⟩,(R (R Z2968 u26 26) u62 62),Z4336⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,(R Z6806 u88 88),Z1106,Z1106⟩,(R u43 Z2212 43),Z3392⟩,⟨⟨Z309,(R Z5186 u78 78),Z309,Z309⟩,⟨Z1419,Z7003,Z1419,Z1419⟩,(R (R Z2484 u110 110) u128 128),Z3654⟩,⟨⟨(R u107 Z558 107),Z5459,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1613 87),(R Z7325 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2678,Z4048⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5780,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1913 u38 38),(R Z7578 u92 92),(R Z1913 u38 38),(R Z1913 u38 38)⟩,(R u107 Z3031 107),(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4963,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1145 u88 88) u118 118),Z6849,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,(R u107 Z2240 107),Z3463⟩,⟨⟨Z372,(R (R Z5241 u26 26) u90 90),Z372,Z372⟩,⟨Z1491,Z7098,Z1491,Z1491⟩,(R u113 Z2515 113),Z3741⟩,⟨⟨(R Z617 u92 92),(R (R Z5591 u26 26) u90 90),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1646 u16 16),Z7402,(R Z1646 u16 16),(R Z1646 u16 16)⟩,Z2787,(R Z4144 u78 78)⟩,⟨⟨(R Z958 u23 23),(R (R Z6248 u16 16) u88 88),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2008,(R (R Z7644 u88 88) u92 92),Z2008,Z2008⟩,(R (R Z3100 u92 92) u128 128),Z4556⟩⟩,⟨⟨⟨Z172,Z5055,Z172,Z172⟩,⟨(R (R u87 Z1199 87) u88 88),Z6909,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u107 Z2273 107),Z3519⟩,⟨⟨(R Z404 u88 88),(R (R Z5341 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1533,(R Z7180 u16 16),Z1533,Z1533⟩,(R u113 Z2557 113),Z3820⟩,⟨⟨(R Z697 u16 16),(R (R Z5614 u26 26) u90 90),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u102 Z1768 102),Z7436,(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u87 Z2833 87),Z4241⟩,⟨⟨Z1001,(R Z6537 u92 92),Z1001,Z1001⟩,⟨Z2067,(R (R Z7682 u88 88) u118 118),Z2067,Z2067⟩,(R u126 Z3191 126),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4828 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R Z6766 u16 16),Z1093,Z1093⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7844 u118 118),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5122 u26 26) u78 78) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1362,(R Z6971 u88 88),Z1362,Z1362⟩,(R u45 Z2336 45),Z3601⟩,⟨⟨(R u43 Z516 43),(R (R Z5436 u26 26) u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1599,Z7265,Z1599,Z1599⟩,(R Z2653 u56 56),Z3888⟩,⟨⟨Z821,Z5710,Z821,Z821⟩,⟨Z1853,Z7534,Z1853,Z1853⟩,(R u126 Z2978 126),Z4352⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4918 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R (R Z6819 u88 88) u92 92),Z1110,Z1110⟩,(R u43 Z2223 43),Z3432⟩,⟨⟨(R u87 Z334 87),(R (R Z5209 u26 26) u90 90),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1430,(R Z7012 u118 118),Z1430,Z1430⟩,(R u49 Z2491 49),Z3684⟩,⟨⟨(R Z587 u16 16),Z5478,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1617,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1617,Z1617⟩,(R u49 Z2694 49),Z4076⟩,⟨⟨Z895,Z5806,Z895,Z895⟩,⟨(R u109 Z1930 109),Z7600,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u107 Z3041 107),(R (R Z4466 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4981 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1187 87),Z6857,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2244 43),Z3488⟩,⟨⟨(R Z379 u16 16),Z5255,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1498,Z7138,Z1498,Z1498⟩,(R u49 Z2523 49),Z3760⟩,⟨⟨(R u45 Z634 45),(R (R Z5597 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z7413 u92 92),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,(R (R Z2811 u23 23) u56 56),(R Z4168 u78 78)⟩,⟨⟨(R u87 Z979 87),Z6320,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2021,(R Z7653 u88 88),Z2021,Z2021⟩,(R (R Z3104 u92 92) u128 128),Z4588⟩⟩,⟨⟨⟨Z187,(R Z5078 u78 78),Z187,Z187⟩,⟨Z1218,(R (R Z6920 u16 16) u88 88),Z1218,Z1218⟩,(R u107 Z2277 107),Z3546⟩,⟨⟨(R u65 Z434 65),(R (R Z5346 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u126 Z1554 126),(R Z7192 u92 92),(R u126 Z1554 126),(R u126 Z1554 126)⟩,(R u49 Z2579 49),Z3830⟩,⟨⟨(R Z748 u16 16),(R (R Z5622 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,(R (R Z7449 u92 92) u118 118),Z1772,Z1772⟩,(R u120 (R (R Z2889 u88 88) u118 118) 120),Z4252⟩,⟨⟨Z1009,(R Z6616 u118 118),Z1009,Z1009⟩,⟨(R u102 Z2079 102),(R Z7708 u118 118),(R u102 Z2079 102),(R u102 Z2079 102)⟩,(R u126 (R (R Z3209 u110 110) u118 118) 126),(R Z4758 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4789,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z6725,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u102 Z2088 102),(R (R Z7744 u92 92) u118 118),(R u102 Z2088 102),(R u102 Z2088 102)⟩,(R u64 Z3220 64)⟩,⟨⟨Z192,(R Z5091 u78 78),Z192,Z192⟩,⟨(R Z1227 u56 56),Z6937,(R Z1227 u56 56),(R Z1227 u56 56)⟩,(R u45 Z2306 45),Z3555⟩,⟨⟨Z455,Z5377,Z455,Z455⟩,⟨Z1575,(R Z7217 u92 92),Z1575,Z1575⟩,(R u113 Z2604 113),Z3854⟩,⟨⟨Z773,(R (R Z5640 u26 26) u90 90),Z773,Z773⟩,⟨(R u107 Z1815 107),Z7458,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2902 49),Z4280⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4837 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1099,Z6784,Z1099,Z1099⟩,Z2178,Z3322⟩,⟨⟨(R u102 Z277 102),(R Z5147 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1386,(R (R Z6978 u88 88) u118 118),Z1386,Z1386⟩,(R u109 (R u107 Z2409 107) 109),Z3620⟩,⟨⟨(R u107 Z542 107),Z5443,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1606 87),(R (R Z7297 u16 16) u92 92),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u120 Z2665 120),(R (R Z3998 u26 26) u90 90)⟩,⟨⟨(R Z826 u78 78),Z5751,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1882,(R (R Z7568 u88 88) u92 92),Z1882,Z1882⟩,(R Z2996 u90 90),(R (R Z4428 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4936,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R (R Z6825 u88 88) u118 118),Z1115,Z1115⟩,(R u107 Z2230 107),Z3452⟩,⟨⟨Z353,Z5219,Z353,Z353⟩,⟨(R Z1435 u26 26),(R (R Z7056 u16 16) u88 88),(R Z1435 u26 26),(R Z1435 u26 26)⟩,(R u49 Z2505 49),Z3715⟩,⟨⟨Z602,Z5498,Z602,Z602⟩,⟨Z1630,(R (R Z7338 u16 16) u88 88),Z1630,Z1630⟩,(R u113 Z2726 113),Z4120⟩,⟨⟨(R Z931 u90 90),Z5861,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z7628 u118 118),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,(R u64 Z3065 64),Z4496⟩⟩,⟨⟨⟨Z158,(R (R Z4988 u26 26) u90 90),Z158,Z158⟩,⟨(R u87 Z1192 87),(R Z6870 u118 118),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u43 Z2250 43),Z3496⟩,⟨⟨Z388,Z5298,Z388,Z388⟩,⟨Z1514,(R Z7173 u16 16),Z1514,Z1514⟩,(R u49 Z2530 49),Z3795⟩,⟨⟨(R u109 Z664 109),(R (R Z5603 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7424 u88 88) u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 Z2818 120),(R (R Z4202 u26 26) u90 90)⟩,⟨⟨Z994,(R Z6458 u88 88),Z994,Z994⟩,⟨Z2046,(R Z7658 u88 88),Z2046,Z2046⟩,(R u126 (R u109 Z3139 109) 126),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4800 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1062,(R Z6748 u16 16),Z1062,Z1062⟩,⟨(R u120 Z2092 120),(R Z7778 u118 118),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z206 1),(R Z5101 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1292,Z6950,Z1292,Z1292⟩,(R u109 Z2323 109),Z3583⟩,⟨⟨Z489,Z5409,Z489,Z489⟩,⟨Z1582,(R (R Z7234 u88 88) u118 118),Z1582,Z1582⟩,(R u113 Z2616 113),Z3868⟩,⟨⟨Z808,(R (R Z5651 u26 26) u90 90),Z808,Z808⟩,⟨Z1833,(R Z7503 u88 88),Z1833,Z1833⟩,(R u113 Z2937 113),Z4322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,Z6797,Z1103,Z1103⟩,(R Z2204 u110 110),Z3372⟩,⟨⟨(R u102 Z292 102),(R Z5154 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1410 u92 92),(R Z6993 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2435,Z3639⟩,⟨⟨(R u107 Z551 107),Z5451,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1610,(R Z7311 u16 16),Z1610,Z1610⟩,(R u120 Z2672 120),Z4016⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5774,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1888,(R (R Z7574 u88 88) u118 118),Z1888,Z1888⟩,(R u43 Z3016 43),(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4957,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,(R Z6839 u92 92),Z1138,Z1138⟩,(R u107 Z2237 107),Z3458⟩,⟨⟨Z365,(R (R Z5237 u26 26) u90 90),Z365,Z365⟩,⟨Z1477,Z7074,Z1477,Z1477⟩,(R u113 Z2511 113),Z3733⟩,⟨⟨(R Z614 u92 92),(R (R Z5587 u26 26) u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u64 Z1638 64),(R (R (R Z7358 u16 16) u92 92) u118 118),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R (R Z2757 u38 38) u56 56),(R (R (R Z4138 u26 26) u78 78) u90 90)⟩,⟨⟨Z936,(R Z6169 u16 16),Z936,Z936⟩,⟨Z1997,(R (R Z7639 u88 88) u118 118),Z1997,Z1997⟩,Z3080,Z4542⟩⟩,⟨⟨⟨Z165,Z5042,Z165,Z165⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6901 u16 16),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u107 Z2270 107),Z3503⟩,⟨⟨Z397,Z5311,Z397,Z397⟩,⟨Z1521,(R Z7177 u16 16),Z1521,Z1521⟩,(R u113 Z2551 113),Z3811⟩,⟨⟨(R Z693 u16 16),(R (R Z5610 u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1754 u38 38),(R Z7431 u88 88),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u120 (R u87 Z2822 87) 120),Z4216⟩,⟨⟨Z998,(R Z6484 u88 88),Z998,Z998⟩,⟨Z2054,(R Z7665 u88 88),Z2054,Z2054⟩,(R u109 Z3147 109),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4812,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1072 87),Z6753,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7792 u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5118 u26 26) u78 78) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1306,Z6962,Z1306,Z1306⟩,(R (R u109 Z2328 109) u110 110),Z3591⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5432 u26 26) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1591,(R (R Z7253 u92 92) u118 118),Z1591,Z1591⟩,(R Z2650 u56 56),Z3882⟩,⟨⟨Z812,Z5697,Z812,Z812⟩,⟨Z1849,Z7531,Z1849,Z1849⟩,(R (R Z2971 u26 26) u62 62),Z4346⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4902,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,Z6809,Z1107,Z1107⟩,(R u43 Z2214 43),Z3393⟩,⟨⟨(R Z323 u23 23),(R Z5191 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1420,Z7004,Z1420,Z1420⟩,(R (R Z2485 u110 110) u128 128),Z3665⟩,⟨⟨Z565,Z5461,Z565,Z565⟩,⟨Z1614,(R Z7327 u16 16),Z1614,Z1614⟩,Z2681,Z4056⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5796,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7584 u118 118),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u107 Z3033 107),(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4965,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1147 u88 88) u118 118),Z6850,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,(R u107 Z2241 107),Z3464⟩,⟨⟨(R Z375 u16 16),(R (R Z5242 u26 26) u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1493,(R Z7109 u88 88),Z1493,Z1493⟩,(R u113 Z2516 113),Z3756⟩,⟨⟨Z618,(R (R Z5592 u26 26) u90 90),Z618,Z618⟩,⟨Z1654,Z7403,Z1654,Z1654⟩,Z2801,(R Z4152 u78 78)⟩,⟨⟨(R Z959 u23 23),(R Z6261 u16 16),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2012,(R (R (R Z7648 u88 88) u92 92) u118 118),Z2012,Z2012⟩,(R (R Z3101 u92 92) u128 128),Z4568⟩⟩,⟨⟨⟨Z178,(R (R (R Z5060 u26 26) u78 78) u90 90),Z178,Z178⟩,⟨Z1212,(R Z6913 u118 118),Z1212,Z1212⟩,(R u107 Z2274 107),Z3521⟩,⟨⟨(R Z405 u88 88),(R (R Z5342 u26 26) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1545 u26 26) u62 62),(R (R Z7184 u16 16) u118 118),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,(R u113 Z2558 113),Z3821⟩,⟨⟨Z724,(R (R Z5616 u26 26) u90 90),Z724,Z724⟩,⟨(R u102 Z1769 102),(R Z7440 u118 118),(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u120 Z2872 120),Z4243⟩,⟨⟨Z1003,(R Z6585 u118 118),Z1003,Z1003⟩,⟨(R u102 Z2076 102),(R (R Z7683 u88 88) u118 118),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4831 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z6767 u16 16) u88 88),Z1095,Z1095⟩,Z2155,(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩,⟨⟨Z244,(R (R (R Z5124 u26 26) u78 78) u90 90),Z244,Z244⟩,⟨Z1365,(R (R Z6972 u88 88) u92 92),Z1365,Z1365⟩,(R u45 (R u43 Z2383 43) 45),Z3610⟩,⟨⟨(R u43 Z519 43),(R (R Z5437 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1600 87),Z7267,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R Z2654 u56 56),Z3890⟩,⟨⟨Z822,Z5724,Z822,Z822⟩,⟨Z1859,(R Z7535 u118 118),Z1859,Z1859⟩,(R u126 Z2983 126),Z4366⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4920 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,(R Z6820 u88 88),Z1111,Z1111⟩,(R u43 Z2224 43),Z3433⟩,⟨⟨Z335,Z5210,Z335,Z335⟩,⟨Z1431,Z7017,Z1431,Z1431⟩,(R u49 Z2495 49),Z3688⟩,⟨⟨(R Z588 u16 16),Z5480,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1618 87),(R (R Z7334 u16 16) u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2700 49),Z4084⟩,⟨⟨Z906,Z5815,Z906,Z906⟩,⟨(R u109 Z1936 109),(R Z7601 u118 118),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u107 Z3042 107),(R (R Z4468 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4982 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1188 87),(R Z6859 u118 118),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u43 Z2246 43),Z3489⟩,⟨⟨Z380,Z5257,Z380,Z380⟩,⟨Z1499,Z7140,Z1499,Z1499⟩,(R u49 Z2525 49),Z3763⟩,⟨⟨(R u109 Z657 109),(R (R Z5598 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z7414,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(R (R Z2812 u23 23) u56 56),(R Z4172 u78 78)⟩,⟨⟨Z986,(R Z6450 u88 88),Z986,Z986⟩,⟨Z2032,(R Z7654 u88 88),Z2032,Z2032⟩,Z3105,Z4600⟩⟩,⟨⟨⟨Z188,(R Z5083 u78 78),Z188,Z188⟩,⟨(R Z1222 u23 23),(R (R Z6928 u16 16) u118 118),(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u107 Z2278 107),Z3547⟩,⟨⟨(R u65 Z437 65),(R (R Z5347 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u126 Z1560 126),Z7193,(R u126 Z1560 126),(R u126 Z1560 126)⟩,(R u49 Z2587 49),Z3842⟩,⟨⟨(R Z749 u16 16),(R (R Z5624 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u102 Z1774 102),(R Z7450 u92 92),(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128),(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z1018,Z6716,Z1018,Z1018⟩,⟨(R u120 Z2081 120),Z7710,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z6727 u118 118),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u120 (R u102 Z2089 102) 120),(R (R Z7763 u92 92) u118 118),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,Z3237⟩,⟨⟨Z193,(R Z5096 u78 78),Z193,Z193⟩,⟨Z1254,Z6938,Z1254,Z1254⟩,(R u45 Z2310 45),Z3575⟩,⟨⟨Z459,Z5379,Z459,Z459⟩,⟨Z1576,(R (R Z7228 u88 88) u92 92),Z1576,Z1576⟩,(R u113 Z2605 113),Z3861⟩,⟨⟨Z774,(R (R Z5642 u26 26) u90 90),Z774,Z774⟩,⟨(R u107 Z1819 107),Z7463,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2928 113),Z4296⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,Z6785,Z1100,Z1100⟩,Z2195,Z3328⟩,⟨⟨(R u102 Z283 102),(R Z5148 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1407 u92 92),(R Z6979 u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3633⟩,⟨⟨(R u107 Z545 107),Z5445,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1607 87),(R (R Z7303 u16 16) u118 118),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u120 Z2666 120),(R (R Z4000 u26 26) u90 90)⟩,⟨⟨(R Z827 u78 78),Z5755,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1884,(R Z7569 u88 88),Z1884,Z1884⟩,Z2999,(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4939 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,(R Z6826 u88 88),Z1126,Z1126⟩,(R u107 Z2233 107),Z3454⟩,⟨⟨Z354,Z5221,Z354,Z354⟩,⟨(R Z1437 u26 26),(R Z7059 u16 16),(R Z1437 u26 26),(R Z1437 u26 26)⟩,(R u113 Z2506 113),Z3716⟩,⟨⟨Z606,Z5500,Z606,Z606⟩,⟨(R u64 Z1632 64),(R (R (R Z7339 u16 16) u88 88) u118 118),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R Z2731 u118 118),(R Z4124 u78 78)⟩,⟨⟨Z932,Z5994,Z932,Z932⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R Z7633 u88 88) u92 92),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,Z3067,Z4512⟩⟩,⟨⟨⟨Z159,(R (R Z4990 u26 26) u90 90),Z159,Z159⟩,⟨(R u87 Z1193 87),Z6871,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u43 Z2251 43),Z3498⟩,⟨⟨Z390,Z5300,Z390,Z390⟩,⟨Z1516,(R Z7174 u16 16),Z1516,Z1516⟩,(R u49 Z2531 49),Z3799⟩,⟨⟨(R Z665 u78 78),(R (R Z5605 u26 26) u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7425 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u120 Z2819 120),(R (R Z4204 u26 26) u90 90)⟩,⟨⟨Z995,(R Z6460 u88 88),Z995,Z995⟩,⟨Z2047,(R Z7660 u88 88),Z2047,Z2047⟩,(R u126 (R u109 Z3141 109) 126),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1064 u23 23),Z6749,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u120 Z2094 120),Z7779,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5115 u26 26) u78 78) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1301 u90 90),(R Z6955 u118 118),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u109 Z2325 109),Z3585⟩,⟨⟨Z500,Z5411,Z500,Z500⟩,⟨Z1584,(R Z7235 u88 88),Z1584,Z1584⟩,(R u113 Z2617 113),Z3875⟩,⟨⟨Z809,Z5658,Z809,Z809⟩,⟨Z1837,(R Z7504 u88 88),Z1837,Z1837⟩,Z2942,Z4324⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4865,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,Z6798,Z1104,Z1104⟩,Z2205,Z3373⟩,⟨⟨(R Z294 u78 78),(R Z5156 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1411 u92 92),(R (R Z6997 u92 92) u118 118),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R Z2457 u16 16),Z3641⟩,⟨⟨(R u107 Z554 107),Z5453,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1611,(R (R Z7320 u16 16) u88 88),Z1611,Z1611⟩,(R u120 Z2673 120),Z4032⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5776,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,(R Z7575 u88 88),Z1890,Z1890⟩,(R u43 Z3018 43),(R (R Z4446 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4960,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1143 u88 88) u118 118),(R Z6842 u92 92),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,(R u107 Z2238 107),Z3460⟩,⟨⟨Z366,(R (R Z5238 u26 26) u90 90),Z366,Z366⟩,⟨Z1489,Z7086,Z1489,Z1489⟩,(R u113 Z2512 113),Z3735⟩,⟨⟨(R Z615 u92 92),(R (R Z5588 u26 26) u90 90),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u64 Z1640 64),(R (R Z7366 u16 16) u118 118),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z4140 u26 26) u78 78) u90 90)⟩,⟨⟨Z956,(R Z6170 u16 16),Z956,Z956⟩,⟨Z2000,(R Z7640 u88 88),Z2000,Z2000⟩,Z3092,Z4544⟩⟩,⟨⟨⟨Z166,Z5044,Z166,Z166⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z6905 u88 88),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u107 Z2271 107),Z3506⟩,⟨⟨(R Z402 u88 88),(R (R Z5314 u26 26) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1522,(R (R Z7178 u16 16) u92 92),Z1522,Z1522⟩,(R u113 Z2552 113),Z3813⟩,⟨⟨(R Z694 u16 16),(R (R Z5611 u26 26) u90 90),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1755,(R Z7432 u88 88),Z1755,Z1755⟩,(R u120 (R u87 Z2823 87) 120),Z4232⟩,⟨⟨Z999,(R Z6518 u118 118),Z999,Z999⟩,⟨Z2056,(R (R Z7669 u88 88) u118 118),Z2056,Z2056⟩,(R u109 Z3150 109),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4826 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1083 87),Z6756,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7810,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5120 u26 26) u78 78) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z6963,Z1360,Z1360⟩,(R u45 Z2330 45),Z3593⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5433 u26 26) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1594 u23 23),Z7258,(R Z1594 u23 23),(R Z1594 u23 23)⟩,(R Z2651 u56 56),Z3885⟩,⟨⟨Z813,Z5706,Z813,Z813⟩,⟨Z1850,Z7532,Z1850,Z1850⟩,(R (R Z2972 u26 26) u62 62),Z4348⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4908 u26 26) u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z6812,Z1108,Z1108⟩,(R u43 Z2216 43),Z3395⟩,⟨⟨Z328,(R (R Z5195 u26 26) u90 90),Z328,Z328⟩,⟨Z1421,(R Z7005 u118 118),Z1421,Z1421⟩,(R Z2486 u128 128),Z3680⟩,⟨⟨Z579,Z5463,Z579,Z579⟩,⟨(R u87 Z1615 87),(R (R Z7328 u16 16) u118 118),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2682 49),(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5802,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7589 u92 92),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u107 Z3035 107),(R (R Z4458 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4979 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1185 87),(R Z6852 u118 118),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2242,Z3465⟩,⟨⟨(R Z377 u16 16),(R (R Z5244 u26 26) u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1494,(R Z7128 u92 92),Z1494,Z1494⟩,(R u113 Z2518 113),Z3758⟩,⟨⟨(R u45 Z622 45),(R (R Z5593 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z7411 u88 88),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,(R (R Z2809 u23 23) u56 56),(R Z4156 u78 78)⟩,⟨⟨Z960,(R (R Z6280 u16 16) u118 118),Z960,Z960⟩,⟨Z2018,(R (R Z7649 u88 88) u92 92),Z2018,Z2018⟩,(R Z3102 u92 92),Z4572⟩⟩,⟨⟨⟨Z184,(R Z5063 u78 78),Z184,Z184⟩,⟨Z1213,(R Z6917 u16 16),Z1213,Z1213⟩,(R u107 Z2275 107),Z3525⟩,⟨⟨Z406,(R (R Z5343 u26 26) u90 90),Z406,Z406⟩,⟨Z1547,(R Z7185 u16 16),Z1547,Z1547⟩,Z2575,Z3823⟩,⟨⟨(R Z746 u16 16),(R (R Z5619 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1770 102),(R Z7444 u92 92),(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R (R u120 (R Z2887 u118 118) 120) u128 128),Z4244⟩,⟨⟨Z1006,(R Z6587 u118 118),Z1006,Z1006⟩,⟨(R u102 Z2077 102),(R (R Z7693 u92 92) u118 118),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R (R u126 (R Z3207 u110 110) 126) u128 128),Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4832 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,(R Z6773 u16 16),Z1096,Z1096⟩,Z2175,Z3318⟩,⟨⟨Z247,(R (R (R Z5126 u26 26) u78 78) u90 90),Z247,Z247⟩,⟨Z1378,(R Z6973 u88 88),Z1378,Z1378⟩,(R u45 (R u43 Z2393 43) 45),Z3613⟩,⟨⟨(R u43 Z522 43),(R (R Z5438 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u87 Z1603 87),(R Z7268 u118 118),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u120 Z2659 120),(R Z3980 u78 78)⟩,⟨⟨Z823,Z5738,Z823,Z823⟩,⟨Z1862,Z7536,Z1862,Z1862⟩,(R u126 Z2984 126),Z4368⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4924 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R Z6821 u88 88),Z1112,Z1112⟩,(R u43 Z2225 43),Z3434⟩,⟨⟨(R u87 Z336 87),Z5212,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1432,(R Z7018 u118 118),Z1432,Z1432⟩,(R u49 Z2496 49),Z3707⟩,⟨⟨(R Z590 u16 16),Z5491,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1621,(R (R Z7335 u16 16) u88 88),Z1621,Z1621⟩,(R u113 Z2718 113),Z4100⟩,⟨⟨(R Z907 u26 26),Z5851,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u102 Z1973 102),(R Z7608 u118 118),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u107 Z3044 107),Z4476⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4984 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1189 87),Z6861,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u43 Z2247 43),Z3491⟩,⟨⟨Z381,Z5263,Z381,Z381⟩,⟨Z1500,(R Z7141 u118 118),Z1500,Z1500⟩,(R u49 Z2527 49),Z3765⟩,⟨⟨(R u109 Z659 109),(R (R Z5599 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z7415,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,(R u120 Z2815 120),(R Z4188 u78 78)⟩,⟨⟨Z989,(R Z6452 u88 88),Z989,Z989⟩,⟨Z2041,(R Z7655 u88 88),Z2041,Z2041⟩,(R u45 Z3121 45),Z4604⟩⟩,⟨⟨⟨Z189,(R Z5087 u78 78),Z189,Z189⟩,⟨(R (R Z1223 u23 23) u56 56),Z6933,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,(R u45 Z2299 45),Z3548⟩,⟨⟨(R u65 Z440 65),(R (R Z5349 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1566 u78 78) u90 90),(R Z7203 u88 88),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,(R u49 Z2588 49),Z3843⟩,⟨⟨Z750,(R (R Z5635 u26 26) u90 90),Z750,Z750⟩,⟨Z1781,Z7453,Z1781,Z1781⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z4264 u26 26) u90 90)⟩,⟨⟨Z1019,(R Z6719 u88 88),Z1019,Z1019⟩,⟨(R u120 Z2083 120),(R Z7727 u118 118),(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z3211,(R (R Z4771 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4796,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z6739,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u102 Z2090 102),(R Z7772 u118 118),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z3255⟩,⟨⟨(R u1 Z195 1),(R Z5097 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1276 u26 26),(R Z6942 u118 118),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u45 Z2312 45),Z3581⟩,⟨⟨Z472,Z5381,Z472,Z472⟩,⟨Z1578,(R Z7229 u88 88),Z1578,Z1578⟩,(R u113 Z2613 113),Z3864⟩,⟨⟨Z775,(R (R Z5644 u26 26) u90 90),Z775,Z775⟩,⟨(R u107 Z1827 107),(R Z7464 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2930 113),(R (R Z4318 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4849,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,(R Z6789 u118 118),Z1101,Z1101⟩,(R Z2202 u110 110),Z3339⟩,⟨⟨(R u102 Z286 102),(R Z5150 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1408 u92 92),(R Z6980 u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 (R u107 Z2420 107) 109),Z3635⟩,⟨⟨(R u107 Z547 107),Z5448,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1608,(R Z7307 u16 16),Z1608,Z1608⟩,(R u120 Z2667 120),Z4004⟩,⟨⟨(R Z829 u78 78),Z5758,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1885,(R Z7570 u88 88),Z1885,Z1885⟩,(R u43 Z3005 43),(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4953 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z6831,Z1127,Z1127⟩,(R u107 Z2234 107),Z3455⟩,⟨⟨Z356,(R (R Z5235 u26 26) u90 90),Z356,Z356⟩,⟨Z1466,(R Z7060 u16 16),Z1466,Z1466⟩,(R u113 Z2507 113),Z3719⟩,⟨⟨Z609,Z5502,Z609,Z609⟩,⟨(R u64 Z1634 64),(R (R Z7341 u16 16) u88 88),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z4128 u78 78)⟩,⟨⟨(R Z933 u90 90),(R Z6056 u88 88),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R Z7634 u88 88),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,(R u64 Z3070 64),Z4530⟩⟩,⟨⟨⟨Z160,Z5015,Z160,Z160⟩,⟨(R u87 Z1194 87),Z6872,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u43 Z2252 43),Z3500⟩,⟨⟨Z392,Z5302,Z392,Z392⟩,⟨Z1518,(R Z7175 u16 16),Z1518,Z1518⟩,(R u49 Z2532 49),Z3800⟩,⟨⟨Z688,(R (R Z5607 u26 26) u90 90),Z688,Z688⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7426 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 (R u87 Z2820 87) 120),Z4206⟩,⟨⟨Z996,(R Z6462 u88 88),Z996,Z996⟩,⟨Z2048,(R Z7662 u88 88),Z2048,Z2048⟩,(R u109 Z3143 109),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1065 u23 23),Z6751,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u120 Z2095 120),(R Z7787 u118 118),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5116 u26 26) u78 78) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1302 u90 90),(R Z6959 u88 88),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u109 Z2326 109),Z3587⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5416,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1585,Z7240,Z1585,Z1585⟩,Z2628,Z3880⟩,⟨⟨Z810,Z5660,Z810,Z810⟩,⟨Z1838,(R (R Z7508 u88 88) u118 118),Z1838,Z1838⟩,Z2946,Z4334⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4867,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z6800,Z1105,Z1105⟩,(R Z2206 u110 110),Z3382⟩,⟨⟨Z300,(R Z5184 u78 78),Z300,Z300⟩,⟨Z1418,Z7002,Z1418,Z1418⟩,(R (R Z2482 u110 110) u128 128),Z3653⟩,⟨⟨(R u107 Z557 107),Z5458,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1612 87),(R (R Z7322 u16 16) u92 92),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2674,Z4040⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5778,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1904 45),(R Z7576 u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u107 Z3028 107),(R (R Z4448 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4961,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1144 u88 88) u118 118),Z6848,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,(R u107 Z2239 107),Z3462⟩,⟨⟨Z369,(R (R Z5240 u26 26) u90 90),Z369,Z369⟩,⟨Z1490,Z7087,Z1490,Z1490⟩,(R u113 Z2513 113),Z3739⟩,⟨⟨(R Z616 u92 92),(R (R Z5589 u26 26) u90 90),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u64 Z1643 64),(R (R Z7373 u16 16) u118 118),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R (R (R Z2760 u38 38) u56 56) u62 62),(R Z4142 u78 78)⟩,⟨⟨(R Z957 u23 23),(R Z6236 u16 16),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2003,(R (R Z7643 u88 88) u92 92),Z2003,Z2003⟩,(R Z3099 u128 128),Z4550⟩⟩,⟨⟨⟨Z167,Z5050,Z167,Z167⟩,⟨(R (R u87 Z1198 87) u88 88),Z6908,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u107 Z2272 107),Z3517⟩,⟨⟨(R Z403 u88 88),(R (R Z5340 u26 26) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1527,(R Z7179 u16 16),Z1527,Z1527⟩,(R u113 Z2556 113),Z3817⟩,⟨⟨(R Z695 u16 16),(R (R Z5612 u26 26) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1756 u38 38),(R Z7434 u92 92),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u87 Z2828 87),Z4236⟩,⟨⟨Z1000,(R Z6520 u118 118),Z1000,Z1000⟩,⟨Z2058,(R Z7680 u88 88),Z2058,Z2058⟩,(R u109 Z3151 109),(R (R Z4738 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4827 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z6758,Z1088,Z1088⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7813 u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5121 u26 26) u78 78) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1361,(R Z6967 u118 118),Z1361,Z1361⟩,(R u45 Z2333 45),Z3595⟩,⟨⟨Z512,(R (R Z5434 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1596 u23 23),(R Z7261 u118 118),(R Z1596 u23 23),(R Z1596 u23 23)⟩,Z2652,Z3886⟩,⟨⟨Z820,Z5708,Z820,Z820⟩,⟨Z1852,Z7533,Z1852,Z1852⟩,(R u126 Z2973 126),Z4350⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4911 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,(R Z6818 u88 88),Z1109,Z1109⟩,(R u43 Z2218 43),Z3415⟩,⟨⟨Z333,Z5207,Z333,Z333⟩,⟨Z1423,Z7007,Z1423,Z1423⟩,(R u49 Z2490 49),Z3683⟩,⟨⟨(R Z586 u16 16),Z5476,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1616 87),(R Z7330 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2688 49),(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5804,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z7593 u92 92) u118 118),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u107 Z3037 107),(R (R Z4460 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4980 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1186 87),Z6853,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2243 43),Z3467⟩,⟨⟨(R Z378 u16 16),(R (R Z5246 u26 26) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1497,(R Z7129 u92 92),Z1497,Z1497⟩,(R u113 Z2521 113),Z3759⟩,⟨⟨(R u45 Z628 45),(R (R Z5595 u26 26) u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1674 u92 92) u128 128),Z7412,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R (R Z2810 u23 23) u56 56),(R Z4166 u78 78)⟩,⟨⟨(R u87 Z967 87),Z6318,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2020,(R Z7652 u88 88),Z2020,Z2020⟩,(R (R Z3103 u92 92) u128 128),Z4580⟩⟩,⟨⟨⟨Z185,(R (R (R Z5075 u26 26) u78 78) u90 90),Z185,Z185⟩,⟨Z1215,(R Z6919 u16 16),Z1215,Z1215⟩,(R u107 Z2276 107),Z3545⟩,⟨⟨(R u1 Z414 1),(R (R Z5345 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u126 Z1549 126),(R Z7190 u88 88),(R u126 Z1549 126),(R u126 Z1549 126)⟩,(R u49 Z2576 49),Z3825⟩,⟨⟨(R Z747 u16 16),(R (R Z5620 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1771,(R Z7445 u92 92),Z1771,Z1771⟩,(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128),Z4250⟩,⟨⟨Z1007,(R Z6614 u118 118),Z1007,Z1007⟩,⟨(R u120 (R u102 Z2078 102) 120),Z7705,(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R (R Z4755 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4833 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1097,(R Z6781 u88 88),Z1097,Z1097⟩,Z2176,Z3320⟩,⟨⟨Z261,(R Z5138 u78 78),Z261,Z261⟩,⟨Z1383,(R Z6974 u88 88),Z1383,Z1383⟩,(R u45 (R u43 Z2394 43) 45),Z3614⟩,⟨⟨(R u43 Z528 43),(R (R Z5440 u26 26) u90 90),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1604,(R Z7294 u16 16),Z1604,Z1604⟩,(R u120 Z2660 120),Z3984⟩,⟨⟨(R Z824 u78 78),Z5742,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1863,Z7539,Z1863,Z1863⟩,Z2986,(R (R Z4424 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4932,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R Z6822 u88 88),Z1113,Z1113⟩,(R u107 Z2227 107),Z3439⟩,⟨⟨(R u87 Z346 87),Z5213,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1433,(R Z7032 u118 118),Z1433,Z1433⟩,(R u49 Z2497 49),Z3708⟩,⟨⟨(R Z591 u16 16),Z5494,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1625,(R (R Z7336 u16 16) u88 88),Z1625,Z1625⟩,(R u113 Z2720 113),Z4104⟩,⟨⟨Z922,Z5854,Z922,Z922⟩,⟨(R u102 Z1982 102),(R Z7614 u118 118),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z3047,Z4480⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4985 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1190 87),Z6863,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2248 43),Z3493⟩,⟨⟨Z384,Z5265,Z384,Z384⟩,⟨Z1503,Z7142,Z1503,Z1503⟩,(R u49 Z2528 49),Z3793⟩,⟨⟨(R u109 Z660 109),(R (R Z5601 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7419 u118 118),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 Z2816 120),Z4194⟩,⟨⟨Z990,(R (R Z6454 u88 88) u92 92),Z990,Z990⟩,⟨Z2043,(R (R Z7656 u88 88) u118 118),Z2043,Z2043⟩,(R u126 (R u109 Z3134 109) 126),Z4612⟩⟩,⟨⟨⟨Z190,(R (R (R Z5089 u26 26) u78 78) u90 90),Z190,Z190⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z6934 u88 88),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,(R u45 Z2300 45),Z3551⟩,⟨⟨(R u65 Z443 65),(R (R Z5351 u26 26) u90 90),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1572,Z7207,Z1572,Z1572⟩,(R u113 Z2602 113),Z3847⟩,⟨⟨Z758,(R (R Z5637 u26 26) u90 90),Z758,Z758⟩,⟨Z1784,Z7454,Z1784,Z1784⟩,(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128),Z4268⟩,⟨⟨Z1025,Z6722,Z1025,Z1025⟩,⟨(R u120 Z2085 120),(R Z7738 u92 92),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u64 Z3215 64),Z4783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20577 ok20577)
