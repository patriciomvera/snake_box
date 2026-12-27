import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30536 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490073) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 7084333429808762830864) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 100067638165556) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 8560036937906308562980) (lf 778319) (lf 778319))) (node (node (lf 7379382255801213173892) (lf 3359063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906349221) (lf 7822176175558769311768) (lf 15906349221) (lf 15906349221)) (node (lf 1153027620231151792) (lf 9150485882748046737466) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1117020815994978472) (lf 9002866888664269963312) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1140957193) (lf 918841536568459288) (lf 1140957193) (lf 1140957193)) (node (lf 30240126951443) (lf 6715398556030482104350) (lf 30240126951443) (lf 30240126951443)) (node (lf 42336231399437) (lf 139654620758136) (lf 42336231399437) (lf 42336231399437)) (lf 139104933028021)) (node (node (lf 84122774184073) (lf 12885450816) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 9150404808059149271080) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974708232082422267924) (lf 801717703244398604) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 114852675792889672658419804))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 9150404794865009737744) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705567) (lf 9371810779537410097204) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 9002857874867945439268) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3342691) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743823) (lf 9371756720948718764056) (lf 34637770743823) (lf 34637770743823)) (node (lf 8412670172896167502018) (lf 9150485886046581620800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792478797) (lf 1071960072789655608) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 936845489248256136) (lf 1144001175226703902) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1482805) (lf 6863008537417445982238) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 116011093688376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16712130803)) (node (node (lf 499739) (lf 14228414548) (lf 499739) (lf 499739)) (node (lf 66524279136281) (lf 116559507521576) (lf 66524279136281) (lf 66524279136281)) (node (lf 974871) (lf 7231871352502177021966) (lf 974871) (lf 974871)) (lf 9335178535360133824700))) (node (node (node (lf 2617368583) (lf 3506487) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 112159850332176) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015911309471) (lf 9372062981116543303732) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241445) (lf 1153012772662345766) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863553039) (lf 3375485) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458746027) (lf 7822284261949826400280) (lf 131404458746027) (lf 131404458746027)) (node (lf 57729796874311) (lf 9298276011418640646208) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773452463) (lf 7674728343549600366652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 954858789453594670) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 105563719991326) (lf 64325255864341) (lf 64325255864341)) (node (lf 131405532717199) (lf 8560027915313891016712) (lf 131405532717199) (lf 131405532717199)) (lf 113643749955258445950943288)) (node (node (lf 104464276177038) (lf 5829855753602429288464) (lf 104464276177038) (lf 104464276177038)) (node (lf 105016045559987) (lf 9150404811357684154414) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 738671706507608084) (lf 1007709) (lf 1007709)) (lf 1153061709118619886))) (node (node (node (lf 84122371432583) (lf 3457353) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550758539) (lf 6862900447727854010392) (lf 12550758539) (lf 12550758539)) (node (lf 4362592313) (lf 9298077847537477845046) (lf 4362592313) (lf 4362592313)) (node (lf 16577781927) (lf 7010609518202224869418) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 878304191582781456) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369121227842846736) (lf 136349643374616) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 128107132035209) (lf 9150539935839179931724) (lf 128107132035209) (lf 128107132035209)) (lf 66528306159701)) (node (node (lf 3691175943) (lf 1135014320561684532) (lf 3691175943) (lf 3691175943)) (node (lf 134702322458773) (lf 9298113863140357341214) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 8781532959386884407304) (lf 114912724066449) (lf 114912724066449)) (lf 8523833451)) (node (node (lf 1400995) (lf 7084261372214724771856) (lf 1400995) (lf 1400995)) (node (lf 8389107771) (lf 9298059828740921819182) (lf 8389107771) (lf 8389107771)) (node (lf 1663131) (lf 1153002877057695764) (lf 1663131) (lf 1663131)) (lf 17249050817)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 127005875298439) (lf 6715425569931664982032) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956091) (lf 7084387492795500675124) (lf 69823350956091) (lf 69823350956091)) (node (lf 17181671632) (lf 801730897383931940) (lf 17181671632) (lf 17181671632))) (node (node (lf 7379454317793767399556) (lf 3490135) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062952877965000844) (lf 9371702677753190219800) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1614019) (lf 113262180548666) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 882803388063350834) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429028706310520840) (lf 1135014318682636312) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 92487031319405306755432466) (lf 9150368773764572102686) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100344827939109294114947140) (lf 846754800841752590) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104664330421)) (node (node (lf 10268885128) (lf 1135012670153392192) (lf 10268885128) (lf 10268885128)) (node (lf 1107986125593821334) (lf 9150422822457658785832) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 990909030104334484) (lf 9445534683447366664204) (lf 990909030104334484) (lf 990909030104334484)) (lf 114852565098911132447113276))) (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061861) (lf 102264245534736) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216607263) (lf 112162266251316) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925315) (lf 6936741474914936373286) (lf 1925315) (lf 1925315))) (node (node (lf 5167489035) (lf 3359091) (lf 5167489035) (lf 5167489035)) (node (lf 61027123585063) (lf 9150404799263056248856) (lf 61027123585063) (lf 61027123585063)) (node (lf 8412670172895966150788) (lf 112163071557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980484331) (lf 1044939574134423608) (lf 16980484331) (lf 16980484331))) (node (node (lf 10134659219) (lf 878304193193394216) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864371) (lf 9297978755151535980574) (lf 64325255864371) (lf 64325255864371)) (node (lf 61028197556295) (lf 1153037515701092412) (lf 61028197556295) (lf 61028197556295)) (lf 17114783987)) (node (node (lf 499725) (lf 1135023667417153620) (lf 499725) (lf 499725)) (node (lf 31339638497305) (lf 139649252048936) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728663) (lf 6936741461720796839950) (lf 1728663) (lf 1728663)) (lf 115457138711704186634747998))) (node (node (node (lf 13355786375) (lf 3440955) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 116557896908816) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200551866527) (lf 9150422830154240180278) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443547845) (lf 8707709970787567370278) (lf 16443547845) (lf 16443547845))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 9371810764144247308312) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135164195684672269221896) (lf 9298077857433082495048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1076488969238724782) (lf 9445777904215524180028) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108257235077) (lf 1116999921649516590) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 109961766567966) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071971074416656526) (lf 8560036922513145774088) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 113643749955257345633878072)) (node (node (lf 532511) (lf 6715299469142098378768) (lf 532511) (lf 532511)) (node (lf 7010609527555859234970) (lf 7822257252446690033710) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007691) (lf 747678905762365460) (lf 1007691) (lf 1007691)) (lf 1148555360443678910))) (node (node (node (lf 110512261111943) (lf 3490125) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879669925) (lf 7600770210677578252312) (lf 11879669925) (lf 11879669925)) (node (lf 4362575921) (lf 9298113876334496874550) (lf 4362575921) (lf 4362575921)) (node (lf 66527500755017) (lf 846773490995888176) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842263877932630150) (lf 9663963152) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953460911) (lf 9372062965723380514840) (lf 12953460911) (lf 12953460911)) (node (lf 1044949476249747592) (lf 9298276018015710412876) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 68727597867093)) (node (node (lf 12282175639) (lf 12215148598) (lf 12282175639) (lf 12282175639)) (node (lf 1098981675319459988) (lf 9298275992726942973982) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 696403) (lf 9445399575458545303564) (lf 696403) (lf 696403)) (lf 16980599019)) (node (node (lf 11342749829) (lf 9371657637358869921808) (lf 11342749829) (lf 11342749829)) (node (lf 8389107765) (lf 113261375242286) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 9445579723841686962196) (lf 6241820749) (lf 6241820749)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 98965710602256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356146207) (lf 9371783757939645825076) (lf 35738356146207) (lf 35738356146207)) (node (lf 2097360) (lf 9445534696641506197540) (lf 2097360) (lf 2097360))) (node (node (lf 5033517067) (lf 3440987) (lf 5033517067) (lf 5033517067)) (node (lf 26941189349415) (lf 9297942723055982067736) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734412161093) (lf 136351925076026) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 8781496953679609561138) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 918841536971112478) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619585683) (lf 6862999530218191224862) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724082885) (lf 950362886608748582) (lf 114912724082885) (lf 114912724082885)) (lf 9298276040563618382004)) (node (node (lf 483355) (lf 954873085252239432) (lf 483355) (lf 483355)) (node (lf 31339772813353) (lf 9150449844055423057960) (lf 31339772813353) (lf 31339772813353)) (node (lf 778329) (lf 7231970430594467725324) (lf 778329) (lf 778329)) (lf 141304224719085))) (node (node (node (lf 10000375941) (lf 3244337) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 7379562399781945344016) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200686117051) (lf 9150512901047276126260) (lf 140200686117051) (lf 140200686117051)) (node (lf 8929278100447367282850) (lf 8560081975002093977638) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758472331) (lf 3408249) (lf 13758472331) (lf 13758472331)) (node (lf 105015240155307) (lf 7379535382582227583000) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893181639) (lf 9298086860234290741312) (lf 13893181639) (lf 13893181639)) (node (lf 1957999) (lf 1098986069003108408) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 1116985077504344104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 7822257243650597011486) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465358) (lf 6936606350433440595976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577781943)) (node (node (lf 4228112407) (lf 16912769148) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023577) (lf 7084360467899201519662) (lf 66524816023577) (lf 66524816023577)) (node (lf 135254024700054) (lf 846754799298215950) (lf 135254024700054) (lf 135254024700054)) (lf 115457101795695841518534718))) (node (node (node (lf 11208417415) (lf 3408193) (lf 11208417415) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 139647641436176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200551768223) (lf 105565330604086) (lf 140200551768223) (lf 140200551768223)) (node (lf 7449927719) (lf 8781587019075087368230) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 3408255) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781442908838841073806) (lf 9298077831044803428376) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 99135754527527676485861384) (lf 9298113886230101524552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577896691) (lf 9445831948510564352062) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 864790095440904244) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995733) (lf 112160789856286) (lf 103915996995733) (lf 103915996995733)) (node (lf 44535523156041) (lf 8560081958509419560968) (lf 44535523156041) (lf 44535523156041)) (lf 140754200477940)) (node (node (lf 532497) (lf 9150269686876188377104) (lf 532497) (lf 532497)) (node (lf 9224218816401005428890) (lf 9371783754641110941742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810643) (lf 9002803822876323872788) (lf 1810643) (lf 1810643)) (lf 70927023808577))) (node (node (node (lf 92919001325701) (lf 3457359) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684976269) (lf 9371657641756916432920) (lf 12684976269) (lf 12684976269)) (node (lf 96718788228421268288241712) (lf 9298276005921082507318) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608430249) (lf 1153018270220484656) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 1187857) (lf 1187857)) (node (lf 106114751783057) (lf 6715371534432717832222) (lf 106114751783057) (lf 106114751783057)) (node (lf 13893214411) (lf 136353267253326) (lf 13893214411) (lf 13893214411)) (lf 68727329300533)) (node (node (lf 12282224791) (lf 878307492936286266) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855638) (lf 6862972514117985091624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 747674507715854348) (lf 1728707) (lf 1728707)) (lf 17114816699)) (node (node (lf 15369412773) (lf 6862945479326081286160) (lf 15369412773) (lf 15369412773)) (node (lf 12685107381) (lf 9298113871936450363438) (lf 12685107381) (lf 12685107381)) (node (lf 761933) (lf 8781695095570539806740) (lf 761933) (lf 761933)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 6863008529720864587792) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148511) (lf 7822284277342989189172) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 1044925280483213348) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 7084360455804573614104) (lf 61026184060943) (lf 61026184060943)) (node (lf 125908377215173) (lf 9372062984415078187066) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846250155) (lf 9445615769131380408370) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844559497) (lf 10603749406) (lf 114910844559497) (lf 114910844559497)) (node (lf 8929061901273753084066) (lf 98966650126366) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130306155323533) (lf 1044951123838697520) (lf 130306155323533) (lf 130306155323533)) (lf 2023543)) (node (node (lf 12550660251) (lf 1135019267223158860) (lf 12550660251) (lf 12550660251)) (node (lf 35737953558553) (lf 112161460944936) (lf 35737953558553) (lf 35737953558553)) (node (lf 680007) (lf 6567779558648170446862) (lf 680007) (lf 680007)) (lf 9445872513900345131228))) (node (node (node (lf 13221666949) (lf 3506485) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 9150449830861283524624) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691307167) (lf 136351522422836) (lf 106115691307167) (lf 106115691307167)) (node (lf 7315693637) (lf 846767993437749286) (lf 7315693637) (lf 7315693637))) (node (node (lf 918813498284261508) (lf 3506553) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904807) (lf 9297996766251510611992) (lf 105015105904807) (lf 105015105904807)) (node (lf 8486430125394151096454) (lf 9371900858127027437632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438094895) (lf 7231979464182001549372) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5704458261) (lf 878304193596047406) (lf 5704458261) (lf 5704458261)) (node (lf 33538930286613) (lf 9371783745845017919518) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405666967751) (lf 6125057697579801018376) (lf 131405666967751) (lf 131405666967751)) (lf 70926621122665)) (node (node (lf 105014031999119) (lf 1135043456478969976) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558541550665754) (lf 9371756733043346669614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 7674692289463813898254) (lf 8120901705) (lf 8120901705)) (lf 141304358953199))) (node (node (node (lf 40133852209157) (lf 3227973) (lf 40133852209157) (lf 40133852209157)) (node (lf 10994736874783047434250) (lf 6198817661073102192664) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9371810785588751483038) (lf 109963377180726) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638257831) (lf 8560081977201117233194) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3539327) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416622121) (lf 9371873814539030609944) (lf 35737416622121) (lf 35737416622121)) (node (lf 128106595147913) (lf 9372081006510169096264) (lf 128106595147913) (lf 128106595147913)) (lf 16846315699)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 9298086841542593069086) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027448525) (lf 1044909887320424456) (lf 14027448525) (lf 14027448525)) (lf 2056315)) (node (node (lf 352291) (lf 6420178585559972954128) (lf 352291) (lf 352291)) (node (lf 4362575931) (lf 9298023799943902789678) (lf 4362575931) (lf 4362575931)) (node (lf 1728715) (lf 9445534687845413175316) (lf 1728715) (lf 1728715)) (lf 17249067257))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685025421) (lf 6862945483724127797272) (lf 12685025421) (lf 12685025421)) (node (lf 141300197728433) (lf 9150449853951027707962) (lf 141300197728433) (lf 141300197728433)) (node (lf 1117020816129425608) (lf 8560136023695180660784) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 26939175854089) (lf 878300893584719896) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751733905) (lf 92369580261406) (lf 106114751733905) (lf 106114751733905)) (node (lf 8634004080183119200394) (lf 138552693194836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136905641320629)) (node (node (lf 31337759301641) (lf 1144016570873266234) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015642841255) (lf 98967321215016) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 9445480640251838119948) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 30239321546759) (lf 9371702673355143708688) (lf 30239321546759) (lf 30239321546759)) (node (lf 139101174472885) (lf 9372062977818008420398) (lf 139101174472885) (lf 139101174472885)) (node (lf 2072797) (lf 9445831925420820168724) (lf 2072797) (lf 2072797)) (lf 3424531))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 95667175669776) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244535) (lf 9150404814656219037748) (lf 35738356244535) (lf 35738356244535)) (node (lf 1040479) (lf 792723698129174564) (lf 1040479) (lf 1040479))) (node (node (lf 7379454313395251101828) (lf 3408215) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 846773498378748044) (lf 92369177608216) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 140750441922736) (lf 9298059835337991585850) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315742763) (lf 8781532981377116962864) (lf 7315742763) (lf 7315742763))) (node (node (lf 3288473613) (lf 954870333587488792) (lf 3288473613) (lf 3288473613)) (node (lf 63225610018867) (lf 6862972508620426952734) (lf 63225610018867) (lf 63225610018867)) (node (lf 59928551710733) (lf 139654889193596) (lf 59928551710733) (lf 59928551710733)) (lf 136905641205973)) (node (node (lf 84122707067016) (lf 13087801408) (lf 84122707067016) (lf 84122707067016)) (node (lf 855784546461073558) (lf 9297978760649094119464) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726246480931749908) (lf 6936777489418304241676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 114852675792889672658419772))) (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 9297978747454954586128) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638307647519) (lf 109963242962996) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 9445579732637779984420) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585067) (lf 6863008534118911098904) (lf 61027123585067) (lf 61027123585067)) (node (lf 7822338331541218279556) (lf 9298059838636526469184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792429645) (lf 1098981670956531768) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 936845489248239752) (lf 1144001175226966046) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 33538930286643) (lf 7084369466302363254814) (lf 33538930286643) (lf 33538930286643)) (node (lf 8707854109071898132620) (lf 950363987596787772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114800375)) (node (node (lf 1812111373) (lf 14227767363) (lf 1812111373) (lf 1812111373)) (node (lf 35737953542185) (lf 9298113868637915480104) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038938879508502) (lf 8707610878401625505806) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9445872510601273245884))) (node (node (node (lf 9597689991) (lf 3522871) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 113259361976336) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551866551) (lf 9372080995515052818484) (lf 140200551866551) (lf 140200551866551)) (node (lf 16443613413) (lf 7010609516003201613862) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789794827) (lf 3391869) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403384971407) (lf 105563317338136) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729259986953) (lf 9372062987713613070400) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773255855) (lf 8560172059089269456956) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108257235091) (lf 954870335063883822) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538661720085) (lf 9150449838557864919070) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405532684431) (lf 6494001586253917896712) (lf 131405532684431) (lf 131405532684431)) (lf 113643749955258445950812216)) (node (node (lf 855771350710796430) (lf 6198790635077291409424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911276715) (lf 9297978763947629002798) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 6936714443421567451156) (lf 761883) (lf 761883)) (lf 1153061709118619838))) (node (node (node (lf 92918464454791) (lf 3375437) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772115115) (lf 7084261376612771282968) (lf 15772115115) (lf 15772115115)) (node (lf 4362592305) (lf 113261912113206) (lf 4362592305) (lf 4362592305)) (node (lf 15503777959) (lf 8781496949281563050026) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955783) (lf 864780748316999696) (lf 113810124955783) (lf 113810124955783)) (node (lf 1369129474381430800) (lf 138548666662936) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1044949476249747652) (lf 136353133035596) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 66528306159669)) (node (node (lf 10268893331) (lf 864791194952532022) (lf 10268893331) (lf 10268893331)) (node (lf 846776247694688404) (lf 136350046027806) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14027432081) (lf 6124958620587021942796) (lf 14027432081) (lf 14027432081)) (lf 8523833403)) (node (node (lf 1466531) (lf 86871082516496) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 9371846805035894243374) (lf 4362575925) (lf 4362575925)) (node (lf 2056347) (lf 7010609506107596963860) (lf 2056347) (lf 2056347)) (lf 17249018049)))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 6862999522521609830416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356211759) (lf 102266661453876) (lf 35738356211759) (lf 35738356211759)) (node (lf 1802448) (lf 6936777502612443775012) (lf 1802448) (lf 1802448))) (node (node (lf 1006739467) (lf 3539287) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877562298508) (lf 6641611576436974796824) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1630403) (lf 116560715481146) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 1098976173398360114) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 864780749256523806) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619602099) (lf 9297942726354516951070) (lf 102816619602099) (lf 102816619602099)) (node (lf 100344237589254090412032012) (lf 81369430949908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 134705544077493)) (node (node (lf 10268868744) (lf 1135014321366990912) (lf 10268868744) (lf 10268868744)) (node (lf 1107989974220062870) (lf 9297996775047603634216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1098999269653364884) (lf 846753699786588172) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 114852675792886373586534460))) (node (node (node (lf 10000343173) (lf 3457327) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 9150422809263519252496) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691405495) (lf 9150503893848021368884) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925283) (lf 792724797640802342) (lf 1925283) (lf 1925283))) (node (node (lf 5167521805) (lf 3178869) (lf 5167521805) (lf 5167521805)) (node (lf 61026049777679) (lf 9297978751853001097240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1630279) (lf 9150503900445091135552) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 1071961172301299768) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 954855490918711336) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834789) (lf 9371765731446508404766) (lf 33538661834789) (lf 33538661834789)) (node (lf 61028197556239) (lf 1153055653616320595) (lf 61028197556239) (lf 61028197556239)) (lf 16577880247)) (node (node (lf 10478164998019837231116) (lf 1144030866671910996) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 66524279119913) (lf 9372080988917983051816) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023623) (lf 6936768483318561112078) (lf 2023623) (lf 2023623)) (lf 115457138711704186634616894))) (node (node (node (lf 10134610055) (lf 3506491) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289417) (lf 9150539902853831098384) (lf 128104984289417) (lf 128104984289417)) (node (lf 105015642808479) (lf 9297996782744185028662) (lf 105015642808479) (lf 105015642808479)) (node (lf 16443547813) (lf 8781496947082539794470) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 3539325) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458745999) (lf 109961363914776) (lf 131404458745999) (lf 131404458745999)) (node (lf 99135754491495030974873608) (lf 113263120072776) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1144045712696787118) (lf 8781532989073698357310) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136316053) (lf 1135002774548742190) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 9150485867354883948574) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071971074416623758) (lf 792708304966385672) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 136905775554793)) (node (node (lf 4362330129) (lf 6862873421732043227152) (lf 4362330129) (lf 4362330129)) (node (lf 9224227824150620029098) (lf 102266258800686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 614427) (lf 9445480644649884631060) (lf 614427) (lf 614427)) (lf 2105473))) (node (node (node (lf 84122371432581) (lf 3359055) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879669901) (lf 86871619387416) (lf 11879669901) (lf 11879669901)) (node (lf 8657575997) (lf 136351656640566) (lf 8657575997) (lf 8657575997)) (node (lf 66527500754985) (lf 855780690384846896) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574581174410) (lf 10939924496) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702673) (lf 9372080980121890029592) (lf 11879702673) (lf 11879702673)) (node (lf 1044949476249731208) (lf 9372081008709192351820) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 68727597867061)) (node (node (lf 10671546515) (lf 13087719478) (lf 10671546515) (lf 10671546515)) (node (lf 1499191) (lf 9372062969021915398174) (lf 1499191) (lf 1499191)) (node (lf 942163) (lf 6567779557548658819084) (lf 942163) (lf 942163)) (lf 16980598971)) (node (node (lf 15369314469) (lf 6420223621556246741008) (lf 15369314469) (lf 15369314469)) (node (lf 106115557187765) (lf 9298086850338686091310) (lf 106115557187765) (lf 106115557187765)) (node (lf 8389369941) (lf 9445588731040941719572) (lf 8389369941) (lf 8389369941)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9150395787665754980368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956079) (lf 7379562419573154644020) (lf 69823350956079) (lf 69823350956079)) (node (lf 106994141370981130044981282) (lf 846766893926121508) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3490139) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 9371729699350954491928) (lf 26941189349391) (lf 26941189349391)) (node (lf 46734412128261) (lf 138550948364346) (lf 46734412128261) (lf 46734412128261)) (node (lf 16846282987) (lf 9002857882564526833714) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559503) (lf 954870333990141982) (lf 114910844559503) (lf 114910844559503)) (node (lf 133603213631667) (lf 7084360459103108497438) (lf 133603213631667) (lf 133603213631667)) (node (lf 130305886871693) (lf 1044926379995062310) (lf 130305886871693) (lf 130305886871693)) (lf 9150688575524852891828)) (node (node (lf 3959676955) (lf 13423370312) (lf 3959676955) (lf 3959676955)) (node (lf 31339772813337) (lf 9298023796645367906344) (lf 31339772813337) (lf 31339772813337)) (node (lf 729159) (lf 8560136003903971360780) (lf 729159) (lf 729159)) (lf 141304224719037))) (node (node (node (lf 11074117765) (lf 3277107) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 7527136352371890192400) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691372719) (lf 9298086853637220974644) (lf 106115691372719) (lf 106115691372719)) (node (lf 7852597349) (lf 8781442903887011250214) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940485) (lf 3424633) (lf 9731940485) (lf 9731940485)) (node (lf 97318524510351) (lf 7822257240352062128152) (lf 97318524510351) (lf 97318524510351)) (node (lf 15503794375) (lf 116561118134336) (lf 15503794375) (lf 15503794375)) (node (lf 69826438324303) (lf 1153029265336860728) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 1144006675268616232) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 102265185058846) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929432590) (lf 6124958618387998687240) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9372063017957968363702)) (node (node (lf 4228112399) (lf 16913031292) (lf 4228112399) (lf 4228112399)) (node (lf 66524279021593) (lf 98967723868206) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385289) (lf 1071934784022183950) (lf 5973385289) (lf 5973385289)) (lf 141304358985975))) (node (node (node (lf 13356032135) (lf 3440961) (lf 13356032135) (lf 13356032135)) (node (lf 1044931881915957384) (lf 9298275985030361579536) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7084410014100092207262) (lf 9150449851752004452406) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040927463) (lf 8781713119864653971494) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 3441023) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651726) (lf 9371864807339775852568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 136352864600136) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846332147) (lf 9003056050843736145988) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087250813074) (lf 878307492533633076) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460787) (lf 9150503881753393463326) (lf 134702859460787) (lf 134702859460787)) (node (lf 44535523155985) (lf 801715504221143048) (lf 44535523155985) (lf 44535523155985)) (lf 136905708437736)) (node (node (lf 4362280977) (lf 9297843639466133225488) (lf 4362280977) (lf 4362280977)) (node (lf 9224227823600260169882) (lf 7527136368864564609070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 801722101290909716) (lf 1810635) (lf 1810635)) (lf 70926889590849))) (node (node (node (lf 110511187370117) (lf 3539279) (lf 110511187370117) (lf 110511187370117)) (node (lf 12685025445) (lf 6420223625954293252120) (lf 12685025445) (lf 12685025445)) (node (lf 106115691421873) (lf 9372080996614564446262) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835899561) (lf 7010609521500759752752) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9346855575561) (lf 1116999919636250640) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460905) (lf 6862945487022662680606) (lf 12953460905) (lf 12953460905)) (node (lf 15772262603) (lf 138552290541646) (lf 15772262603) (lf 15772262603)) (lf 68727329169461)) (node (node (lf 12282159239) (lf 12483584058) (lf 12282159239) (lf 12282159239)) (node (lf 93696104703966975552176150) (lf 95668786282536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990867) (lf 6936723446222775697420) (lf 1990867) (lf 1990867)) (lf 16846315707)) (node (node (lf 8412526037914533249156) (lf 92368640737296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100906021045) (lf 136351119769646) (lf 139100906021045) (lf 139100906021045)) (node (lf 1024093) (lf 9445795896623801139220) (lf 1024093) (lf 1024093)) (lf 3211535)))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 7084369458605781860368) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216705591) (lf 105565196386356) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876163) (lf 1098968476816965668) (lf 1876163) (lf 1876163))) (node (node (lf 10403045515) (lf 3228003) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743847) (lf 98966247473176) (lf 34637770743847) (lf 34637770743847)) (node (lf 117111478853765) (lf 9372080998813587701818) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772246187) (lf 855787287454646328) (lf 15772246187) (lf 15772246187))) (node (node (lf 792713258540826760) (lf 13087522846) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8929043885775664726162) (lf 9150395795362336374814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 846774592051052594) (lf 130305886822541) (lf 130305886822541)) (lf 8523817079)) (node (node (lf 12550627475) (lf 13826023502) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023607) (lf 9298077839840896450600) (lf 66524816023607) (lf 66524816023607)) (node (lf 974931) (lf 9445471634152094990350) (lf 974931) (lf 974931)) (lf 9445872513900345131196))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 9298023783451228373008) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200686117039) (lf 138550545711156) (lf 140200686117039) (lf 140200686117039)) (node (lf 15906709733) (lf 855775192826708006) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 9371783742546483036184) (lf 96218744414351) (lf 96218744414351)) (node (lf 1646665) (lf 136352327729216) (lf 1646665) (lf 1646665)) (node (lf 140203773485263) (lf 8781505966376422457404) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801155093) (lf 900827139535339566) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524332597) (lf 7379562407478526738462) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858267791) (lf 6493992579054663139336) (lf 114912858267791) (lf 114912858267791)) (lf 66528306077753)) (node (node (lf 87421510402190) (lf 1135043458626453624) (lf 87421510402190) (lf 87421510402190)) (node (lf 94905178124558541550600218) (lf 6863008546213539004462) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 8781496933888400261134) (lf 5973286937) (lf 5973286937)) (lf 141304358953151))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550791339) (lf 6420178589958019465240) (lf 12550791339) (lf 12550791339)) (node (lf 9371806279240076607646) (lf 9150485880549023481910) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16577847527) (lf 9002803834970951778346) (lf 16577847527) (lf 16577847527))) (node (node (lf 113811198713999) (lf 734170311808974864) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189333009) (lf 116558433779736) (lf 26941189333009) (lf 26941189333009)) (node (lf 128107132035269) (lf 113263388508236) (lf 128107132035269) (lf 128107132035269)) (lf 9224480056519836713138)) (node (node (lf 3691192343) (lf 1116991674574110772) (lf 3691192343) (lf 3691192343)) (node (lf 103915996881045) (lf 9371873817837565493278) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448521) (lf 7674692286165279014920) (lf 14027448521) (lf 14027448521)) (lf 8523849851)) (node (node (lf 417827) (lf 6641539514444890226704) (lf 417827) (lf 417827)) (node (lf 68723839311931) (lf 9371810776238875213870) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056403) (lf 846758097833099284) (lf 2056403) (lf 2056403)) (lf 141304358969537))) (node (node (node (lf 110512261177481) (lf 3473749) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906349233) (lf 7084306412609045069848) (lf 15906349233) (lf 15906349233)) (node (lf 106115624304816) (lf 9298023806540972556346) (lf 106115624304816) (lf 106115624304816)) (node (lf 1117020816129425576) (lf 8781496952580097933360) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 44531361898505) (lf 878301993096364056) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446912512144) (lf 9297915704756752678942) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1679437) (lf 139652204838996) (lf 1679437) (lf 1679437)) (lf 139104664576213)) (node (node (lf 1677893641) (lf 1144021520219095098) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841239) (lf 6863008542915004121128) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 8560081960708442816524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 70926889607277)) (node (node (lf 88859811084653856798556166) (lf 6641611572038928285712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980123837) (lf 9372080992216517935150) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 6494001601647080685604) (lf 14832804045) (lf 14832804045)) (lf 3375385))))) (node (node (node (node (node (lf 1106053) (lf 3375389) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 9297942718657935556624) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356244527) (lf 9297978767246163886132) (lf 35738356244527) (lf 35738356244527)) (node (lf 778271) (lf 7010555471708161441828) (lf 778271) (lf 778271))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877965000868) (lf 9150341748868272947224) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 140750441906352) (lf 112162668904506) (lf 140750441906352) (lf 140750441906352)) (node (lf 7449960491) (lf 846774590507515954) (lf 7449960491) (lf 7449960491))) (node (node (lf 3288473609) (lf 10939990040) (lf 3288473609) (lf 3288473609)) (node (lf 32439284424723) (lf 7084333437505344225310) (lf 32439284424723) (lf 32439284424723)) (node (lf 59928820162573) (lf 9372081032898448162936) (lf 59928820162573) (lf 59928820162573)) (lf 136905641205941)) (node (node (lf 10268885140) (lf 1116998271643877440) (lf 10268885140) (lf 10268885140)) (node (lf 1107989974220161190) (lf 9371765736944066543656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704470204565) (lf 7231925394598193938444) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792889672658288700))) (node (node (node (lf 2483134469) (lf 3195179) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999399) (lf 9371765723749927010320) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823216672815) (lf 9150485879449511854132) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892515) (lf 8781505953182282924068) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 7084369463003828371480) (lf 61026049810447) (lf 61026049810447)) (node (lf 8412634141899923931268) (lf 9371846814931498893376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639370194860933196) (lf 1153024867290284088) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 3422724115) (lf 810740302842593320) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579237) (lf 100066161770526) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 1098981670956720188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712130791)) (node (node (lf 172045) (lf 14228676692) (lf 172045) (lf 172045)) (node (lf 35737953542169) (lf 136350717116456) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728711) (lf 8781397854696597929998) (lf 1728711) (lf 1728711)) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 9298086833846011674640) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015911243935) (lf 7527109351664846848054) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906676933) (lf 7231970444888118886438) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794823) (lf 3416479) (lf 43432789794823) (lf 43432789794823)) (node (lf 105015105872015) (lf 9150449835259330035736) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729259970569) (lf 9372081002112122585152) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712696983758) (lf 9002893916859104002108) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136283283) (lf 11678277678) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325524299813) (lf 9298023791147809767454) (lf 64325524299813) (lf 64325524299813)) (node (lf 1071971074416656582) (lf 747672308692598792) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 113643491687329514818043960)) (node (node (lf 253977) (lf 6420151563962208682000) (lf 253977) (lf 253977)) (node (lf 105015911211163) (lf 9371765740242601426990) (lf 105015911211163) (lf 105015911211163)) (node (lf 680011) (lf 9002749779680795328532) (lf 680011) (lf 680011)) (lf 1153061709118554302))) (node (node (node (lf 92919001325703) (lf 3391821) (lf 92919001325703) (lf 92919001325703)) (node (lf 102816082649227) (lf 7379409281792660979736) (lf 102816082649227) (lf 102816082649227)) (node (lf 4362575929) (lf 9298086854736732602422) (lf 4362575929) (lf 4362575929)) (node (lf 9076870068535266164902) (lf 9002857878166480322602) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113811198828687) (lf 878307490117713936) (lf 113811198828687) (lf 113811198828687)) (node (lf 1369129474381381648) (lf 139648178307096) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 936859236700815496) (lf 138552156323916) (lf 936859236700815496) (lf 936859236700815496)) (lf 68727329415221)) (node (node (lf 10671562903) (lf 878307492667850806) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675319574692) (lf 138549069316126) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027399313) (lf 6493893502061884063756) (lf 14027399313) (lf 14027399313)) (lf 17114833147)) (node (node (lf 10773348921001831055364) (lf 9150296708473952649232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 68723839311925) (lf 112161863598126) (lf 68723839311925) (lf 68723839311925)) (node (lf 1126020867216195738) (lf 8707709960891962720276) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 1157564759124410560)))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 7084360451406527102992) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356211743) (lf 9150422829054728552500) (lf 35738356211743) (lf 35738356211743)) (node (lf 2097372) (lf 7231925407792333471780) (lf 2097372) (lf 2097372))) (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877964951692) (lf 6715398552731947221016) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1663171) (lf 9298113878533520130106) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 1153019369732112434) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 878307491057238046) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617462112403) (lf 9371729702649489375262) (lf 100617462112403) (lf 100617462112403)) (node (lf 100344827939109294114947084) (lf 846766895469658148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298276040563618513108)) (node (node (lf 1269787) (lf 1144019869408149568) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 9371783751342576058408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 882782497342423052) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304224768245))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 9297996761853464100880) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691405487) (lf 9298077846437966217268) (lf 106115691405487) (lf 106115691405487)) (node (lf 1990851) (lf 6936768496512700645414) (lf 1990851) (lf 1990851))) (node (node (lf 5167489029) (lf 3252619) (lf 5167489029) (lf 5167489029)) (node (lf 91277957943850287122137102) (lf 9371765728147973521432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302198343) (lf 9298077853035035983936) (lf 5302198343) (lf 5302198343)) (node (lf 16980484301) (lf 1153025966801928248) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 7084387480700872769566) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465414) (lf 5239505895649074839560) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114783975)) (node (node (lf 1302559) (lf 16644333688) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 6715425586424339398702) (lf 66524279119897) (lf 66524279119897)) (node (lf 1630359) (lf 6936777490517815869454) (lf 1630359) (lf 1630359)) (lf 115457138711704186097745982))) (node (node (node (lf 11208351879) (lf 3522875) (lf 11208351879) (lf 11208351879)) (node (lf 792726454291169416) (lf 136349106503696) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 140200551833775) (lf 9371783759039157452854) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369543845) (lf 9002857875967457067046) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 9371846792941266337816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 99135754527523827993837576) (lf 9298086864632337252424) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1144045712428351662) (lf 9002893917958615629886) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117110136283269) (lf 1144009973803499566) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337364) (lf 9298059819944828796958) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071970524325265550) (lf 6936768480020026228744) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 141303956283625)) (node (node (lf 204817) (lf 7084234350616960499728) (lf 204817) (lf 204817)) (node (lf 9224227824150620029082) (lf 9150422825756193669166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007643) (lf 6936768486617095995412) (lf 1007643) (lf 1007643)) (lf 70927023841401))) (node (node (node (lf 92918464454789) (lf 3408207) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906250923) (lf 9150296712871999160344) (lf 15906250923) (lf 15906250923)) (node (lf 4362543153) (lf 138550679928886) (lf 4362543153) (lf 4362543153)) (node (lf 66527500509225) (lf 1044931877552980016) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581174406) (lf 9664225296) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 106114751783081) (lf 6420223629252828135454) (lf 106114751783081) (lf 106114751783081)) (node (lf 1663051) (lf 116562057658446) (lf 1663051) (lf 1663051)) (lf 66528306045013)) (node (node (lf 12282159251) (lf 1144014371850010678) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 9372080983420424912926) (lf 31339772796967) (lf 31339772796967)) (node (lf 679955) (lf 738667308461096972) (lf 679955) (lf 679955)) (lf 17114816755)) (node (node (lf 99517145063557) (lf 6641584550441164013584) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559227) (lf 9371873826633658515502) (lf 12953559227) (lf 12953559227)) (node (lf 761941) (lf 9002893894868871446548) (lf 761941) (lf 761941)) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 9297969740255699828752) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956063) (lf 7527136372163099492404) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 855774093315080228) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3539291) (lf 10403029131) (lf 10403029131)) (node (lf 61026184060971) (lf 6715425574329711493144) (lf 61026184060971) (lf 61026184060971)) (node (lf 97926681079912863791333380) (lf 139650460008506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 8781505960878864318514) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 10603487262) (lf 114908697043081) (lf 114908697043081)) (node (lf 133602945163411) (lf 7527082316872943042590) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306155323589) (lf 801737496265637936) (lf 130306155323589) (lf 130306155323589)) (lf 9298262528114529304756)) (node (node (lf 10671579283) (lf 1135017068199903304) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136309) (lf 109962437656616) (lf 66524279136309) (lf 66524279136309)) (node (lf 974937) (lf 9002893890470824935436) (lf 974937) (lf 974937)) (lf 141304224653501))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 7600923328666862616592) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691372703) (lf 116560312827956) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258149) (lf 801731996895559718) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758505101) (lf 3449251) (lf 13758505101) (lf 13758505101)) (node (lf 97318524477583) (lf 102264782405656) (lf 97318524477583) (lf 97318524477583)) (node (lf 15503843527) (lf 9150539929242110165056) (lf 15503843527) (lf 15503843527)) (node (lf 69826438324271) (lf 1099009158747635768) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5704425491) (lf 878300895061114926) (lf 5704425491) (lf 5704425491)) (node (lf 64324987412501) (lf 9150422816960100646942) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644899552838074382) (lf 6493893499862860808200) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2039929)) (node (node (lf 86441664369572064459407374) (lf 17046986878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 9150395804158429397038) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1152999578522812430) (lf 8120901717) (lf 8120901717)) (lf 141304358985967))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044931881915941000) (lf 9372062961325334003728) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 9371810785588751548590) (lf 9298023804341949300790) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16577798375) (lf 792726996664057898) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 3473791) (lf 113809185431687) (lf 113809185431687)) (node (lf 8781505959783715618958) (lf 113259898847256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035271) (lf 138551887888456) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443662515) (lf 9445831951809099235396) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 954870335466537012) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 9298077834343338311710) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523123217) (lf 6936777487219280986120) (lf 44535523123217) (lf 44535523123217)) (lf 140754200477928)) (node (node (lf 303139) (lf 9371630615761105649680) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 105564793733166) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 6936777493816350752788) (lf 2056413) (lf 2056413)) (lf 141304359002361))) (node (node (node (lf 110512261111941) (lf 3375445) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879620749) (lf 6641584554839210524696) (lf 11879620749) (lf 11879620749)) (node (lf 141300197744829) (lf 7527136375461634375738) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108474212521) (lf 7231970450385677025328) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140973581) (lf 1134996725959720976) (lf 1140973581) (lf 1140973581)) (node (lf 11879653521) (lf 7084306415907579953182) (lf 11879653521) (lf 11879653521)) (node (lf 13758980235) (lf 139651802185806) (lf 13758980235) (lf 13758980235)) (lf 112434528969722038816768052)) (node (node (lf 6715326495144419672198) (lf 13087752250) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407757334) (lf 9297942731852075089960) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 7231871351402665394188) (lf 1728659) (lf 1728659)) (lf 16846250171)) (node (node (lf 1368103) (lf 9150341744470226436112) (lf 1368103) (lf 1368103)) (node (lf 16980091067) (lf 138550143057966) (lf 16980091067) (lf 16980091067)) (node (lf 1810645) (lf 9003083046053221351444) (lf 1810645) (lf 1810645)) (lf 3408145)))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 7600878292670588829712) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576082975) (lf 9150449850652492824628) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876131) (lf 1153011673150717988) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3260771) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 9150395792063801491480) (lf 25841409253391) (lf 25841409253391)) (node (lf 125908377247941) (lf 7527172407557188288576) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224444023324234301610) (lf 882808885621522488) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936828446616682632) (lf 1134996726899245086) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929061900174174208146) (lf 9297969747952281223198) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130306960629901) (lf 846774592856358962) (lf 130306960629901) (lf 130306960629901)) (lf 8121147447)) (node (node (lf 12550627467) (lf 1135020366734786638) (lf 12550627467) (lf 12550627467)) (node (lf 31339772715033) (lf 113260972589096) (lf 31339772715033) (lf 31339772715033)) (node (lf 679959) (lf 747675607227482126) (lf 679959) (lf 679959)) (lf 9445872513900345000124))) (node (node (node (lf 7231862348606289805445) (lf 3408183) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 89464347826477860678582280) (lf 9371810759746200797200) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200686117023) (lf 139650057355316) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443580645) (lf 1044926379994841126) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971431) (lf 7379562404179991855128) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259987013) (lf 138551351017536) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773485231) (lf 9002866895261339729980) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704425477) (lf 918841538044854318) (lf 5704425477) (lf 5704425477)) (node (lf 31339638464533) (lf 7527136360068471586846) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967695) (lf 6567779555349635563528) (lf 131405666967695) (lf 131405666967695)) (lf 70926621024313)) (node (node (lf 104464276209814) (lf 1144052854756982908) (lf 104464276209814) (lf 104464276209814)) (node (lf 94905178115550791936065562) (lf 7084369475098456277038) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120901657) (lf 9003056021156922195982) (lf 8120901657) (lf 8120901657)) (lf 141304358887615))) (node (node (node (lf 40134926016521) (lf 3408201) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452171) (lf 6641539518842936737816) (lf 11745452171) (lf 11745452171)) (node (lf 1581121) (lf 9298059833138968330294) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 6936777505910978658346) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 878285499884830736) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622097) (lf 9298113859841822457880) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912455598217) (lf 9298086866831360507980) (lf 114912455598217) (lf 114912455598217)) (lf 2007157)) (node (node (lf 3691175955) (lf 1116999922052169780) (lf 3691175955) (lf 3691175955)) (node (lf 134702859460773) (lf 116558836432926) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448465) (lf 9445579717244617195528) (lf 14027448465) (lf 14027448465)) (lf 8389615731)) (node (node (lf 1351843) (lf 6715326490739862650896) (lf 1351843) (lf 1351843)) (node (lf 4094124085) (lf 109962840309806) (lf 4094124085) (lf 4094124085)) (node (lf 1728667) (lf 1071938082557067284) (lf 1728667) (lf 1728667)) (lf 17249067201))) (node (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906250893) (lf 7379454317788934766616) (lf 15906250893) (lf 15906250893)) (node (lf 1153027620231151792) (lf 9371810782835944980538) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1049465172316979368) (lf 9002857881465015205936) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473615) (lf 864780748853870616) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 9371702681051725103134) (lf 1466419) (lf 1466419)) (node (lf 59928820162635) (lf 9372081013107238862932) (lf 59928820162635) (lf 59928820162635)) (lf 134706483601589)) (node (node (lf 3825410069) (lf 12885426211) (lf 3825410069) (lf 3825410069)) (node (lf 135802505322675) (lf 7084369471799921393704) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 8781442889593360089100) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 70926889558125)) (node (node (lf 100617059377319) (lf 6715398548333900709904) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980091061) (lf 6863008549512073887796) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 747687701855387684) (lf 16980353237) (lf 16980353237)) (lf 3408153))))) (node (node (node (node (node (lf 1138821) (lf 3391773) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 9371729694952907980816) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244511) (lf 9371765743541136310324) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248788689) (lf 8560081973902582349860) (lf 17248788689) (lf 17248788689))) (node (node (lf 7379454317793767399558) (lf 3473751) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1062946280492531852) (lf 9297915701458217795608) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 565315) (lf 9298077849736501100602) (lf 565315) (lf 565315)) (node (lf 8255266859) (lf 855781789896474674) (lf 8255266859) (lf 8255266859))) (node (node (lf 44533509398537) (lf 13087473688) (lf 44533509398537) (lf 44533509398537)) (node (lf 63225878470707) (lf 95668115193886) (lf 63225878470707) (lf 63225878470707)) (node (lf 59928551661581) (lf 74772361183240) (lf 59928551661581) (lf 59928551661581)) (lf 136905641074869)) (node (node (lf 84122707067016) (lf 1116999922857476160) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107989974220161174) (lf 102265856147496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098999269653364932) (lf 9002812825677532119052) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852675792889672121417788))) (node (node (node (lf 4630618117) (lf 3244331) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 7084387473004291375120) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672799) (lf 9298059832039456702516) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990891) (lf 9445588739837034741796) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 100065759117336) (lf 34637770711055) (lf 34637770711055)) (node (lf 8412670170696942895236) (lf 7600977398250670227520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788191944845590604) (lf 936853181466918968) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 82814444134824463330082835) (lf 878301994170105896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579221) (lf 9150404802561591132190) (lf 31339638579221) (lf 31339638579221)) (node (lf 1695823) (lf 1098981670956818492) (lf 1695823) (lf 1695823)) (lf 16712130743)) (node (node (lf 499733) (lf 1135023665269669972) (lf 499733) (lf 499733)) (node (lf 66524816023605) (lf 138549740404776) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023635) (lf 9445480641351349747726) (lf 2023635) (lf 2023635)) (lf 70927023792239))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289445) (lf 9371873810140984098832) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200551866543) (lf 102266795671606) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906676901) (lf 8560136018197622521894) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863667727) (lf 3441021) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458746023) (lf 9298023787849274884120) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135754527527676485877828) (lf 112163608428616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1144045712696983726) (lf 8781695117560772362300) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516071190661) (lf 13087653934) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325524299797) (lf 9371810767442782191646) (lf 64325524299797) (lf 64325524299797)) (node (lf 936862535504150670) (lf 6936723444023752441864) (lf 936862535504150670) (lf 936862535504150670)) (lf 113643749955258445145505848)) (node (node (lf 253969) (lf 6641512492847125954576) (lf 253969) (lf 253969)) (node (lf 138001528610987) (lf 7084387489496965791790) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007699) (lf 9445471637450629873684) (lf 1007699) (lf 1007699)) (lf 1153061708850118846))) (node (node (node (lf 110511187370119) (lf 3457357) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633913991695749628042) (lf 7526983234382605828120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 70922862567481) (lf 116560447045686) (lf 70922862567481) (lf 70922862567481)) (node (lf 1908841) (lf 6936777509209513541680) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 918841536031588368) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702697) (lf 9298275989428408090648) (lf 11879702697) (lf 11879702697)) (node (lf 1044945627757707400) (lf 139651667968076) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68727597867109)) (node (node (lf 10268893319) (lf 954870335600754742) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675319574676) (lf 139648580960286) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 941365585509941392) (lf 6936615359831718608908) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980599027)) (node (node (lf 12148088997) (lf 9297870661063897497616) (lf 12148088997) (lf 12148088997)) (node (lf 8389140541) (lf 9371864819434403758126) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 9002857866071852417044) (lf 1810525) (lf 1810525)) (lf 3195139)))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 7600869285471334072336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956087) (lf 9297996781644673400884) (lf 69823350956087) (lf 69823350956087)) (node (lf 17181671632) (lf 9002812838871671652388) (lf 17181671632) (lf 17181671632))) (node (node (lf 2885804043) (lf 3391835) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 95667712540696) (lf 1433647) (lf 1433647)) (node (lf 1613893) (lf 9371900854828492554298) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 7010609522600271380530) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 900827138461597726) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816485367955) (lf 6715425577628246376478) (lf 102816485367955) (lf 102816485367955)) (node (lf 100344827939109294114897932) (lf 116009617260582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9298276040563618513076)) (node (node (lf 253979) (lf 1144021520621748288) (lf 253979) (lf 253979)) (node (lf 35737953558581) (lf 105564391079976) (lf 35737953558581) (lf 35737953558581)) (node (lf 729171) (lf 1098955282677432332) (lf 729171) (lf 729171)) (lf 141304224768189))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 9371783738148436525072) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691405471) (lf 113261777895476) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990819) (lf 7010555472807673069606) (lf 1990819) (lf 1990819))) (node (node (lf 9731940491) (lf 3375481) (lf 9731940491) (lf 9731940491)) (node (lf 97318524510375) (lf 7084387477402337886232) (lf 97318524510375) (lf 97318524510375)) (node (lf 6912811079) (lf 113262583201856) (lf 6912811079) (lf 6912811079)) (node (lf 1135037413930598604) (lf 1044942872669356088) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299827) (lf 7379535385880762466334) (lf 64325524299827) (lf 64325524299827)) (node (lf 100948774286038799349235726) (lf 6493884492663606050824) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114783927)) (node (node (lf 2080563215) (lf 16644595832) (lf 2080563215) (lf 2080563215)) (node (lf 66524816023593) (lf 6862999539014284247086) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 8781451897892126474254) (lf 2023575) (lf 2023575)) (lf 115457138711701987074490430))) (node (node (node (lf 13355835527) (lf 3375425) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881915957412) (lf 138548129792016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 140200551833759) (lf 7527136373262611120182) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047274535) (lf 9445579733737291612198) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 8781505959783715651750) (lf 112160387203096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 99135754527527676485877768) (lf 116561655005256) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 111830139851395719213236274) (lf 9003056047545201262654) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 810731505810817156) (lf 1144021519413788718) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 9371846796239801221150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 7010555456314998652936) (lf 1712209) (lf 1712209)) (lf 1153058410315284712)) (node (node (lf 532505) (lf 83572547584016) (lf 532505) (lf 532505)) (node (lf 9224227824150619963546) (lf 9297996778346138517550) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608356753915930) (lf 7010555462912068419604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70927023841345))) (node (node (node (lf 110510650499205) (lf 3440975) (lf 110510650499205) (lf 110510650499205)) (node (lf 11476967565) (lf 9297870665461944008728) (lf 11476967565) (lf 11476967565)) (node (lf 8657575985) (lf 139650191573046) (lf 8657575985) (lf 8657575985)) (node (lf 136904835915945) (lf 1071953475719856176) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600842271574514024582) (lf 13087408144) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524493969) (lf 6641584558137745408030) (lf 97318524493969) (lf 97318524493969)) (node (lf 5302231115) (lf 9298113889528636407886) (lf 5302231115) (lf 5302231115)) (lf 66528305913909)) (node (node (lf 10671546503) (lf 864793393975787578) (lf 10671546503) (lf 10671546503)) (node (lf 34638307680295) (lf 6715398561528040243240) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 6494001588452941152268) (lf 1745107) (lf 1745107)) (lf 17114816747)) (node (node (lf 12148056197) (lf 6715371526736136437776) (lf 12148056197) (lf 12148056197)) (node (lf 139101174472891) (lf 116559910174766) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389369933) (lf 9445615752638705991700) (lf 8389369933) (lf 8389369933)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 9371756716550672252944) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638576148527) (lf 7600923348458071916596) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925349) (lf 882795691481956388) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 6862999526919656341528) (lf 26941189316623) (lf 26941189316623)) (node (lf 117111747322053) (lf 9298276008120105762874) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040943787) (lf 9445588747533616136242) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 10940039198) (lf 114910844559501) (lf 114910844559501)) (node (lf 6863008549520194945170) (lf 7822230222052832739358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724033677) (lf 846773492539424816) (lf 114912724033677) (lf 114912724033677)) (lf 9298276040562678857908)) (node (node (lf 10671579275) (lf 13691805772) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558569) (lf 9298059825442386935848) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 6125057700878335901710) (lf 729111) (lf 729111)) (lf 141304224522429))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 57728186064937) (lf 105562780467216) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200686117047) (lf 9298113875234985246772) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852630117) (lf 6936777503711955402790) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758472325) (lf 3473785) (lf 13758472325) (lf 13758472325)) (node (lf 131404458762415) (lf 9150422813661565763608) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893165191) (lf 9298113881832055013440) (lf 13893165191) (lf 13893165191)) (node (lf 69826438291535) (lf 1153055653616320568) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3556974613) (lf 837765199141748782) (lf 3556974613) (lf 3556974613)) (node (lf 33538930286629) (lf 9297996769550045495326) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858300559) (lf 6936615357632695353352) (lf 114912858300559) (lf 114912858300559)) (lf 70926621139049)) (node (node (lf 105014032031887) (lf 17047249022) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576115755) (lf 9297969756748374245422) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 7010609502809062080526) (lf 5973385241) (lf 5973385241)) (lf 141304358985919))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 9372080975723843518480) (lf 1400875) (lf 1400875)) (node (lf 9371810785588751548574) (lf 9371810780636921724982) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15638257863) (lf 6936768498711723900970) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938927759) (lf 3506559) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 9298086838244058185752) (lf 1450033) (lf 1450033)) (node (lf 114912455614601) (lf 139651399532616) (lf 114912455614601) (lf 114912455614601)) (lf 16577880243)) (node (node (lf 954862087250813060) (lf 12080930868) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573477) (lf 113260301500446) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535388905489) (lf 846751500763332616) (lf 44535388905489) (lf 44535388905489)) (lf 140754200461544)) (node (node (lf 319523) (lf 6198817656675055681552) (lf 319523) (lf 319523)) (node (lf 35738222026805) (lf 9150449847353957941294) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810587) (lf 9002812830075578630164) (lf 1810587) (lf 1810587)) (lf 17249067261))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906250917) (lf 6715371531134182948888) (lf 15906250917) (lf 15906250917)) (node (lf 141300197744817) (lf 105565599039546) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835670185) (lf 7674692308155511570480) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1140973577) (lf 1135014318145765392) (lf 1140973577) (lf 1140973577)) (node (lf 12953460881) (lf 7822176178857304195102) (lf 12953460881) (lf 12953460881)) (node (lf 13893197963) (lf 136353669906516) (lf 13893197963) (lf 13893197963)) (lf 136905641320661)) (node (node (lf 1253401) (lf 1135014320964337722) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 9371729708147047514152) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 8781397853597086302220) (lf 1744981) (lf 1744981)) (lf 9372081034555501134010)) (node (node (lf 30239724216359) (lf 9297915697060171284496) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559221) (lf 139649654702126) (lf 12953559221) (lf 12953559221)) (node (lf 1810637) (lf 9445804903823055896596) (lf 1810637) (lf 1810637)) (lf 3457297)))) (node (node (node (node (lf 1597587) (lf 3326247) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 100065222246416) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705583) (lf 9298023803242437673012) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925351) (lf 7010609514903689986084) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3309923) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 9297969744653746339864) (lf 61026049810471) (lf 61026049810471)) (node (lf 117111747289221) (lf 109964048269376) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 1044938474622779448) (lf 1941613) (lf 1941613))) (node (node (lf 936845489248256140) (lf 1135014319085289502) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8929061901273685835922) (lf 9371756724247253647390) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8707854109071898132676) (lf 103359663538232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523800631)) (node (node (lf 837756402512576650) (lf 14227767331) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524279136297) (lf 9298086847040151207976) (lf 66524279136297) (lf 66524279136297)) (node (lf 974919) (lf 6936723447322287325198) (lf 974919) (lf 974919)) (lf 9445872513899808129212))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 109960827043856) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911309487) (lf 9298276004821570879540) (lf 105015911309487) (lf 105015911309487)) (node (lf 15638241477) (lf 1071947978161717286) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015105904783) (lf 7527136356769936703512) (lf 105015105904783) (lf 105015105904783)) (node (lf 40136939708425) (lf 139650862661696) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452495) (lf 9445588753031174275132) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704687637) (lf 927848737299611694) (lf 5704687637) (lf 5704687637)) (node (lf 64325255864357) (lf 7822284265248361283614) (lf 64325255864357) (lf 64325255864357)) (node (lf 113813078204559) (lf 738665109437841416) (lf 113813078204559) (lf 113813078204559)) (lf 113643749955258445950943320)) (node (node (lf 104464276209806) (lf 1144052856904466556) (lf 104464276209806) (lf 104464276209806)) (node (lf 94905178124557991190806554) (lf 100067235512366) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778333) (lf 6567779561946705330196) (lf 778333) (lf 778333)) (lf 140204578889919))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772016811) (lf 6715326495137909162008) (lf 15772016811) (lf 15772016811)) (node (lf 4362592317) (lf 112162400469046) (lf 4362592317) (lf 4362592317)) (node (lf 16040911015) (lf 846770192461004842) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 878288798419763216) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416572945) (lf 9371900836136794882072) (lf 35737416572945) (lf 35737416572945)) (node (lf 128106595131529) (lf 116561923440716) (lf 128106595131529) (lf 128106595131529)) (lf 68727597867123)) (node (node (lf 3691241495) (lf 1135006073083625524) (lf 3691241495) (lf 3691241495)) (node (lf 134702859460757) (lf 9150539910550412492830) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 7674728314962298044424) (lf 14027432137) (lf 14027432137)) (lf 8389615675)) (node (node (lf 1368227) (lf 6862900443329807499280) (lf 1368227) (lf 1368227)) (node (lf 68723570860085) (lf 9150485876150976970798) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056395) (lf 1098959680723943444) (lf 2056395) (lf 2056395)) (lf 17249050873))) (node (node (node (lf 6198790635083801870468) (lf 3539285) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684927117) (lf 7527028270378879615000) (lf 12684927117) (lf 12684927117)) (node (lf 140750441922748) (lf 109963645616186) (lf 140750441922748) (lf 140750441922748)) (node (lf 1117020816129196200) (lf 7231979457584931782704) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 44533509398543) (lf 878307490654584856) (lf 44533509398543) (lf 44533509398543)) (node (lf 32439284441139) (lf 6641611579735509680158) (lf 32439284441139) (lf 32439284441139)) (node (lf 59928551710789) (lf 138555109113976) (lf 59928551710789) (lf 59928551710789)) (lf 139104933028053)) (node (node (lf 84628054252196339615170568) (lf 12886237248) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015642742935) (lf 100066832859176) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 9445525676248111906828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926889492541)) (node (node (lf 96218610196615) (lf 6862972500923845558288) (lf 96218610196615) (lf 96218610196615)) (node (lf 1135012671898730676) (lf 7084369478396991160372) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16980353229) (lf 6936723459416915230756) (lf 16980353229) (lf 16980353229)) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p30536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c38f87aa908f3d5c42350178e4e1d5280ac76308360f2a809c1210376018403581951df140461cf900f8e3a1d1a800c44f1e653fc6435885a8afb15a42be44cf895a133a44bc7550cae16c23f6c7230ea1000e00188970fd93e262219000833b0c2c21f8f89033606747f8458b8e12162a806c569026615fa3ffc8610ffd3bc606d8ef090fb226443e500b809e03a2435c8cf10d53e263b583f31f113e860b28fa0a01310944154e058ade3812803c5970b2a0dd2802c5690b6a04fc37785ed0afd161e2b785869e7715bc79d50038b5e1d42800c30b1e893eae39187c29c5f112479f4e058dfe3eaa6a7cd4f1c5e0864702458b8ade17f42c54fff82ca06ec0c4818501963ffa773ce3104763b9a7ffc1411fb520ae0fb8374855b0ab446a88a710553ff62b7858a9ff71d0c1c2c38511853fe62de85f30ad204e4374857f1fef3f743a14fe78ad204e47f34ff5829a05140104ff38332070a278c4f10bc93fc60b483831fb608140c3814700410e1646288b087070e0c2d783849fdf203444c88c89fdb1d7c3758feb87be1e127dacfb50e7d3fa62b48fe78dd215fa79ac4431e693f9629e80ea9fc7175c7c24fe188863dea7efc07903113f7677b88b09fb701ac03080209fb31c6c7ad4fd786e23f561dc8fd3907a3f4646288469f9f15a4248857a9eeb1d6c7ba483b919e20ea35ec6bd0e513f367bf88ae9f9712b4440c8cf1102168a394c7290e5a18c242ac85710a93f2646a8871914e21c27e3c7650f853b7638e83951db93f162da8fc38be615a43748785034e15fa7e0c7c31f7f16bc0de4fbd8fc23eda1e5c2ff07953eee2248ede9f731f5c7dbc5f90c19162e0a5858a9f6b167c2674fb38e4e1d427d8c4351f62010c0e04fb1886a3e1c79e819500413ebe2fb860c9f5b10bc76f4fab8bfa162a451c56f11453ea60108fa7832e06ea40cc85710313e962fb85630c153e8e0dd8fa18222062241fc8b5107d3e7e39287210c613e764678f9c9e8f3d1c4664f9d909e11c273dc76f0eda18c2152c2a51cf53e6e3b884490f913e662b785fb0b153e5e2b7858a8b0f125c2c34f958ade161a044c12d062d021e043800501113e4e3298f918c7619f2360c6bd0d8218c27c7c6f90e0a18c27c6c75f07b61e127c5c2ff1d1d3e2618583cc9f0f10d47c2c17103793e0e0cb80cb0375210e42b88429f033d5c43b4f7f919e23327a1c3e71e853df639381711ef70c2c1c34f798c061c7c20787aa9eef066476f83cd02d605c418d4f758c061c7c21387aa9ee717d47b34f718e3e103c7ad4f6f896213a27b6c8c511853dae4638f5f0afd21e643c8785116a231a7b4c2ff06993d9e3f1860c9ecb13447b1c8771ec3231442e4f5f916a21e27aec44102e23b7a7adc6030eb61f3c7a187ab1eb3230c7abc8c511a11ff643b88c50ff93d563b887230fb610c43e14f538f863d462ea860c9e9f05940c24f4d8ca61f027a5c1690309205e44c8816900f23144034f498bf21f7c3064f47919e213a7a2c1690e5e0e1a7a1c7cf1e831d6c3c24f3f82ca3b7a79ec19703793cee2fd84970b1113de27b8ef09e73198c33085b09e6f1a5c3634f358ee23cce39787c29e4b077c3318f24917b097c31848019132200240dc8bd10353cb632c8f2c8a27144c1414f3181421792797c1cd13d93cb602682129e53078c7944f2b8c921c3a794c12d06b2226a28ec6770ea5144e289851d0bc93c9e31e867c9e4b014c108469580721a52456c19d033600823f3c7e7000522960dc80e690071a642f247f1915a22923d1c7f110051e6e3cd85d50f4512a624484a89e47014c2d84f218ca619f278fc6530cf51a9634181d9011a141c3524f1d809a083a45ec8bf105d1a963528258903b22f440e48a183ba00ec32681f28fdf184c3f788a09e37122c02785430cba12e278cc6af10671a3434785e4841318c401082090c62008439881730715209645f88248fd71fac41948ab891200ec32684a4894f122401d864d094d208e45588bd1045228e2fa858a91371b5418e47e98fd2226c30946a58d4a208c45e88a29e2f17d430540ed8c7e19e2075c0eb001e03b2758cf171d6229042a88a429e2f28fc663855319953c4e1d7839b076229da76ac39f07662a92525ca1314961bcc5294eb18aae155466d473d9d621cf476a47398e723c4a78acba7174a1ba45d04f138efa33fa788c253049a190433c4f0f8daa18f43864f0d813e1792785c09d0d22099a784c8b3116a214a340c68116913c1e45b8861914e2182782c5650c151a0657c866d16c519fe34086150cfd3c0e16e8a8e9e0315bc2d842bd857a3bfe34b86c89dfb0f0c18f862704cd1dd61e887738eea1dcc3184efb9dc6070c77cc19700411a5624485850c9212a2349c6950d26179277bc8c510ed3bd6277850a9de71dac12d83f5079d152e2ad84b10a953bc6258855b0a8d3bbe3b887c49ddb157c775c5f70c113ba63b587a09dcf350c6a582251aa11b3634b82668d971b3430f86ca9dcb205c44c88d6879706441ee83b887930f2c2f183c89dc705ac0ca81c29dc30b2410946ab8c7a19e2354c6a90d5618c276fc19903793b7617f83709db716f41d087428b7f15a42c885bf0afd3b6676d8ed918a60e4c60e4edb958a2aa41c78a9c9db30e941cc8c028133025404c85e483cb04b418d41d583aa079276bc0310171) (ReplayFast.packedGroup 6 0x1bac56e4edb9db644ce7e68f56a2633dfc7ab4ffb9ff63fb27e9c15b105f0bfc20d871f202a3f4c1b84825904a20ba897c07d2095446688c84e2a25b1d6c21090591eb21eaa0abc80d1095054e0ab800902a544ae3748742a25319641095127800e020283cc5b320f144967b68784a20f0bb48835123813a0082890c75b1ed5426684c8532a23f174c304511d8ec6107c3d5511b91263b6a88cc02f0951445e24685e4a15b1bac85651158c961c3225ec4bd0e8914862478520a2271bcc7f551118ca639ea887c5af038544361028020a2171c6c3a1510983fa093a0ffc1ff0499441e0fe82528fdb1f6c3f6447d85da11f27f5c75f1fd544163b883cca20719dc3aa51018d7e1aec31850ff8c8a129287ec13f204943ee01090f9832e037c0dd50f79daa062a87ac4b90b6141de09f8de88a1f15ec83b850ea1e717a477a90770af543c62bd90ef9fba1cfa876c75f111543ae38886f3027e0fa46f350e9910622e2873c15f1eea439638f888511a5438e31e86ab21c3188438750df8c921282426c3b9109a232a86ec7d90fd9436e369870ea1b3059c04150d7872a1d0a86ac7710f91434e2588544a1a33e0c81850cf8b921432161c2c31dfd4336277888aa19700d425150c9895a414a863c0d5004143160e180e181ba03840104857809a215a861c66d202143063b583f30f413ed602e866d1f6942fe03b818aa17b1c8c3e050bb80ee062285cc71f20d119ce3398630a16f19342544f0f86c63c3c1b450b58b5e0622859c047049d42c624786dd1f2940ee3eb903aa15f113c0de50ad875a1d0a855c87111aa1eba7b2c4910bd23d942be50a99fee15fa853c0350949423684688d48a5b14b47e487a8a14b3b5412a50a38bd604ec379857ea1431cbc22787c8a13f112484d509d810200440a7509b8ee21f0a84cc8711029403636e900ca12f16843a150958b561d52849c4f30c6141562259054a12323447b69058a11f16f41d68fc2a11b21c4298508b8eb61c6c3d444eb8ad213a427584ab091e1fe477b857aa11300ac0405087802e053a842c63d0d56418e310870c89a313447b1cf630af51a4e0b690628a831a4c2a084f8a01f0e848075083895a14ba840c02f094541fe27985e4916705cc459507d8fbe182283dcfc90a5941e6248857d0a1241de433887aa0eb20ec76e50738a663f243d650258bd21244812857ca0e3223446b506f825606ea836c16b004141ae38d90698eb61eaa833c1bb03321152832c0570991418e18681309037192425247179fba15ea388c7170c321c420eac1d510360b92830c16b0261417e7b184c8a0bb220443a48918d261b22001c0031121416e3b187aaa0b317cc3af83e10f09415e0fe82d4a0ab07f41c5505389de14b2828c35504820e22819c30b070540267ca8f97029a12927d8c03909493d0e0fe83829dfb19dc2754ee18e4e1d4a76ac02b005e1622467c173118b01242d848bf893a3e5245ac5f50c1122ce0b68020915305c47d848a78e3e402244fc1e31df922761a39032913317cc7a14895875e3b5242bc1df1dc10c260ed830883f7075c0fd425983b2096224ac487092916062b485808a5f1804297457f8ad215fa2bdc5690af5160e2b485828f57180c3d541b58c0a06d23d6c6030f591ea630187a88f63180c3d845358c0214d2299c6010a6514b6300852c8a631804298484d90ae2132446c8991119220e44c8882901b226440647e7917e1f9a433c8a710cd1fde45387f69043229c4104885916a2212093c8b5024d224e45a88b2906f22d441b4887918a221a432c8c510c920d646288348d9f233c367488b919e222a422c8cf10891b3e45486ce8c2722743094891913e184a2e7c8950b9d223e44885ce911b224c2e7488b911a173a443c88f0b9d168e44385a29113222c2d14885910a168a441c8890b451fe644185a2824f1fe409345878bf6161a827c16503791ebe30187ae9db71c7476d408983c60222796c1df1e593c760ef8f1c9e170784785489b83c6226a15ec65f05791b360f086cc83e707740f944a18912128236dc5730db504c62ba81308423077c108421383be084a107c1df041d08360ef820c8417077c10545898ade16222c6c56f0b1913e624684f889471224251504d812a3b5a252c489094912e624584b884cf0784133431d83c60c7218fc1e3063d0c6e0f1831a862f078c18b431983c60c620f2c1e303c9412e0b48188a093058c0c144b3896616c2823c0d7208b066422281bea0873f343a15041805201fa81fc44f1fc540f6310867a9e9b1cb47a6503b8eca400281cc5af030940de36e8752a06b06140c585af00ae1d4c33384d0a0670d041a48e12a06306140c481431fb540be26c85b09ed71bcc7b548598ba6182a3f8c7f110b140b603c902b82ca0622434c89910d13dae2b485f307d23daa814c87d11913d862568ef509923d84432502782d2061a7b5c785027e3daa812cf63098d408e2de86e91fce40867ee87448197032c06880209fcf16f42f98fe6a03f17dc2af860aa03b0e7c38e8742a0371f943064fc38e361f343ad85f307d21bac7fd8784918722c439f48778e361f343ad85b50dd21d0c45888c510ee230c7e14f9d82963d2a784cf0908e11da63b487670c61217e45a885e901f215c40748cd919a0b647ce50198e8e22bc4678603119a1eaa7abc7630c06)) (q (ReplayFast.packedGroup 6 0x48947de84890c5a186c302873d0f961f74271851f1da6266c4d78997132626cc4db855109de12b438d85ef0b721d6c29686b9128e484c38689a50ad21ba424890e70af625ac43a8433110206c476652138bea489c909521d8bea3e52769c48d0c52122c311855d243a151a28fc489091a17dc2b1851e89c7122424586230c36159427184e500f619ea39ed1ad0c1e456430d86230cf218b43868489135e265c4c989b3134a1244374873d1da548be17b922d87ee12128efd2130fc63dcc006801f0c46186c8ef922322b219f417c8077217e12140c4815506be400a8efc7e324263dcc7de862d0c361d543ab85af0e2a06140c4835f23be488a915c7e31f5d1f6e39187db0ea948a621d8482a44f1224316861b0b123e540a5870ea44b186c7de86290d5e3e94911c1c711dd48863bb85e4a43f06042d849778ec61d6c4bb521d81b61b1c2a2521ba366377c1928dc4a4331b1c2a65217936e485635c8946a427071448344b7896e06221e2c3c50bc9484640781aaa39b4734142520f8ae2122c755c72f1d5548363b585e4a41715c424587271d5705a42d84e9582e20e2a712c1e705e609526a0ceab1c4a0c9474a4d3b85e607ca346d1d90d5e1a343e042199a7608649058e19046a3502905c2191c0d426e1f8825b050a0d5c1e44f798bea16223c5c7cf1ef119ce223909a8cdf19bc33947838f0617043c551338f961212807c5bd2266403a904c45903fa0e22903ca2f08322892902c1e303c20f42901c659041947fe12291fea40310cc23d510d84ba4432352c6390d4947fe32c8047042147f63418258a3f70d541e851f98cbe0832349c1410d2547de026820aa3eb00ac04151f3808e083a8f8c047041547be02391ed8cb2083a8f5c6b9173947a6179847aa2ab0bdc23d46878d0e1a248aa8788a3cf100423d51e585d211ea3a6c74d0e19194620a840f08122c82020c041055619428f1cb7116ee108457646518ca207ea8f0c9cd038a2782412c65f1e391a1619c833d1c410b860c0914e811b0234342829505c2209412c4dd3a3c2374c1a18e08a3c30cb41958dc09fa70e4c7e951678872459a8efc7e30c22046424251dd8d721eb2163c5af0f821f0c32f82c706fe084a8edc6d5063506e60dc8482a34f00a408591a6a3b31a2c35751c5808a06048e251d78bfa1bfc7ca506b8f9a41aa287c5b30a1d475631d86430e9d474e095809b0041474602691988e8b1c743368744a39f01ac0a48182a39b099c04b828c89bf00bc31f84df0949472e0fb84251c75472617486c6a36f0ba42404d438432386470082231a81086610c8217045e352210ccd59043238f269dcd3b045a088411c8d389a7734ec119821b1a8534ee8db8d3aa38f280c0558be4a38b00ac04251c386d204b418f51c1800e005c0a851bf800a00440a851bd833e17928ddc013002a1ca28dcc5590c1146de1138dfaa36b005c0aa51b3a36646d470783411b7d46d619f833d1bad46ce7458dd3069238228d8c6ef204146be018815490af197c42b51ad8bea18328d5c6550e65416e38d905a81bf038c06f8020a35300d48d3c0930171469604b80b8a34700dc01d8588a343188c31486c8a33f1874005862f029e1c3c7cb519d8ca619e48cdc6170d914666109872d0cbe1f228cbc1d703b60dca2e2c81510e2204c30280bf095a22142e2852ea32717d48c886d503ca464a8cac6430e1d463e7ca918f1f2d464e38786490b1146467cb8f95025a463e01c814ea31b17542eb83cea317096c1425189800a02e28c3cf3904254616212907aa30700c401a8588a0f71ae425684ef20f61ec2065c16b01963be60b581c1037e05bc77c40d38e521f1a066c0cd01a600828c0c06d00c600828bfc75f0f091f1604980e88d7b1f0c35e87c4a2fb186418c44e7833206fa25bc5ad09cd035625b80d50a8d44de7ab8843226d05ae0ca816b037941860ca9060a2f7064c1ef875f1db945e621781bea2ef05ac7d651758e860e143c55173a00a04fc1ee82ff0699211e80a88471ead45c601480b8a2df13bc298516d827e379a8b5c25b079145a636c831aa0db05bc836516781ae06fa307c5f70c1d3f5663886f318053b7617f84191faa3b728b1c7dd22c5459621c80d70381458e7df860ca1d343a43a351618aba2d5a8afc56509d145768af8a509f7f175c2ea843d1f7e45728afc7cd149d457621e87c2a2b71ac43e04fcb8c023f2a811c71d204545662b28610a04316d4810857e8c1f158c3074edd82be3b72420c841095a220a82ec4ad20b9455e27c85e4a133031c84c81b48a1f17a4248850e9dbb106476e5155911a2322077c0ef0aba039a8a9c71d227120e62bf834d90720d327b4c8391ed1454638e871b18e53fee3758ffaa29f04a40ba4fcd9f9a10a420f8b209f9b2c042108bba8f47160420d8427160516062118417084a2ce225ec569097a21d443f8ef711021e8c458817f09861d1225fc7af1f9a1d1a25ec5690b7e160425f817f0ff61e8c44088bb097912fe25f84c5110222bc3a244d589aa16c232bc6570caa16c28a6c0d90375452e38d871d14494526248857ca28f40a47a051458dde28528a1c6eb20871d6c82187aaa2831c6c38e8aaca27f1244879513d885a096c1e7513b85e60a32421c84311b144e62da86e90bd642a241cc87d107144de20d8edc9ed30f7c7b451358dde) (ReplayFast.packedGroup 6 0x48a98bc5f70ab2182a98ac5651e2d127624e921ca51f158c94752f38e5e05a486a85390b613cae2c48f2b1f2d17264328f6d0b924bcc3c145c98bde1e1c2e48508a6272b548648acaa623096c14350978b2e425a987cf1b0b614c3628384c6a617096c8c6530987360e9c1d88a94a5ff101c2068bfca5c3306c1d58b8e86134b8497f4125824a0c22983c49125fd4c16628839f171d4c0e6288c1b193e1c74740530198a20e5460d52ff8b6a17a42bd52c390ea21ec7bf886725861eaa97ec72f0886435297dc4ef095a1544063852ea5f31c748ba50f18b6a43c2968c71b032610843b192b7247223444698fd111261cfc19d83290771446634d84f8a12f224c84b4781a5a21e0461d44b18962156c27250b1875a0e845ff47a1a43a43fc3d04eb98ab612c488c8eb88e93224c42f87492162131a97bc49119194bd67af857aa5e7123c36e921ca5e3157478b52ef827621e2976c117021a0b4a975c7e523594ba63ad875f18f91d0e38e839b0e8518ee31d8678a5cf13bc7b152e586d2190c91952e38dd21e12970c87110f54b7e277886b1116166482952dd8c3a18bc38752db84ce0a1a96cc03324e5438630a90e0a5af3a8c1a18e1a9ba7374c7098e850662376a96ac84d1fd54b4e30d862d0e1d4b463c086ef19f14b3e79c8210a523185494852cd8c4618b43998716a44318b4314848d24414b2e30d86230cf14b2632b86789e5b09347968254a433188c2458629091a4862963c05d0aae19b47b252a18ec64a82962c61d0c4a077c0ee8679049d42a62da90a8a587172428552c18572093a85bc38b07061cac18e403b807642da95fc69104cd4af627784ad2577221444752b9875a0e8460252b78e361d8c2109018a56b00dc0f943bf89c219fa0ecc1d903b60efa785c2bf1e15470e8e18364a567024c07352b18c2e18643bb52af825a0c72034d0b300d20952956c8ab24394aae368870f0c2a1cca954c20b041a014479c52a79146206c7bc52a5841e01441c34ecf89ba3b542524dbd8146099a0ffcecf036636f2031c06303fd4a8e0ee81e105054a867bf9238a53f079c14146ab84aa093432c86aaa53b1f7430652658fba499294dc1e722753fa62da8fe8a53304b41c345378a6e1792323c64703e54a5e1798484a52b1a4435752938c7619e4948c61f0d5d48061749200a51f157427c528d8c2e189c387528ba4f64652903c6d30eee185c86d4a19a40e10842138a189d9b1d6c766528995be124456652878fba10dc79952858e3a1c6c5c252838c2e189c38652638e3a498a324c383071605b418e40358c9200d42545271a4f649c2940c75f0eb6325293fc72f0f8d3b36766906aa4fb1b5492e527b8c32189c35750ed8c0a43b293cc6b9018245ba93bc3951ff5431e1d68ffaa0e31d8c8388f56819f033c863527584c20f3a939c64b03e5450e38d9142a237446c46352718c861c32937c7650f3d49b612d82d281b7036c2a444698cda17a42488468a4d710c477750b3a1660952934c7111bbd499e71281e7216742cc0405265886211fa82dc42120b5443616a910d05a5498e38d8c6ea4c3308c8bd8c7ea1af1c7486b525f808e020a27fcf6d1dee17bc2da86e90af613fc7b1525d8c961c3a3c0c6e90dd630d227fc4ff0f0107b603a81ed0499456e099913ca19f433c1d083ad1801433e54d8395154d412676a81829fef0e143a04fcd881a101c62646518ca23f3459c4fc787ca1bac3c24f6f800a001c0734eb98ab63dba75bc71922b517062e090ce9d033fdc1ca8c509cff1f5c7e34e738e3a1c6c62b4dcf9b9e1bac3748c189b9f307c3778cb69b9b079c1264717891615c42d84579815e02cc010446d82864122234c5b50e2d04c618781630261118e0f181df0711117e234846308be39d473e85791b9911a623684691d02373c2bc8e7e88db378c75c85791d79119675b846508c211b47394eb79d6e39ac2348e9a9d6f118c22f8e689d673adc6f085791d653f362038fcca4b713a4272863f0951496602180290105495e4688fd107713d8e2b485e9110d1fae2dc85ef09221ba4370cf63098d06be38d886b035e490a309c14b217d0c2637686e106121fac30947418e8216543a452558f5e3f248b747178e2e1d22876c19321d9494e0b490ba923f0da41b186d5063d247648e891f004149460b3806703053fde2dc85e909221bbc7fb524f888a3b7a926c1bf2497175c30641af835e14ba924c55b0c15491e2f78491246d49160b8844b03813c1e78384c6a487180c7bf88810b8e48e2920c55d0c1544f62f49148a04b18940ef81e10c561b141674fcd880610245954745873e1d1276ec1931db915062e985409ecb16cc7b247a38b664092342c3410d091b3e7e687a50f4515b61f6913c824f15b4093456b8ad61b3a91dc7d124751e2e3ad878aa37317dc8dc42c780a20b1a170c04505c148fe3f18fb2a15f05c485750a38b6e428a91ec1651f5941f62fc907ca4771d8c20492398e361eaa91bc6e91fef3fdc2bd52358bca150604f85409fc31cbc7f044d38092134c25c523386d20d8c36a870ca46306643b585ff0bc948960cc81baa44705940c48f831fb5484e2b8848b0e4616c28efc7e1235925568ef89550dd225828efc6ef0dd626a2873c0770cf921e637988790afd3b364688f6d0f011cf6468851f9eda3d020d8d22323be))) (q (q (ReplayFast.packedGroup 6 0x404a95ac19302be10640da4f0b86c24ad215fc2bf051a3c2c14142bf806e191c0f982890c2e027415f8266a3a3001c074510fa46a443a8ccd19923a205bc0e14e8ba6ee383c74983371d154dde9bb8e21064a3a8a9bbc3230656386a9bac7dd235934ee0168d3a9c07380c70c82211bf937066e083351c354dce79c90f4a6e31d942fc87d70f394dbe22e93091db14db6174928987da11ea569d28915a54dae095814ea0cf05948339366905711743e881248b331c741cf882a8a5316642948886a6d3036492085d30bae151c2d681ba8a6b1ebc7e48534a6cf05940e046cd8ee21f021e1c3c30d994d963108212a6c7376c6ef83451b814d860b4904b1e961c9c80b8fb31e52092c8f783889fff3ffc9afc19524454d763ec860ca6b716cc7b553598b2a3d6a9aac383254b0e1c3989258948b29141b35259831211ec0238243041d44f63ee847e917f0e0c310872b25491cfe0b4872708c51c0e38188be8ca31cfc32847458b721d122a0c5e10a8136f62d9913c8d37042c92c46878d3636f225ec5bb09791a0e3418686a33f00748cf4fb58b723ed22e2c5550b8941ee2a8907aa30b1c7c8c250fd8b6643f2268c5b309a13d862a88f609eef13ac7bb52e186ae4ade36a8714874b0e941c98c54a4b7111c86a52478c961c528adc2890c8e0a0a89bc75b0f0d445e2ba85730635229e1ce88a680c70bbc03150b1980e10a45d646b7a1622a641ca8aa48187030c35b8002a22b10a483550ef8ae2445a740c5dd119d291688a8362893f127c2c4497d818e29123d0c72f086e1f1a092cfa50249130617780cd023506be877857e824b072465487a1035e072426091371f7239cc0928e811965049626085f921ee182c2ae81c9226e3ee473987a10b7206bc6598cbf18a226044be8caf084e057c256812524862e3c43a915b217d44de3d081af21ee072426085f90c16494c2a7855d19662e3c6578f4b21af19b425687a382661e8a3d0c1c9098217e49aa41af839232a49ac92470982072487b925b1f723c5c2a7855d035e3ee465f85b9097631440af90d7226e1b7463b921d11461dac01c83f50f4106be4578cbf18a232bc21384ef035d491e0e48ca9098243dc9ac92530392162c9ad8f170a9e15749ae88af10d6491c65f518b85d6462a3d0c5fd0f41491e2dc8b8f25c232bc33692b7095a13bc864852f18ee1ac435c80bb17aa0bac923535d8982072487b925b24a64d642dc935d0e361d1c5c7535da6b6072465f535b9f7213029acc4c1039217f49aacf05193d496e2c58c1a8e8f19b41d587469dcb3b940da44e5831606242d6925b00721392092c39f02494d4e0538782a64f1ab405a83fd268d4c66005801d029d4c0e0e28ac2882315e408d440d881a1042828c25320a2093240dc58910363e5a936c1332071491e21f926c835f16e425681aea0331c6c80c4131828204c2878c09f023500f60a4803c9f9b078c0ef838c9abf0bac08d47838236048c05d854f0a5d1cfe20a8fcc8b931c24451456186164c9a09ec13d000513ae0f181e1079113362b093188983072465e8fa50981130e0d387828983072465485c9039218142f790f7099a4d642b486e90b6a13ac9aa849118a24c0c2bd815f0e3a21d492390f111024c1425684c3098201dc99d8caf094615746af44eb8dd217bc62880790aca16d42b4860502be1c74275873f0cce4d4a9aac1c9193d133687b85ef039205a492993550b724d643748491171e15ec336887b0312218402b84cca6b317249abc1c919654d5687b81c902d23f7c64f473f80f21cfc3338fdf0b5a457a266c5b921e2167c266530d895a154426444cf90c2133a8e7c4cf10b621ac7bf852f036641aa87bc1c503922b0a2e4c1c919523c5c2b281c90b9216e464f45c98392071439a92eb15863c5c2b2855d26aa17bc2e490f7193e18146578c1b18a212b41f490d702be1c7445788b111023db42e38784a1ef3c5c2b288098bea052c87b92a68b93063c78b85650a9e3e740b492530e5e3c048e784ab254e04cc64f85ef0bea306c5c792e107d219b48a48749116222dc40485c910c24c340d553558dba1bac4518ac30296306a9a9d0f1115e123c44084ab09c94d4605381aaa69f11b4010482b82be108c415534d8c8a190c7ca534b8dd6435a9a4c03102a14d1e0f382f505194d162bc8282a68719b45c7534182be220298fc15f03694bbe46988930e7d45261d5931e85a741ac7c08fe884cb099416948798bd621e2892c5eb25dd43a61ea847a8b3b16740da4761a24a2342257c2f908f504962f485b50ad2057c38e86050cda11a464192b721d222bc45884af10763dfc77b8371247245243b08124a25716d4895533f80d6062a97bc56500f2496c2d68fdea1873b3c0c54f8d8b72491a643c5eb0dd21d0c1c28f8c990716e4861419b99064bdc6434131833604c299ec07705ea062412a824d02ce44a299dc0712673051c0c553378ac63c5a99acbeb017e2812999c0610af2047a998c6e91f1948269048386a65f19a4001530b87e24c2a208c41117754cb6446884aa65709841e8532985ae0482993c43f264b0fc48b5430989220c24864449ba30602e201ec49b1daa460c8d1803ca1931544864532383fa1cbc226838a9e073c0c4e753218bee406a7f4c5eb1fd14c7e3368740a63b17ac7c6531b998e19b45cc5319816a) (ReplayFast.packedGroup 6 0x31ac2548c5903663fbc63386e9260e06a48a34fef8366029c6358c51095231642dc82f71f4a317c7de8c6d0be60c246378f1710121574600938b18c63f0c37583ab1e8213bc2568b7f118201dc4358782836731ac62884a918b216e417b8fa518be0c246378fbd18da1d6c9f4860303663c5c6338f6b09fe300446883f723ce48e20d9cc51095231646358fa518be3ef463685f327d20c24637854f0aba318c89f8c670366123c7bc921d0266052c36e938b1e823d867f781aa836731442548c590aba318c2568fa518be13bc2a78c6b0b720bdc1848c6f1f7a31b43ad85f31dea3d84431805710d63dfc3c1852f2472043420081b326ce2c9289fc5b90dd244fa0c3c2f1090501c60388186a7d3063c0c8926b964a48f46234309861249ac8b18c50a7cf18f432b867ca73305949cc53e58ba216c2935d26b27c3074450f526b861205947dd8c4703223ee4636875f27c218442a7926aa7c33e9462f830926d2318c277860102ca3e0c7dd8c4703223ee463685f312d225ac3e587d918d64f848188c66a7c31d7c2b486e9111a232498e526b9f4a317c9b48c6309de18040b2860d235a45642eb8c6718b206ec7b184ad017621b42974309964a0c240e48c5086132c947de87dd18da46b4306861118ce17dc62f93e5180204fc37993e1188e3d549358c6b0d62071c50f91590aba31641848c62a7c315a42f987dd038e287c8ac855d18b2318c9f08dbca7cb1f7459281c7245e287a9f1c6dd0dd23ff463353e189de43b443a474f8c7e1d3a9efc6150ca61c543a753dd883e1ae43b187b0a353145c8d453db8a7a1b2a20ed3db083a107c57e53db95e610a45c6538382ca4e0a785c64b1e154f662d884d903113d4e3918f52a7af078c0ef83828f9306643b88449079d12fe20986b90fa21c6c25f41c388a203943e485df0bc615342d681c2a7ab1bbc8544fd98bd61ba47ec52b78e4e405c3a8863d256d4f4e03e8188a7a3058c0a081849ecb40e485a813300ae3d9281ac4910b6623444698ef710be36f40999034a79f1bbc1d690a8a7630c2c21593b107914f3604a80b8a797004c00c80e8962f2c0458b53c983c607841e9509782ca06ea2e2c5c5036941d60e489dc9faf2fcc16e8a4c8b871d7c37583e5074e0bfc38e8fd70b863f1c7fd88c10b2e41d27ebc71d07723f5c84b8848a78f2c6459982ff16494f163798e0ea787072457c49658392278a4a9c953130e0e544b24ce18de633828a2cb0116352c5e58b8b1c9efb0e9c1c78a209607027c0744b0196022da43798b5e96031bac3778b60880f101c5818b21080a2c02581c40308162c0a697c0f701ea34ba58bc6e9162d231639785b0881b059c4624407880e1032525ca4b1efa29226e7cdcf198232d43798c1c9acb135c02484b89a6b077c0f082d0978f34d40808d648f031e0467f8c390de633da5decbc7160a10645de4f7d8dd2451229bc1b70a6d11062208f7ca78319ec39385b0a6c71ba482c90291fd1388e7528e23042e393a837c1650312488c087906ea5af08bc1118dfe913b4d8c44e92d69c133a8c19a8dda868b0d14704432f865e3a2a9dfd3bf06520cfc70553bf9c260ccc7425275804222b493a53bd8aae134624884d0a7771d5431e87eca7731c8c0b287d90c1a17442ea85d70b6242f478d81baa11b059491247a98d72030484687a8a76f1c9c1c353b582d20e1a23ec3eb085a11f29d9c73d22294ec61b2826908f50abe1f5842b06160f2481982af08f54ebe7a5904b275b00ac0aa53ab8c2a196438a8752a13312b484c53a982d21c9c91f87e31e961834308875520963ca42e884d50c7a195c1c482450cf922fe38a86d5117d495e7a892869d5b0bfc92b8f569ce31d7c1f08191077139ae7358ead08e639c2756cead1cd711d423c8e6a9de706647795001a002178c8574ef3888a3bca91ad2350f914e9e144835b050d4e0e9c19366a74b05c4397844f215e40fc9b38f3d0bba182c2d8853b20153dee3938f7aa64b014c10752d584ae0a1a710c6210e2921363af884d0f09383e3af82ff07be4b52033c16700ce06226ebc76b07ea1e7a414c5f5103f3b5495347c7816202dc01043498e461f1a1a3cf25042201442d84343885a4c92196c00f000e020a0fdc32d03f60d0c1a2832b1bad0cb61a4832d1c420cd4705432d865a0d1c70743499b7e370c1978dc4868707ec6ea83331bcd07ee1a4834306623a4a03fc00f000e01fa000c81f105207ec0008258a7471f3c89b53a18aca18229cfc8751b794e760998f4a82af055c0d5539b82ca06249ccd223022206540dd53978c420c729b4c55d26d14e560b380d1037543660c290d903154e4e0c58ecf1e2d37666ec833d06623a326eccde1064a37629c8c35903c90b7e50182df17a94e3e008801701d14946002801102aa49429b6d21110fd4afe95f828ca2db04ac0cf5021885a4db2254c07905ee12a42b28122895301e40c4816702c612a42718578899b1bcc8b644b78e3a4082254d31500f20bdc266861d0c4a002c9c684a900f219ec25b538d83ba077c126538b87d230029c4c09d04cd4e1e12a824f008e084a9c2c71b0e3a301a9c1c1bd23a706240c280430056474a9c0c02d0c8207ca9bfc5750ade05529becb790cda308a9bdc62d001a0c740aa9039070d4de60b28043031141260a49048a6ef1b5418c501382ca)) (q (ReplayFast.packedGroup 6 0x4fce431850ca7e313843ab44e5a62a407c2b2807909c94fbe0de81bb01ae11529a9c7e326a61fb297cc5b50dd24be29d8c3eb27614fb698693eb80ae171282fc5ed0b76417c3f353e98eb6415638f842520f5202e0b8872720a91556402880b108a3dfc3fb83bb0f620a5408440bf817e15529cfc4ef11164e7a93fc44f24fd4f8e3e58610a7c3220443a9306a77b128c840818aa7770e8455353918aba18429c5c5f91fe94dce2fb935ca6bf156c308535b9e464dca370c5b30922154425686e0a6a718443ed860d0baa42f47a9843b1e9a1c8c9dd91ad1f7a45642ae867d0d920be485f8627090a0d7c38a52f5a02a04fc4248f5f1b7901063b1841b0e3e0f2c7e888d10f62212c40b8849107e0bfc0af92b5105e0ddc1c88040a3df09148f752d7885a120a888c5eb22214b0e36a93909c6b07dc1c891cb1bfa38d4239832b1c7149b60b38188a4d710cc8f948a78866120a3ccc15b114d1da62fe856f23ae1bfc70287570ea2122431f803926321c94390936b0c621da43cc52358c421cc418ec31d070d4276015909ca3cf024c76b51738dde0e548b9434da00a0f7409f834c9ed31bcc09d90a307263da2116ce3d045a38aa888c5b30afd351e96b8d4686931c8c1a491110f8546c62ea935ca23f38b46d5829d1cad128e01c84a2a0871c7482150a1839a2922839c1c71491410e09f85ed23611ff63fe817ea00f100c7c548338d7231aa3ccc8330f313fd63e5860c805f00bc87f4efba6be06ea371c0e11df515ae0b2933b27a606240c2856700ca050487d43038e3a1b8c181856a9f330b9c1414c6f8ab6447c8694c6b9fea36f2633c69f25a9318e85785e32141317e06b924498b31c9c80b8f270ea13146397838a8b8b12b427793531de915560af871f084e1712299c4ad0aaa14ca623c86d10de3bdc41f8bbfa00e15fa5bfc6b920e52c96374871b20851fce2228f3e8fcf04e42be40c98fce1fcc0644aa792d249ac7de8c5092d306cc55381cf18a22c9463589690366479c553496998da25a463381b3154e3f9c7af88c710ea3dfc37485f318de498c3e688991ff23d0462883b31f322dfa592cb250bee317c2eb85d503662a9c4b48c67027215a463685f30f5248d463786030eb649ac62887e322b2184462c855d1b7a318c43a84ef10d6222c86481910d72311c2b68bbea4d706cc0e78aa6a46b06cc55381390f521f6485e91590c221ac462c855d1b7a318c7fac87510d64322592cb251fea31aa592d23503662a9c4b48c67027231b47f393631dee311c0d98aa70b6e15a43d481cf038a3c146288b2518b24a749b48fad18de498c63181590c0612b43fc523583662a9c6368ff518d61f4c3e68c5118de479e8b181c5164925a64b490538f9646b24b4c5f51fea25a27e4cfc920a5459606b80cb2306479a7fac1b3154e073c7b38c5092d317d463687a903662a9c4b4896b18d63fd462f81cf038a46b478b931518a22c943ee854f0aba316417b8c6f24c6318c256875b09de14b435c8bbf22ce035c21c9165032a3be40b7857923cf3b5408d51e59f7611243b885af246a06fa7facfa50f513ed60cc85e49f330f54835840123d13d6e3838f9898030fdc8f24a1f80520204415c00f01711ea60d98aa7039a287a274c67709d1167e3f186108aaf1c8c3ec909e89ff3fd47cb43098bfa17920d9c30918ce06cc4b4896b1e2e07240e88b252736287a184c30918de155c636875b03661f3c2f984ff18020f8c7b586f30b2a07247ad8b250802102479f8c468aaf06cc9f08f49036631ac1848c6f12d225ac2fc860b10564e6c59244ff836625a44b584ff143e3ffc0e48b2489ff07440d9c1b3143e1ea462c926d0b3e182c2fb8c5f0aae13fa2cfc54f09fe317c2fb859f18d631447de8c6d27c60c246378c511f7a31b42cf8c6b0f9a06cc50f875b1f6a100491c88d11eda4164623923d23cd3ed60d98a1f12d225ac93544ff8f523164184859f18d6498c6378c511f7a31b43e681b3143e1d6c2f993e90c0613ec055926d1012319c37484ff09224c1c458885d25863ed420083f723d22dfa936c30918de31447de8c6d0b3e31ac3e681b3143e1d6c2f9896912d630049c586eb1e8223047bf926c8f53314480f8c5f061231bc7de8c6d0b3e31ac3e681b3143e1d6c9f4860312d225ac3d48f1718ce13fc468926da4721004935d38323cf071c59247a998a2407c62f83090b3e31ac9318c6f1f7a31b43e681b3143e1d6c4b4896b0a9e156c63184ef0f522efc0e38b2508724e0a2cfc1b3143e0c246378c511f7a31b43ad85f327d2180c7b987e318ce183430885690bee317c055859f18b2156c63184ef0b9e203c7f781330356071c1f0926a9fdf062c81c84e10ea9167e0d98a1f18a21f8c30685f718be02ac308854f1ee6319c7de8c6d0be64fa41848c6f0b6612447f78f650dba15ec43d886107ee11fc94b840116fe017489f84c90b3e4b0a7b2c7570ea2199c7b2513f892216cc05585f30af6143c9de887f0efe199c407875524da06aa7f7c5f318024e2c379813f26da15ea0d9c30918de31447de8c6d0eb617cc9f486031f4a317c0d987cb235a18448ac8c670aba31642b48c630b66124491784ef1802223c37992f483670c246378c511f7a31b43ad81b31ee61f8c633922f22b230049ad8c5883673e9462f8c511f7a31b42f9830918de) (ReplayFast.packedGroup 6 0x223c4db419f8916266c483819f1f7a26ca0cfc3b5091215c400f801b0ef223fc4d2921d0bea4dd436e89b72442416438d819f11823dfc9ee8f57128e2a9c0e68c5f11dd223e8b187dd0c1a17dc4474db3887a413a48ec5d71f7e24726d7d163123b3e1c48e4da5932619b44974c87934a1ba44d949ab89c623ba297c3852661122e0d9848b09c614ba1c2c3852255250e0e88a488a5f250c4c1448b8366260c245852e93231224006801f1ef24874384814e891715c42458993135e16e44b38fb91d562fa44d98aa7134a1f4c6434967839e241a297c1b31306266c4c99189136e26bc0e7890724762354438871b08121d8c2568165259a259c4cb84ef0aa241ec2978947017649124b3cfa512870744477491d82ca4b32489c0d7212d24461cf890f8dd244ac1c290589203230c47248ff82724d8a461c1cd11fd0cce3c28f6d11850cc619891b306520ccc6e048e79b5e36cc1b68da48b9f10ec8db43459d16173c1a293be8b9f3a2c19d93be836706cc2e7898291bf3fbc308488f836224422e7c5cf0fc6184430685d7111e06c448d488f803600548278165205610e40dd811101d1173e0d9899b238e260c3f1903511ce241c2e789130b3e458c7de8bdf0a9e44fc4d58f6712ce175c0e68a4922b2459c4c891851285173e47385e90ad2266c8e381b31306241c27787e30c02003400f801b002a3ef430885cf123a064409c875f111e3d7c0e68dbd11be159448745cf933606cc4c188e7120e003481a801f02a23ef48b1913f0bd215a427784fb0c0218a430d81910b9e223c4078f5f0d5e26cc09c85e90b6e1f9c0c883e1214606ac2838de507ee2562473c1b31306239c915890091cf06cc4c191432456073447351c7836606c40e288fe836706cc8c4c1c9123543b62f78569092216cc876886310ea14243be857a8367073c4cd81b3120d43963798f70836743947a4913f241618041ec8191136e07448c484ef0be212244d981b31ee21e2c36e88d1243a3d8c4d2518991de450e7d28996a27f1d8c3af89bea1df17dc29250e582ca484a848c15b21ca3d5a81ac489001a007c7bc921d0e0e053a38bc7270e2d3fc63b58bfa9c371c1ca004bfb833243ba5f4c5f5244d2f961fb929a866346cc90d83270662386a124c24927012f7e39381710e2d2f763c886ae979f176c2d8493d838a2b9249cc1c714a91fe615a8f1c8f53192c970452988723ef45fa8939127a2f3c5ee8f17235a156c3e587f9085e10d421c843d0f522fdc9318ff1151e056c2de83a10a512f7649e8bcf087210f42008bf712762fba49cc93908722f7249ec939087224f42fb901f1ece2f7a49ec439127a2fcc7b98bee927b10e45f2893d17e52f962b48bcf087a10e43fc893917ee1d8c30185eb14062f745f98be50fc618442ad819107c2471c5f484ef111620140e681ab151e2fe60998f4e97731804277888b27e524e621c843d17ee2ee45e787f908722fe45018bfb17e61f3449c4bfb8f963d9c7a486110bee2fd42a7819117ca073454781651eca062436e8057227d2fe63fc84350f5210e449c84390ff2280c5e78f57177210045fc893b17e52fe64688f6d0fc63d9c30885f70a9e41645f281cd0dba40d45474bb9977210e45f74bb9979e1fe421c843d235a3dcc7de87cb2122281c5fc8bfb0b722ee40e68a92977310d421c843d178a1c740b2818502962ee42f99276a1232f3c8d687cb0ff210e45018ff1039a2a3a7f8c7f9086a1ea421c840102ca06140a5940b17652f3e217843917951ff62d987fd1b7925164a289ea978735345ddc0fd1a6d2c9604991890f89253e0aa800523a12526256849109de4c347f8852e928b0734539494186ba49ca49fc7cd228524ee3e6906b0dd2424249ac14b0309216e0a58f4e8ff324ec3bc8935086a10e421e93690ff225a40ad8bf717e62fa4301871f1ee61f8c5f791590c1e15a42db813917ba2f9482e8dbc8ff34da449d8779126a10bc21a8439087a25a42de840102b60e8438e8529235a1fe22d1c6010b4514a62f987cb08ea2f2c5fb86cb25022fa47ab83e10322180c46888d31d42347c29488848ff32fdc4bb8bee8b47154425685690bd212443fc88810b46219442d887127d924f67a48bf4927710e449ccfbd17e924d621c8a8f128a05940c28133126a3f7c4a0842f087210f47ff893b26d23e947de8939127d24d64a0857702ca251449a8185031201aca08801f02a924d64a0842f086a10e421e893517762f445e68baf0b6a0e547e18fbd179d24d64a08435087210f42008935178a2f045d6813f05a63ef45e14935928a24d421c8949127924d64a28439129e24d449e49778f9a2c924a7d1731281251621c8944928305947ef843d087210d40b2894f26d20624030893d0c4a18bc4a084b91e023dcc399494f92863dcc966493d82ca06148378165031242ec0c2842f281e4e647ff810b0c2211d415f49398bda15a43008939129e24f44bb8191273d45f68be81f2a82b175c7b354138cae1d4aa08d39b0b3d503e9cd906f202544a6126912904a950360b290baa81706443b183dd1d59502646a88712191501e01080e11f4d37860a98de0a79f04dc2f693cea80b085c736540388964e0aa00c14b0b194ffe9d78311276d4ff622893fb81ae4d9a7adc14b1eb513a62d584e8a7f31c1c45153f78fc6120a9fac0ab0355)))) (q (q (q (ReplayFast.packedGroup 6 0xac1088213056a0952011c38f1d0a076c09985850046121c74e436f9d0a0dbc71c4db18392022c3b88db116621dc43ac85d50c1a4d743e58b350b6a3daa6d8caa3071e1dc43b683190802022c1f2876508ba0ffc2f185d5037a05940a9935d0e2238247424aa3839210043b88b211b5a073c5514dad8bc6413a064c1c916c9022e6d681c90eca2d9201fc1cf14dd008e1c78e9b1b623a146ed840b0602053c01180310056362c6ab808b01e600fc0644dad8ee21d942f18e2b1b5a06f40b281cf157136b62ea8dac9c571dc43b685e3215e0c643b283e308ba0ffc2ea8e2b05fe18343db81bd02ca073c5554e2b8bc642bc3b285d5039e38ac5558e5d82ca183471fc7b7037938ae2ea84031d1e36b63db860c85570aac14f8dad27123972701c845109d380621f8f7a87b70e3c1ed8dfd85fe3a126fdc15320ed1d363af8191265a0eea2b9c5730ade1d326fac40b081e2fda6f8ccbf197a1f3465d4de589ba42025efc7d117bd3716972879106d1370611f91f29b4b046408a82869ab304643054d518ba218326a5cb33083e2c1a6a4c8ab1e163e52578c3af07362bc2363c6150c2e1b1a073c0150036039a670c5b31f9d31466808bdf8f9e33fa44ec643051514fe2d2853f0bc91a163e991388677227419d86851b860cfc6f3432f865e4efc7454bbd82d20e224d9ca13038e2c6a4d5c9ab187126be008801701cd26ae60d87d318750d162d58388865f0cbc1a2433b913a1a1419b833b1b8926a62fb85f923b10f161e383c492fb04b40a8474f8332441205ed335017a25f2250c4a121be1d3a47cc6e9260d101e2038bbc8b871f4c2e142cb8bd623e2116c2cb0459266e2f989aa8dc317a4370499782d231423f3c5b70fcd262e3ec8f5292e304348d449698f9a422a1e1c2c107851c0e90c817c8bb33b4c0be45418bb21502051c0a322311ace2fd870281871acc06147498b721d224aacd3522192426179926684134f5c1044907a4a64cf20d7c5b5035d240e22192f29203180496f4069800a01a247dc71b248523e62da92368e8f16e43a348f78b7a42b2447c7cd1d9920963e98fc68f7b17a483c462d8bd6444a314c21300a23c8a311c659048a49ac8ff461b8e4a19643aa449f88aa14a422d42c985922092116c7bd27b5089e70c82271bf908a60e68a4c844317ec24f421f9f5e159a10ec21d043e3b9c11b82351a91087e10e8d451c5608e471e421d843a08a410f82211ab108a610e8d4b044e39b210ec21d044a088c6a8421584520854701821d044a381a114c61b045a08a41188e308c3737f46fd82371c01085610a821b280916362f285a9037915c63758ce089c727cc0e68a82895f05c485b448d8c3240f20e1c6c303850fbe0aa802102ce40c20cfcff5024905f60be819f0ae106ce0f38f0e836316d42b48601095a4f820cfc1b102fb067c4ba891b1eba223c48d89710332123439a801b002a05f40d99163085e45e407483ef095e24240e688f6895f26dc4b489a5120e0e8443b43ef891248744c5858c836705f40d98971120105f60d9899b111e246c4b889970b5e0664246873509c6411c8d08f9b242e260c0cc8735001a18b400f861b085e25543868151095e0fbc0be8eb511f60e5447c417d87de3ad40be8df4895f1cd496583eb095e36946f881a71d8d06ce44789711352246c0cc848d036626bc22e87350fca1224006862d003e186c8d6815112061c3475941b39236265c2d781990c52188c22490d503661b224d7c7d30fa226fa4cbc91b1f76265a4d4c3b1073623ea4cbc88f0e6a4b32481c1cf120525c648d888f0e6a05944cb8971123638bc4cbc19f12e9264e38e815b110116267ca83610b112556217896b132616321f7c62d003e0c6c4aa876b07de0f324c9c3eb22a9262e1f58489132616241ac898b0791264e8c6898b856611ea2c6c489001a007c0a792d30b1925c67ae92cc92d717f47f849678d72104c3d748dd91ba3e6a497d09f11bb16bc7dd43858dd21f4c38d83851131068e864886d10ca17c42778601092231ac7b181a30a15223e44788dd123523861f38f7091bb06c42b8c1c91305123624685710bf24832461c5eb07ca4392447c8c3125e07440cf88e1111e073c46e48c3925e23bc461819f12ea48f40e68906918723940cf8971111e230a497c9af125e067c4b3896b131e155c4b8496ba2c626da4b3cfa5033e266c31486230f4a1b144cb8967208e25d24b3c96b242a251c4b3897492d7153c4b549679e922f7c4b3856512d7167c4c1496792d612242128993230a1d643ad8bfb131617d421789a909223b2a497c9af033e266c314862313661e943628bdf12ea411c90a896b128e259ca068dc1072e24ba6e0c0150c462f7c109940d1b8224ba4d9c19f136e25d44d989ae9b8307dc71f49b3a08e26ca42ec85d261906ce12d84470ee212343168571003e179498581b28ce71c8c3394c8785e24b5a4d9c72323423e6a4d5c3e7274524760cc9178911f006c00a908d0fe603a20d9c31b07a5067e0d9819f135d122e27790ec833f122c0d9899b033e223c4838fbd13661f344db9163038a246a447c7cb1f7a46b430686110bee24742a789b3134a265c48d84ef038e43b44d58992833f122c0d9899b0c0206440cf8fbd13662fa43af85f3134a321c2b4936320b204cc4608f4b1efe222c55384ef1eae) (ReplayFast.packedGroup 6 0x1dc41e94639a6b60e22013c639004e1fc43534d1f82ca489491884f526f203a268ec3e307b2303268dc15312fa0d925c0c5a7221d2df61d18a8585b211c23a7d21d1f62228a24ac4490e9d009e31c8027092929ee04e80e887330e6453d8f1315090e661cc8b7d07422e421ccc3991e262e022ffc5ff0a4530662fc9248982f1904123867c914b16c402588a4982b1c2c7cb40db8aba036a609cb63038a2b825ffd18f02a5126690e849d0932159a597cadb038a2d72560c7dd2451034e3b6876f0d82034a506c1c7139d26ae0e28b62932739ac71383251d2d1ece1ca8ea28f431ecc58c431d9632071454d41738eda1dc439786490f42197c107801102e60c72465d1630045227620b83ca8fdf192c9c347bf814e4b523d9c1c5038e271a2f1c1cd13b512960e689e4880f056485d43b79fee4162155c5d5253a008a151ce1d064e3842108c4ef265a0f2a011d1b10eca1dc41ff82ab04220f840c885f30046178c3ac85d505460edc60e8a99038a07342de8b13141a42bc9208f0517fe305c609871d02b60e8430084ad1a3e264c95d887509de3f9c60a933718310ede15187650ee20ffc155821107c2008c3b685e30baa22743df83b7080e1b746e78f050fde48748d68f17266e00e425287b30aba382244ec2a3055608441f080230eda1d943b885d5255e1fba1dbc2a30eca1dc41ff82ab04220f84011876d0baa1efc1db87ef0f6e46b40a947bf85fe1efc742839515890ede15182ab04220f84011876d0eca1dc42f185d5080e1fbc0a983b723591fbe7958b2f0f6b04fc09b8ac0876f0a8c2ed815302661d943b883ff055608441f0876d0ede17543e582b5014e0edc7d28f0518aa1fbc13382eb051a4d3435745db800e421a203c36f215e2a940e68a1a86df47840e681c714c50a8e3b2877107fe0aac10883e1032217cc011876d0bc61d642ed85d5119626ac7958133255e46b43e587b50f661edc82782a3080e1bac7f682b51182029c1db884507760ef417f889d038e0dbc591489da76a286a3f7ce65113a1c3a1dbc2571a360edc3f78ebc9a373a4c3f7c70f24ba2272203cb43071b071c51c42a3a35a1f2c3058f2b255e04cc1f081911f4a3c142ae838d18aa1fbc68e8e8f1a363a4469283bd04ae0a8c2038d2725da360a693c257014e0bac1414d258be6212c422880d111a23040d587870a0632a23f7c7ef05fe04945914c55a4ba4ab21c6c16926b60e324d5c8cb0eca1dc41ff82ab04220f840118dcf0e22349c69283e1032217cc2f187590baa18343e587b722fe413c46088c9111621f44d58cb5168604fc2c181c7056a140451c8fa5195526ae8028b3f038e067c52448cb8046178c2ea8c1d0c1a1edc8278b13038e067c50647ef983a0bfc62942118ee2008c1088c768f7f0e4c6fe40018fde000209dc3ad02761bbc6ef43e587ca3eca1d2c3e520050aae2f183a51c5636cc1d28e2b02ca178c71f89ab00461d943b88c7b07ba0ffc1d28e2b02ca36c43b6876f0bb649fc18c8c5505fe3a446d687bf08a22f6415588cb1c6d36b67158dad074938ae2ea860d0eca008c71582110baa1f64660819f1cbb071c51d4e2b8eca175494e8b44960318fc31e8f94874b39746d887dd0f420e9471589ab0eca17549ae937502a61c4458083ad072631c2580c137038a2c046ef4e5d874a38ac0118765038a2d121d2ce2b1356008c3b2877122c60ffc63d83dd0eca1dc463d876d0bc642bc18c8c55074a37f2715cdb11356008c3b28ac71c56458c5374e2b8eca1dc455c83dd0eb217543ee87a115563b749ae8ae69c1318542ed85d5231e3e540088129093243d26d8c7b51ea12cbe38883ff1b9e379a4d5c7650046307c108c7dd1ea1022e00480828047008c10887650ee2303c1ec845d07fe1754597935d0eca178c8578c05187e0e6c3b88c0f080611744d5808a8423084401185e30baa072430687b7209e2c62108cdb10ee2008c1f3876508ba0ffc70487d32612022c1088403039e2a5a108c771004636c43b2845d07fe0f9c70487d326121cd404592ff0eda0c643b785e304222ff2704c5d526ba008c0e78a9c9b63178c8578b2f8046072458c48cb9e7218a2412c72321ba0f9631e8754811736c474d40238eca1dc422e83ff0116008c8d88b2f0ee21db42f190af06320f942ea88251cba117476c8e85039e2adc17f8aa8904b0f942f987590fa60e9c41288cb10aa11c416b84651b631edc7524b2f8046022c1f287650ee211741ff8b2f074e175430687b71d352cbe8d88aa383922d8a326c1f71c71121e7ed8182804707242f18023215e121c2c2c1cf14d5121e01187710eda121c9578f4a890f008c1b7c4011e890ad62f981911ec24162159c8a11f29008e200808b07ca1d943b8845d07fe1db418c8023200e2a9a108c40126de119474283b71cbe08440df82b3271108460e78a5e804717549ae802283b71f648d640239b622a8c1c781c90ee21db418c808b07ca1d9422e83ff0bb6175479580231f2a12240ed919f231e0dbc19781290c9a3ce473d41db8baa3e54244838f08020f943b8836f1d46077c37593831669008e2ea87650eda36c47958aa303921dc418c808b07ca11741ff85e30eb21b74870870f24ba18f40118b350be61f4c41288c711261d0c2dc8b2f1e0a07444ef40238802413c1c7840106de05ac0a78023000a)) (q (ReplayFast.packedGroup 6 0x1ae4212853493634dd478b855d0a9e46b43e5933723be4c545d785f5076a3c148ef9375235a1f2c78b8c930bb226c25fec61d25ba1d3a4d8cae31a0633544d888470b722a9c929939b174e2d9433692d0975f340c66a8ce519e61c6c3b18847095a13bc553852d0d722fd462f81c516c92c0e945934d0e9d1696217847a8a7f013c2d285e50a7e2c0a36ccbfd175d0c5e18d8317222e1b647da4647842a0874016864697ff078c0ee81fa97fb0f9c1ec8c0e97bb086c71c4baf98120f8460f4bad8da21cca5c9ce63053236a23cec76b07a117a62f48ce08ecf17f43b386fb0f391b6e30092e6852f0a5c71443098ade0c2218ac62f0e56008418a86da971b002c00e81548c47188c1c44b7ba6fe487a5b8c13f0bda4db48024b6f81361792559c13f026e2aca576c0e11df107f60b48f4303fa42dc1c5812d20712b7e0e68a1694e7106c2138b1093df04fc09b8ade93d727ac5d7841b175927ae20f842517f9275e09c8a96854737641518dc6932f001c8da4945886a120a3dec4ef0f7924a630a9062924f176c9b5915692030b6c5fa48bf8cb247cc825478d886e265a34ec18502c6247a324c425154d138e0b4903306164a921e7c72f02e20e2c164cc63059207021e6c14b03150d3679c91f2867f1b1c78f804b8d961b1c75c4015867e458c02582f705e60054271923d1f7a2e1c5d4869d174d005621a8fe327ae138c006d383002a00340be902b06330c64305433f85ee0bcc1a689f280970bdc17989f305e6012c1a64173a35a0552025c04b08ee0ba417b82f3235a05cc308860d02ca175c0c281bb0312253c01580430633156c041417385e60bdc271404b85ee0bcc18c804b02e62bbc79f8f2f14e905ce179804b05ee071c4f6404b8632012c23c87cb05d20bdc17981730fc649943f08ba5067e0d360e38af8867f275c4f589f713f217cc1f486eb27650cee3ad873d247105ce025847906320ba417b82f302d63cfc0cc8f5d02e60cfc134833b17fe17d40a9433f879245a41e741739eba066479f816b23b612541e483cd04d21e3419f8b9302e50cfe4a28a73039a2f7218cc04b05d20bdc1798b79067e0d3453f86490632412c1c18d3b0c2a370218cc7e30fc20c62324c41d031640e40168d3b22fa185430c91f30c91107601b92af0c3207ca1a6c2f305d2012c5bc833f03ba05ac257831705d20bdc179834d128a251c9c1434d88f20bdc179841d13e20d344f7441d883a22fc1a6c417069922fe49381cd270629da20ec929039a4e0c53c434d85fe0f74747433f85e60ba4025833f069a107425787dd171a360c5b7434d96e20d34257841d8fba36c21a6c7dd17190cfe025847905d20bcc0ba87e3174a0cfc0b584af062e0d345bd83951c2a0cac743434d87ba05d219fc47905e605d417b87e107d20cc65408afa82eb3a6c70f8173067e0cf475e8f291bc505ce74d8e1f064a3a3a025c2e905ee0bcc16b847f07da09cc1fd804b02ea12bc19881731b620d345d48901174d05ce0b98f32869b39ac7138993067e0cf47688f291bd50cc64f681c715dd05d65bc91ad0e2205d418cc34d174905d68d6816b17560c5c0a98330809711fc1fd82e905e605d40258b7282eb1c9c8d6923f07ca22fa025c2f305ee0ba423f83ed083a2e8c139804b0b5e1c8418c8aed235a18440ba84e291972bbc0e28a7482eb232c0c281890056055400880830ab61b2c0ba4aeda82a06f2025c2f305ee2bb40254b778ba24aa2576cbab09c5152e0c8884c80970bcc17b82e908fe0fb41fd841d174609cc8d686111ece17443aa87510c7a1c5431086270cfa472426a804b02c6138a025cba3062e232c025854b02eb2de48f58d40809718448d68f6f01d6156c5768155009643640ba4aed8c223d9c29d93e4919727e40e38afc883b2e8c4658b8d0e4e12bc20e81730f8512be0b58171038212bc91a8f1c91972dc44658b6f26c22512465c41b08322ddc57688cb1f5536c620e91e29b5b2bf40e28a889b07106c5bb4b8d971a107c20b8b84971b2dec2128b8c97bb27bc21289f89757492c8274ba38e460aac3e14b9387d22e9a540c1c713ed29fe5408a7f14b12a060e38a7f138529ce5398a77084a2a2253fc1c5039a275a498ca7f09222a02176c28d05061214321869117b907b617681ec846b24c411782351c0d24c6736822b1c3124ae0608b7e92031f345d2469d8f4a059481581850d3a00540be92cd26d2167c2ad91f48d3b05940c28133126a06441f085f30d3a24049c1893112561f349b149018be60f840c8869d02ca24d43bc8401120223045d287cd1e2a4162480cf7f20d62e9234ec165030a40ac3ad87a50b3e1f8c7b3854f0ba617542eb85f7209e06ec3f88439008604448fa84e10ab64f6c3aa875714f64f2c39286dd1f1e1a7434f878917322e7446086b912012bde1ca8fc28a8f3f44738434d96f20d345c58afb170645cc0af8395174620bc0e485f517564a745c9434d970e2a9c375917b072a0bfc1a68af720a645ec1ca86eb05fe0d3457b85f5032217cc1ef8847109a2bf4201929d15e915162a285470d6202ec77287b08daf0c649bb86d70ea1253e9c7894e9a4f494c03b90bb05f242fc0b381630f3e44a23eac5ef111d026e2ee916d0132026c08d479f806e4dd43ee815506b612123b2c7650faa1e7a692c16503051fc6294904e8d4f) (ReplayFast.packedGroup 6 0x26c2f284f9013243c21c0c435019509c6451831d028a0be478b855d26ea17d499b93150e9e185430b86c50c3a18647ca80391ee6093c33f85d923be15bc399834704322a9c5cc8ba9174e2e745ca875b20aa2dcc06682d102360b5405183c504e2470a18ec2f9266e4c543a786190c2a3dcc127867f04ca4dd42b7831d0e660d1c10e8b78863b0be42fa9337262a1d3c9a686190c2e18547ca88a300723dcc127867f046a099478b855d26ea477c2b7814f26d6249c0088f870eee0fb48c5820f0432232a17ccf170aba4dd42fa9337262a1d3c30a86170c3a18647ca88a30072093c11a85d923be3dcc8e2808509a63c0400780110e6613e4454918f0ade4ec495891bc849f17d49ba85d91e2e157499b8f73262a15bc17c92c5063a0e4c1c083a911461d3c0a286150c2e186458082552302093c9d89109269a133e1fb91cc849f0be412793870b420b840cb916687530e4c3858ecf0d550e0698a85f5266e0c741c98f7305f23c5c7bc921d06be1aac08a82ec86ff0dfc1c0935a872722ac2c4431da62a17d47b982f9046a3c5c2ae933723be15bc6d88593254e0ea41c99315266e17d413282f91ee6477c6d88593258a08d49ba85d911520c721c9d315266e17d417c8f7323be36c42c992a7046a4dd478b855d0ade0e4c12784cf0b4204a40a745a1a6b63ce439944cf8bea164c953856f0c32189c3a784c5a1b6249a1c9cf17262a4cdc2fa82f91ee6477c6d88593254e08d42ae856f07250ea612a83939156350462a4235a66e477c7b99315101236c41d493150bea4cdc4048d3b235a3c5c9ba85d91ee6477c5fe939b1b6209942ae854f0f9630f46148c2f16f230ec61c8b19184613bc256866d0eb616e46c18bb305e208d48e74265a6ea46b43e5933723be3dcc98a8321136236c41328cd71a021bac1f4839317520eac3368e9f076e12be1f68c9487270e4c98a8f7323be4cdc1908db107530be492990bb00ee0ea40b3825504a64d9462a4393936217d499b937504ca339c2f78f731a021bac78b855d19ea4c5466b84ad0b72477c1908db10a9e46b43e58ae5075a0e4c5d482f90b264a9c09984cf0b4212bc46088c9118e21ac40088690e9205fc26293ea895f4dd413291ad0f963c5c2a7931519ae157467a8f731a0226c43758ae507262ea499b8ce70bde0c847f584ae899f4dd413291ad0f963c5c2a7931519ae157467a8f731a0226c43758ae507262ea41d6933719ce17bc2dc83211ff612be6a48c94872716e4336914900be133c45b4265872609940a4933e84cb4c542fa933706420e4c7b98265235a1f2c78b854f0aba33c466984ad13621d6c9ba85d923be2ff49cd8b631b062fcc1d48d3b1b620bc45d2821519c613bc2b792a702860fbc066800f095e4714967935b08661c6429686b112a912be057811a87530bc498a8f7323be4cdc2fa8db117fa4dd42ec90bb00ee058c2c984c1015e2eba1c9cf730bea099498a91df266e0c846d88ae1095e0e4c1d48aa7174a0be42c992a726d63e1c4d544af9ee617d498a826519a62b8499b8ce31e2e157467889b10eb6477c1908db117fa4dd42ec83e9182612bc17c8593019614a421a9055154d164e8d190a4895f17d47b9933704ca4c546698f1723be0c845818d3b174a017c2578d57022a046414644afa62a17d499b8d3b1ee6477c6d88bfd26ea17648d6856f08f211d410a916525523d74257426593624c5478b855d04ca164c66585b9127e423c56a493fa4a62bdc553459393624c5499b91ad0f963c5c9ba85d91ee6477c1908bfd04ca36cc2f7871b0eb636c42a784ef127e164c2dc852d0d621ae46e38dd8927f26c498a8265127e12b457b8aa724a6423c565493fa62a4cdc8d687cb1e2e3dcc8ef8321136209946d984ef0bde0be438d86eb0eb636c42a7852d0d621ae46e3893f221610044588f6d21d21e126e3c2f9075a0e545539253151e10cc883811120ad36ce66385b91f860eb41ca8acf24a62a9a132c9b1262a3dcc8ef933706422ff49ba85d91e2e15748d682651b8e36cc6634dc7a62a46b478b93370aba4dd42ec8f7323be0c845fe89b104ca371c6d98cca9b8f26c42f79315235a3c5c99b855d26ea17647b991df06422ff413284ef1b8e3766375875b0c061f2c1f48fc3211e3d042c78acb119222349cd818f1691371e6e389b10bde4c548d68f17266e15749ba85d91ee6477c1908bfd04ca1c6c375875b0f9616e4336893f066610041ea91549b8f4c548d68f17266e15749ba85d91ee6477c1908bfd136209945ca8db38b723f0a132c71b0dd61d6c2a787cb075a0eac1ca8b99173a2a0c5ca8aa709de4e6c0b4904b206212b457c8119022214b46c1912d0d622dcc5c3843304c936c62fa90e316021d3a6c1c429018e2dfa4d8d1df1ee626c467f4d4985f23dcc8ef93371a9217d498a8b031e2e15742b783ed050a028c1e2847a9a933c5c2ae85f5262a15bc45591a318aa3de46a0d21d0c4e1b4c4934d3ba34635249398f96975f42ec85f816302920fba4d8d1df1e2e157467993751a0646b43e5854f262a335499b8ce50e3626c46498baf16ca07145718d3b0d7240845fa4d3b89de12b42dc871b0c064324296886f0b8e224c442874719c3056485d8ba6975f4cdc8ef8ce51e2e157467984ef262a335425693751a0646b43e58f5d208e24745538bf50176))) (q (q (ReplayFast.packedGroup 6 0xabc7a5904b005605549bf831107063ce41ef83ed24b10f7e810804085e3151c46840419f7a322c0c889a513420b8c020816509c6337c2f88cf907c21d7c8b1823519f62a9c20d871f05e21f2c36f860d0c222eac7a7902b1492175c2a785290266015c05581bb035602ec2aa42f1934a268411a8aa722c633ec0c881650be2211c7ab8c3511a23ffc4038185149204cc9fa40d580d64ce2020c8a91f7a0b8c41587a5127e138c66f8b5d19f24a04272804101aa167c9d482e58aba18ca06acbef16ba322c67c83e108421e9494089a5134224fc2f88cf70ab226ac1ef871b225a157446887810c163f447b682f707ee174c2eb83bb0f0e11ec06a82570d3e116c14486930af101066678c8b19f21e9494080f10c06337c2f8845d05e2268c3f1859f275212142ae8aa719da057c27783f7186a1b5c417901500820bfc1c8884b103a223441682e51a29268e67c83e108421e942f88cf70ab21c6c82d912d11a2234c3c08fd11eda224c1dd878704ae1a7c60083f708660a1455381e719062e82420c1e7120d20ae454882b108233ea4cfc15f213121061718b5d17de18142729353253a1f746938ccf19ee17443089257174219fc2dc92a90aba2a9c33681f70b3233b40af871d1a262102415c82b1153145c524482b99f60bc4560456d8bbe17842b647f1800a20aa171c7f115b6138c1718b2f11521f8c3e5819922ce458c2ec9369085e3b7c2d68f5d1f7a337c67c89a119f62fbc5538cf70eb6032c1d084250b7a18cc80c806f0cce457a454c42f1dbe247430881b9822606e21e2ccfb078a33b2171cfbd05c520c621c80e524990f1635c8bee85c70b8c597883115ba32348b183c5035a1f2c2718cdf11523d9c2eb90a11f0e31a48b18cfd26d245648b38cef19a241545f84831965e0b8c2718cdf15b6322c85086df8ebe458c2ac8f670bae3e1c3e5936922b2459c3198cfa85c72b6c59784e305c633e466f8a7d21421d6c7b385d71f0e1f8c9b4915922ce18ce5538ced199e41545f742e3965e26c467c8a7d2142458c9b48c8b01e21d6c30184e319be17c422e819107c2267c4d18cf7154e498c676908f201e056c1d08f571db6106c2778c350c66234446986df1fa23db4443883f07761e1c1ba86a10c9e0bdc1fb87e91a2e20c414882e294fb458c67d49b1965e458c2718cdf086a3f8c0e68a4926d2317c7828cf919f6322c4d5c75b19ee33b45f78ccf0e36255620f907a8d1b1c8c8ea868c927f063c0c88b30926300c44be492b83ce018c9a244e389c61f2c7d748a996c2458c2acc55919f117fe27685fe8ab333dc3e68cfa89c715642718931247a2d723f8ca49039a2b6a271cfa520e50abe15784e28ab3156464544e387d610ac2714559915217dc4988fa51f7a292430583c5203e26844d28cfb0a9e15646678ced095a071c5ae8165046a2a9c20d892b10d2474c3f8493195b63e9485048cf86ce0a240999350919710d423d48a98bee4a720c3c43b030d21a62949366901310d49eb823490031f8c24243d788060f5c17f880108e11efe34f87be9003380c1dc47d58e7e482c7ff46fd82d603840e04593986a26844d28ffe8b134e6408d4517838e2d72269c62b0041131603c90e6879721141e543dfa23a1c6c67b43c58ec61d7c67e43a99e964a649d74381887e0bb21a3c5dd26b50d16345828686870f8c1f38c3685f310ac176c1691ef64ffa162c0e502f9099628b828c84bf10840c9876307be3ab2127c1990892427c5c08eee846b412c454802b1e9506de4988a7c81370b1478e4009a62a17d499b824f001202561c98d3a80130bdc004405584363512004d3151ee617d499b91df013601540038ed52306046c00480850bea0fb41fb8b03251a0a1c15d8266801317d402a8ed52306002404d9315049e099499b91df010a46b423a937523be3dcc1f683f711360e0c17c408585060a349a6929480ab026c98a8f73266e477c95380550c3a078431592dd0d5e0d7c1424055a62a4cdc953809b1ee6093c11a937523be3c5c02a8095022a471404280491e022eb4955929106be0a3204ac055262a4cdc953809b1ee617d4127867f046a099478b855d26ea477c2b782f90dfa1c2c1af834308f60d1c10c825f23b21abc78c869105da02548b681b705a20d121a3d2a90b4210e4028914e84bf4c5499b92a701363dcc8ef937504ca093c02a82f906be11ec1a186fd0cfe15bc142825f255208641a2425fa66e3c5c2ae80a326ea477c2fa856f04be10e43bb8b6e868b093c78b855d26ea4cdc8ef9315093e2a9c5cc8ba9174e2e745ca928120a90d0e98a93370bea3c5c2ae8235049e026c02a83ed254e4b0c36e8f730cfe4dd48ef856f068611ec9548401085e086418e82850d3e36b45cc8ba70faa2e9218ec0a307890be633f856f21c24aac1a3821916f1015698a9337254e026c11a85f51e2e15748ef8f730ade0be402a928d098901569ba85d905f20c7498a9337254e026c78b855d0ade05141ac835f08f60dfc176810d015e15e4459834500a90c7698a9337254e026c7b9824f046a477c78b856f022a0214467872b0e1e0d7c17642f99e2e15749ba85f50c2e026c3858619262a4cdc953823523be15bc493877704e310ac944409b8bea4dd42ec8f170aba4cdc8ef93150ade228c7ca874f0072185c30e82f9063a09c49d892b10702) (ReplayFast.packedGroup 6 0x6442048a6b159e4da45af8ad5154e2d8636d88d10f15140e281899a96bf4da462f8ad51f4a2a3c5678a8da3ba147636d88d08a0b008c274c1cf15c90bb62488cd6855b112c7c2427b8ea23c9c3aa4279804617b42bb81c909d209e43938f5d02d23d2c92982ed1fbe04cc200843f16ca0f9c5b387cf12662c645a4830b0b660e2424588bf206d09e627481c9055a14746818b651f4a176422e936920ce503436591f70d362a9c6728ba717ea33cc61d81f705b21ae41f18e4b1c6609e413d81131aee394c2828e5090a33d1c5be451d855a07248238b64855b13a42ec81c907ce21443e782ad151a2bdc5538b0715f237d428e4af7954e230c4208b18951b1f3c1f381c9151a2a9c48b8af911861e2c20783971632234446c81311eda21544cd84710d3e0b5c12d83f1051202bc2bc8fdb24d92a360e4807705de4e3455388c307be2c62156c75b0f9e3e942ec845d26d2411c8338f3f281a02ec200869b12662de46178aa7176607dc35c91dd05b20ab2499c7cf07ce17b4379935922411a6ea068fff205a40ac30e81dd03c218ac087869b0d5e0a1a428c4e903922a345b383e71f4a17642f6845d26d2419c79f940d017647dc2008933154e339c5d48bf7187a33d41c781f7027e1bcc2778c4710a22df43e5861122b2153c8418cd690a3213c428883b1dee2efa499d40d1ffe40b4815861d0c4a0774499810f0cfa0852546c1c914d3411c5b344e98392073c27488cd9eba29aa274c1c9039e2b8c7d283e715ca1f3c5359369208e29a42748aa715062a3c28ec78b072e2332274c75b0bda2a9c5478acf15aa238482a86dd1596159428e807b09d129a6209840f1519198e4568169061604c41c4802123e609843318bcf07a1122e8a3857e88df1c9c0b492b7070d008e01181d1149a2bdc0e4802308de15545b1446f804607245b1845d0046122c5af8d1d15ee3ee461c83ff0aee1c440b28185011229a43e58c9108de184430685d70376044c7338e7d05fe3f52534c02316be2bdc9fe8a6909163ee461c85ed0aee32440c88aa70f02383c67f4b3183224f12245c02315ee122c5518463a41e05a43978463089e4e0a597cbf305b22e92245cfb916be122c0118b2e89172cc43e58af700463e949c8860d0c2245642eb854f0ef62d8c6488cff19c633c42458cd28ef705947d145098ef61422598caf70046072459883e716c238bc5b44b31954e07440118a4d03922cc457b80231f4a21045d2839716c633fc5f98ce31c5e4da420582d9192233c423881910ebe1b6c4284b6187b20f9c64b4b5f95ee008c7178aa296632bdc0118aa327fa2cbe0e88a4c94d329a4624840b179901c60a3807096071c442664af780462bb60e78ae095bb07444e84ac19dee36f253ec1711fc129a6202840317812996397844f1d29070e22881c302d605f457641c388a2070c07285af03812836329919b1e3d0a966d582a51cad26c6224819907a52096014832d0171177e008816321e907ce0f9828686b30a1496c82888047177c0e889ab0fb21c8c22e835900461f0435889651f4a4e448ac81c916322d445ab8b490f6704fc6354359935611741ac89648e5b188439646c18fb22092262c6c302fa1b021acc7230fb21d5441290dd0c2218344c591590aba17542eb87c11e9a131433e904b031606243d9835906c20b1c12682ef08a63bfc1e849ab8fb21c8c0b293b90c2218342e885b109aa42524d0c38f1341268e20189a2859f095c16749a588a21bf24d1c40b179526861cb8b7892870f641f38c92927f11741f186d8925717740dd48a98bae06ea2efc5df1123073c446c1d1139d212e0e781d113a520be5068a6a905b0724535482b839227022efc5df0aae3d243ec936922b2183c308935d0a9e175485e86b1039e2ad456a8acb15c62b3c3af81a2903b369412647b386be4372396c6270d91177e2ef81cf0fb2183c0e48a668e030f641f38ab88dbf0f8c1f38b1c8c671c0486e45df83921c8c0e787d90c22456486e87550aba299436e86670dc229a206dc7d90d86036c2ef90bc8b4f11445d54533a1f2038c01044c1880a104c64742e580820b9465984c117de14cc2d3894319ee32cc67d87d10e362fbc7d2936919be33b41e2896711aa21c48648ccf1e0a45642fc87e48b4f33dc659894302ca3eec6458fb919f210144d289a10aaa2a9c2e18fff186915562278fe3215e318c9b38f050bba3c6c7554533996607245ae44c199ee010465982e50a662d743f98c8b098233ec3e8923b11a6224c4a1816518be035ca068aa703762e842eb8c831e0a333a260c04119660b9429984c116b914ce02093568a2f030429944c1a7fa250a031c1e7217e01dc031933b02821302271ca4918be2d7a260c57909810f7e12d82ef02620fc449542f98a7a402a127c1990ed617e43eb84491cfe093c77785a70e5a46e444842e5808232cc0e78ada85c7371414240419f7a33e4171804107be3d5417c923d0fc6167c5ae8cfb0eb6071c5248c8705c6138c66f84e505c90be61ef82e305f201021efc3df0a2e33e4388804107da33dc61a8781154e0fa43d945178aaa292402082e3247a145a2acc1e717ca4694142455587be1554171804109ca0bdc67b8cf907d6156423d842d080221045d08cfb199e2a9c3ad85b90cda0e7c80c45558082151e1f6926487bf0b8c02081690856)) (q (ReplayFast.packedGroup 6 0x273c57193691f4a4c543ad8ad5159e20cc56540dd9eba17d49ae90351e92411c222924f208a236c4e989c913aa05ac0b780dd0be6238427f86dd231d104617a8410991706443af83d685df035c22882ef037e175c8b24c878bea15bc78292f126b531a69298af88a9717cc2a54c678bea228c8c7919102520e2262ac28906ba0a1a5e4cbc919f126a63ec872323aa26a226fc70702963d6c70d818b2072137a623c55121052f067e98aa6898313045e04c3182ca17d48248f1710b615bc39387170e7e3d2c8258f010286230c26b935b1aca4e5c1c44bf782ca1c5c39f940297e3211480a40c98e4e05c42258fcd0e0e03240a688a297931f3c67d4bc188122f225b0d38f1dc52b762f988e089ff1c1c27f495d91560a1a26fc4df0ea5256e3928f9f0ee641fa49fc70110b624fa499c70720122c0477048338d7250248ee46938ade4d3478c44d382ca3e0c0cc876b16c24e542f284d309f10e5e39f920b20610b360ef81e1059903260b880c881a3304482c8c4281931c9c1cb402381a21f2c06480231f6e314220ac1cf15b9034606481d1149a07240648b631f4a2fdc064841501a22f349b48c9117e6338c5da8cf081a3315420a80d1064207445fb80c9004615dc349883311e223cc515884728062882419c5d9188d10560e880c9149a03445fb80c918aa256c20a8933027e07245b193691f4a33fc2fc8f0519c62fcc678883319a5256e62a87f30d27032455140d1839207440e78bf701920344509895d12b62c6c54e8fa517e24da43498c30976b06443b18a8c8d272ed435c8c2b02ca06140998c6b205a3092068c1d10192319c52680c917ee31a45e686930bf2315430581c900463c145b185d908ba50345d28b2f0cfe03448258fff0232077c0ee821481a3503422a906702d60344088811323ee2f040ee8d4e98d307440648a4d039203245b186930bf23154305855d1f4a03244898c5f031a338c0648cf117ee180c06485ed0ad213bc6489071154d1a4e0e480c916c603246348c5503a2008c34949ad9152182a4a4c5b30aa22522349c45d0fca18342eb904f08aa1a4c4d64c69819207245b18c5503a20324011845d0fca18342eb89131499319e62a80c903922d8c064813103a206644d6ca4d135a4e545e0441588023cfc20a4c55839e03245704b6f87fa05945b78bcf82ca2f3a626cf7f20d12f3620984091799311e0b28bf1171a061261ac131211a06640689205178130060688bc182ca3e0c9b4817d17812fde06480231a012fc60b280d71df52f3e03881e70ad640ac29986ad00ca1f1453d828a978b18048664bc19fb600840a38d248a47148c1b244158826105458447b1831e064459a452b8a561ec25dfc14703de0d8a5cacb95189a10145e24b958816100c5e848c382ca43e429988c3004103267a480c8970314fc2d84b6181b2423231cc165244618e40ca914c93371c9c9da49438a060e2244cd3490062005c05c46e3805644a2328c13f02722a6a220c847154d0e5e225838707160c3410286e284f3059c0308188819303242af81d100460324220827916f22d8420489330f9e2244940845d11d623bc5088a0303924f444f181651e9e4e0c815802b08aa1c9c44c88d123ba290c87c853300423a040dd4279804611049408943019209e45b08b7903a2102449987cf032217b447588ef142207244f186511e9e500c4f98133154e0e5c3c588d111b2201c7e88f6d10aa06ac1dd899b08e2029c12b869f05ae4e9a5bcc1d114a12dbe0328fa896c307445144899a09605a439384091fa23db4738889905fa1b7457bc3890ea6091445f48c3925610323eac40903221d6c1f38fd11eda0eec633899a8ca3059499d818927a20194a034441819211042afc1d1149d14960e489e68a4740341b1444184f2032401181d108810b9e173929e888329442208a11118607245538f5d13c511064b2813111de23ac52885ed08ba11043f9908d02ca3d3c5538a03205604cc0a3878b0086008429988d10126027c52186cb1dee3db435c899b0d3e148c51f807d13e60bec1cb82d91cdd148e2d98dbd0afa290424790ee8a0b05a470045038b623ce499244a787e2079c12d8f9888af073c571427981922242108c5f705161494291855f094d0326011857704f2141422b821116be0322108c0c91f4a17b42b4845d26d21a6c6818603192630ec6728cf3154e06442048763042113f63b181911eae211c4688c2d0db630ca232c165205606140358b8d20de032c9cd845501ae404a22bc5051f4a09e401185ed0aee15a41f381c90faa180c3ad845702d23d2c7ef813316be2ccc0c88b51169236f443a887f1ebe222c40788c70a0606aa22bc7d50eb6180c0e48fa50bb217b42b4845d16c2115c3288b33032211945538b5115f21e2c1cb88d11eda1b6c443899b16ae13f42ae8ea688cb072422e807715ee0bbc9c6846500c60ffa5b0c75b1f4a176422e936916de064420489330d362a9c6178b6118511a6e0b293691f4a17647ff902b0c4a18ac34d86c520ce06ec69a85d71ab12dbe4b98aa71ffe230c60547d5839215dc3ea8b6716bf4da431c47d5839232540c885ed16ce176422e81650faa1f2c30685d727dd1f564da8aa71ffe100c9e28c3c8c73059439387d51e964ebc8168575025a18e2282c2790a0a073c5718fa50392073c3ad87cf156a) (ReplayFast.packedGroup 6 0x2a417c815d033e2d920aec1d10a4902a655383a30a7e0be4012c0230e3a4bc498a81d10be60f9c27a81c9235a1f2c78b854f0bea1cd45a88b571692180425685b9004a184c7fe814b27861a0436e88290306407419981591172171c4414025804607245a485b9122a246438e83e70be613c458c88b1116e22e43758807106a3db443091750f0a1a8c35085cd0b8e1d74441815902ba05840c28133069e06ac012850701524cbc263453f83a20be44b244f583923e944f143a385f207242c242f9a35a008c39a845d074646b42fa856f00461cd422e8145828a164c3f24145a35a3c5c98b85630fca0be40a243d3a03e4c5c9ad41458ee206647ae81451f7611240df919302de29ec1e944f38bea0a341428097093505162fa856f0b263d740a244f196322d242dc934a89a7026424d4445945e0b745e8441587360e9c58743db8be63d0482c8b3885ab0e6c1d38a0885a30b4418e82d485f329f422481990ee217d42b7844509e205145b040238046032417284f305f23c5c0e485f501922d8c1ed81651ffa052c0c1870b1d9e3de21edc0c915d90e8e71787e485f346b43e581cf05f2032427984f507b63ee41d184150d3511b655b8a9d108e2ba220acfb91e2e17d42b7876b1fe206642f28ae11e7e1fcc0b2908d2092027c29b84f90c3e189c39985b10a7e359423684d287b7032461c80c909e61a9c1d182f9039e13d41ed85f502ca41245f48415262a3e0c5fe903087b711741ff8ae7156e2a748c983da8d4f11748d680c90fca13cc0e485f50ade164c5b144f585f22a9a279c1d101924cdc526441581920be40e88f7d082a07244f2816511e2288447991ad0f96117452987e51c5e26945158fd71915138e5f98ce319e24bec66944458bea15bc0cc87710bca13cc27a844927922fec110906d00423fcc0278f0123760c3e385849c828b11140cc85f50ee22fec9e484450fe606642fa856f0ee2138c2f2822109ea41b48628145061d1a6e6808c91108e30e231bc6b92812259a2c9c19923c90c3e187906089c7464c223825b0d4d0be6064802305f2164c0e881c909c5166e58086788443053411045938bea0be406483a302e2112c62f81d1082a49140b5904911e223cc07043a381922a8a17cc0c900460b942fa860d0c1607241d180c908ba164c0b887e50e5e42bc631844f1e02065c0e0858905f1164e0648b628b13113c0b88f0518c63c6c0e043a38192008c17280c915da032455180c90b1617e47db903b0f96182c0e883a30ac629321d1c0c91a02182c7ae80c9192203247ae8bcd03a234742c481910ec6164c61c83a308e2213c7bf87ab0b3633c467185f117890e8e0b483a303122e9403e92530acd164e2ae8a4c8b133f5c9298b2e8a2f05a427fc44b0df9130635c8516890f460c8d1828688cb13bc623443f82ca3e0c24343d787761efc3c3438f8c6e47f441186f48457059486840d381a61af206ed1ad149103260e481d1039e008c06480dd04560e3c4f185f526ba3d2422e8fa525e24c541e08aa716ae2d245b28b6716a24fa458343c1a62a3e942fa935d1e2e15bc7a4872702d2412c9298c871286045408c8095071611641e08084871f08ac0e481d113c63d240e484df04561b7c78b854f235a1f2c2fa935d1f4a4bc498a8343154e2c645ab8b4916ca2d9c5a8840f0f162b74423838f0be6234446a88d90dba2ccc432887110aa228c90e84710292123c87f88ab05ae171412d8da486874bc426f8f170e4e05a47a5904b190e3c041c583891aca10fc31092ae845746b43e585f526ba137c0e881cf04560d0c5088a5107ae30c42208a2887af137c50883e30bea4d745288a0308263d2452788eb11de059482491ad0f963c5c0cc8f5d211a2a9c3c58add11b21b7442a88a316fa050c4f9853327a6159c1cbd21d09123c5c2fa856f0d664c5c28893cb0bca256ca0987728687073c11591ad0f9617d49ae84df03a21fcc5fb8aa7142229444238a28845717d40b2935d1e2e11747c1839704563e84833422b82ca3e0c1cb8fa5281a17d498a809520924a9c9ae85d9235a1f2c26f8f171e92117482380d712264fec49f83ff011206342008aa7134208ac1a18c3b078b211c6494343a62a17d40b290491f4a4a9c09991ad0f963c5c2f9878b15ba234446c86dd100e21543a781ab08e2187405382d70b1108ae4d089b51a0632545d48c3d27324a0417f83d71aaa08ac70540dd804607245ae802303a229240e781c901923d2422e8b5f13564da434d834301ba1b2c1e2846507fe115475d84c11729119606e80231e9211740e88a49039e07240648b5f13561a6c1a18bc9281a3cfc2008593154e33e467d8ba117de21443c540dd8046074452481cf039203244d585d91e9211745af869b208e1192064cadb14d63d2406e870109fe03244e785f526ba46b43e58f4926d23e9498a8ae5156a2b8c5478ad5159e2b2c3af8409106503262fa935d206a3d2422e8c5f1016112c06489cb13aa270c1ff89c708120e8c74d44ff81ba13fc4e791ad0f9617d49ae8f4926d23e9498a8ae5154e268c55a8ae3151e2b545678acb0ebe20ca27fcf4901ba1c048d687cb0bea4d745728aa7156a273c571878b15ba211c0c88fa5262a17cc46886dd1536201c4518393026606ac17580a70fa903768d687cb0bea4d747a48f5d01ba2a3c5728aa71bea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c243a143e3990633521d3cab5154e0b4638e82d085f3008c0e79141155a2aec168c39b0745027e0e78a70812b072404f809483072bf49298b2a813f008c1d3802501921f4438d803d05c9025604f85f9012a074401183a7004a03247db8fb90c161f2c17282d10aca00f43778fa519ae498c673846924a62ea204fc183013d08ae454860c813f0324012809f08ba0c841ff871100460f8c1d38ea2830703240118025012a027c1d383e303060b942da85ed027e401441c8ef705fa22c45b38b650fa64d2c55384431e89060e0118095074e38bc7ae80a9027e340c93186848153009406482e4813f0c843c04095812a027c0e78a6b0046009406482e50b6a17b409f86ef07c60e9c41c832115ca40ec0c1409f812a008c01280c905ca04fc1f183a70642054c1fa8dda812b008c01280c905ca04fc37783a7064202360a99268807b17b409f93d4804b0724012808d007a07442c58b19142225644ab822a807b072404a85f5011a3c1401e81d10046103c3e883a707c6027c22e8a2913c623ac477819105f248ec2048165154e2364897885513e611c416c84ff05bd02560e88023081e1c6c3e883a707c6023423184f903220be43b1923b08122a9c46888d311b2201c7e8889310aa0eec2388257012a2d244f1874718d1025604685f502d24124953814305ae00947db8f170046103c38d87d1074e02542b38a3f11d623bc87c85b90e8e008488589f300ca1b7410080a8812b4a9c09982d70046103c38d87d107c60094046858b0bea494c04a852d0be206ac05382870f2a456a296ccc70e8e2e6227ccf1703a2027c0468b3312ea28a44b9939a88c70744011840f0fa20e9c04f808d0bea3e944f18a3f145216e491d8f17262e234c2a78a431126217c256910b0dba3e54815848f20c9103e0e480250bea103c0ae860c881f074404680250bea18343eb8f1705a226dc4da939a85a329443eb860c82bb1f5c5b3409f813e0094046858b0bea008c06481c903a23c5c7db8fb91632278c2a7855d0f962d9c1f183a71e0a3e945ab871b16922d442568555160e0b443c8879302ba494c04a918a82bb057455342d1804a027c0e481d113c63e942fa8f051f2a1d3c32283f51dd1057620785b9095a15bc36e86fb0e8622bc45d886b11f6215423290c902b211c405d86b10b420b5c168409f804a1dac04685f50ade03244b5816503323d7479f87f3211a38bc82485e51e2e013e29b809f009e4a3c68f84f8809f15bc30f862b0c4e1ccc2d8804f1aca4d3a046c1cf105a24140ae80250b92053409985f50e123e544c880231f722b943e8871b111a03c49b48f05266e2b5487f8acb159e032c2a884ad09de43042f884010aaa2ad454783d903221d8c91d8c5f0a5a234446988d9154e201c7e8889310aa0e6c0d583bb19060234238415d839e17d40ae8f05111905760e7882d15360574012888d1e2e3edc2a787cb08c6008c38d9369159e2b2c56a84ad0aaa2a3c8238c5f08822ad22aac9670d723f22231c0251f722b920aec1d1266e05721e7c7311e72319a054c5f51f2a1d3c455863f04a1009601180c908ba00948d687cb01520f3c3f28463024a14962aa8b6488c703248d6845d0fca0f3c2fa802502d241245f480a903a223d4292819782d214fc22786fc815346b401281d10046032422e81c901520e9c1d783cf1f3a1f9423189db24a62bba054c1c907ce009405481d10bea032422e83cf1f3a0ffc0cb89651e0a3e949298db10d023a7a1e7c1c90b0a065e8d680250bea15bc064845d02e2065c3f285891189065e0128171235a3c5c2b780c908ba1f94857844f0e5e318c0cb81c10b6214e402780e926460f3a1d1c5eb074515ce7eb8cba85f31d8c17c4299853245122b5cf5d186114fe2aa93a4879f113c1e743e58e4e0f921c2c38500450bbe2f582ee8a5f16d44bb44f58ee226c220ec355083913c631e8572874b16bc1d2435786ae49f2263c5ed0fcd032639a80c8882b50342b540c58aa2171200fc01f26f5030e06280c2880718849d543a38fa614ba1a7c5eb25f10be620d8eac834715440d142ef8fa64cc216ac3a120450a6639a8b16828b16dc8924025a35a1f2c011845d05320b54092814505de00945b242ef882a184c5784025954e051414c802505a9051614c845d004646b43e5814505ab0a6405481d11e2e17d401190750392279c4ef84030b86073c4ed882b1ffa052c3858f7909ea430a14cc5f500461cd414c8be902ca412416a9337262a3e0c40d814b02862ff41f742d583a2293c14c885b0152074455380231452100c2e18a108533008c14c839b154d0a660e78ae308ba46b4011873511221f9405482d5154e073c1f38f170aba05f498a9337235a1f2c2a780230e6a2ad4565890508060a641778451150619fc3368ea885332b2c56a84ad156a100c5678a8f05f2214c437847126260a6423242f9959616e42fa839311261d2464187430cce2a0c36e82f5201218549c342d587ce02a4011873508ba0ffc8c98e85039e060e5538ab505fe2a6a0aec1cf139d02a605483a302d246b478b856f00461cd422e87e512064bf4755865d1aca06220a2c1250b0902a60e891ad0f96008c22e80a907360ec40a29075024a1054578861314bd051678b873508ba05140b2908d205624d408882d4828b46b42fa856f028902a62fa802308ba) (ReplayFast.packedGroup 6 0x48ec80c88d1263619b436d8b9c85bb25cc6448c85170e435c21f425980461c6c3e88603281a09640c887632476102480c88d1263619b444384ef173909666448c850c6e2f2a04fc22d004a032401f815d05ca17b401185b50ad21f4430185f9013e0a3c16e81d111de28a4475940307b206443b1923b08122a9c80c88d111a63f44443889307720eec344809122160c1c3768259147e492480f8a430db6290212cc8e911da19a43f4882704b10b761cd8aa70597112c9eb806e813f07441168025019200fc17285ed004616d43e880951452284450183d903221d8c91d840911a223647e88ef710aa0ff41dc809f05fa27cc0f38522845b00fc0ae85f90c1642347d081d102ba3cfc01f85f90c163edc846822d0fe63d7404a8023019211745538a1111d6280c16e82fb13e647dc16582d903ee28fc71992490d72290a16ec131007e0fcc3f9908d0bf23fc45e7860a859712ec5018aa708ba0bec4f991f70cfe0b640fb866d1c61073e16e8b7282bb073c0e8815d007e17e44e78f0515950b1624784c682bb008c01f8891039e05743d285d926d2009406482e50b6a15a438d87d10c06025454d8905156a2b541ec81910ec648ec20484ad11a2234c46b88d911061b6c449885502b22b3c7c18563058a2a3c62f80d7154e06ec1cd8c83032a11c4541918126510b1604f93271505057638d87d1208e4da456a8a8f0c6e3e9456740d1807e17e406882c50c1a05740118fa5007e3ee4673802501920b2c17242ef8ed60fcc61a42d1a102128c69242cb9f7217642fc860b0aba153c78289b519ae33d4a069399095a2ea4692866d0f450b1601f8fb909d1034601f8fb916f101be9b382c5270500fe0e4806f007e2d92054d333024101b67f1901a807f0744036806f01a200fc22e80c90f4a1014527403f80de00fc03780d10152411c0e79369004a0324172802300da2b5c55c81910ec648ec46886db1f4a2b420dbc5b50dd2122a068c09500de03440db82cb1616252c5db89471ffd0b2e06881b700de01b43d280c908ba1f943068b650bae175403684131f4a008c3e88095004a05949b4904f037605f405d82cb1eba0b44825902d1ffe015c4ca8999133a25244d342d1986e303c6198bb518590b2e05d936900da1e9404a80250046117422a82cb07e230d2165c4131f4a1c6c3e88c05186e30cc616839b0b6a1ae425f84ef0c6e199c29a8c27095601e48af41b780de157a068c06f08ad02a6425806f804601b401280c907ce01bc172409f875e2a12037c38508c23f62036c1c900de01b4064845d013e03445b293fd0809027e037806d012a0344054852500da03445b2806f036e40b4037809f00da008c64983d9154e2fd466a839b134650345d382d91e12320a0dbc7cb0307183430885d70ef503460e8806d149d02a65b689bd137e3ffc621409f839201bc036809f0fe62d9204fc09500da01bc04f8f5d16da3e2458e409f80de01b40e8809508ba027c7178b64813f295c5b689bd1886110c833406f88ae01b60e480230fa602a40e8809500da027c0688183036e01bc17741b78e5e11340b48fcd241e500a0c1c3e700461f4c37485ed012a060c9fe8aa70e3a0e6c1a782cb21520e8c0998b33088e123c34f8b1905d60fc484d845e8307008c4f18e2f08162a9a068c06d0152073c01181d101a2273c62f8a6a81a3273c5359047074d027e03680230fa602a437481d10192027c0db818302d211147d2925301a2339c2348afc836f11740db82f9080a2cac1688b38880b244c3f2924a85f329a40dbc9e9144a452c3f9839b074628ba036c0230fa602a417c806d036e101429f82ef85de2cca202c0a903a20be403681b7039e1014535840f8e5e05c4857903f0bba16242d844058e5e0f9c0e780230fa61ba44e089c5139605c422784050a960bf41c341b7804606dc2078aa70e3a0e6c1d18b32881f008c2f68aa70fa61ba438e839b17f242a2205c71d07360e8c51441b7839e0e9c011406d85f202a40e781d1012a01b44668e2f00df3e2458c406d87ce073c01187d30dd217b401280c900da38bc0378aa70e3a0e6c0db90a9026642fc57c82d9160d06de3e986e90b6a103c2058b0680df03240118025039e0f9c0368e2f13c501b63e986e90b6a118c53587710fa61ba42da844903324da47d29199279205f446e892f1f7606fc0b580cb0a8205bc2c68607154e1c741cd84f905960b5c2bc812300da01bc0168a0d042a06da27cc7d3081e102c5474463939227142058f03081d0be601187d303a202a423182f9013e111406882ef1671034601180a9012a4da40be80d1119221f49ce8fe881a3008c3e986e9263a03444bc8ffe888b28bc177d39d26c5027e23180a9039e008c37481d10bda16d42b489d5013e2aec9b481910ebe0bbc56c88c1119218045e2888b10fa339c276857b0bee158c05a852085f30f9c01187d30dd217b42da809508ba0be45ca845509f21c741cd840f21520e8c2228133167225e44bd816b087d13e65128b2b180e25b4833816b1801103e1cd840e88c7008c3e980a90dd207442da8095019211740c187e509d2118c3a188b11dee18342fb8ce711f229441b5d15919ad060e05480230fa61ba40e8836b09f23d740b489e91f4a060c6738469875e11a47ef8b4e89f33d7404f4463944a2cac603896d211a110e0988c00881f)) (q (ReplayFast.packedGroup 6 0x2cfa0bac25b05f215b421683ed231a0f240ba8a5f14e21c7c7b38a5d14be29b48c9822d008105d68bb8316812b02541ef83a302ea090c00f93a916222c7457f8b1f1636107c19d4243804630245898c1f18422ec420f8243183a0b749758dce82eb05d400f8b6716ca4ea45b18d4b074d007e0b4843510121c5c5f4801e82eb05a401183ff07a62cb45828b45168e116420f8d23074e2d0c9db872705fa0e2c0ba854b0a06090481b43d38046101412183d318f633045ec8763083e48e44688ef7200a4bac65b43d384861014204841284870ffc0b4872724161cfc2b5904b1e9618e49d7802b132e15d409683891286100c1e982431b8202e495f82828827008c5eb8c79083e102c9758cb4881744843168595189a2302204c735074e1004036440582d2008c6628c7d25d2101466187270ad63d2c65c93af1ed615d409685b3128644bc65244058046331439a803f119221f480292eb19710e8e1ef8023080a2a6452e8a8b152e2a8454f8f87083e175c0ca8f67153a0e8c20482dc880b0f7c17c8a6b1f0e175c5728ae31ece101457044098dba463c0204405874e2a3c20f8ab487bf23347ae8b191eba05a4086842b07da3d2c23d82f3002a2d9423f87e316ce17cc5b1839b8dd60eac7a08ea3118e4384785889324b2384c5ee874084e7008c5a0410d80463d745a04095812a04341cd83df08b61024367840b080a2c9c58787e30dae120c23f82d704e6264a202c3df0812102c367845b080a2c6c3f186d7278e3a5a202c847080a2cda205c6cf06762ca458e8847074e2cda204cb6d16562c3458f8b390be616040c88e0f0dd61bcc1a78b6a87bf2a9c20483df0816104c6078c3f12be25840c88f570b3e3d3c9158f73273623440998c2d004a285440393f4882727ac2f9875b217223444038fd11eda3d043c386dd0d3e302c0c883bb04ae1a6c7a7902b0fc61d5c0998bab049206ac11180a708e60a1a205c8470816324c202c5f3080a42e402088d10de6147a205c165080210948279367128e24dc8e9440987be059439a92cd154e10244f58c3b0be61d6c16e90b90dba1ba44688041100e3f447b691ad114648743c381330d3e302c0c883bb0356095c053840b08f20bcc450828a88170a1c14481dd08ea4e0a204c8471926211c37582dd084a2f2a1efcaa7187a0f7c2048d05193626fc4de859f1e9e40ac3f1922b1ee60bfc36b939b132e00ac6758a57017202ac6c4440982ca17cc20280410de632540c882ff109a100420b904f26ce251c4a691d2880b3dcc34d43df82ca1cd438e822d259a01041ef8d0287cf074474d43df82ca17d482483950e3a17cc37583df192a06443af803f1ff6383c46085910b1e100420b888b26ce05ac5f3894d09de14cc5f643df8dd617cc1ca871d203e32540c88ffb1c1e16e420b8be2873702541cd810c87b3297c5388a5d108e29821cdcaa707362a6c1d7c84715690e9e37582dc87472a5c49d8a9e87372bac5498aad15762a842f98191082e383c37586f308da0d3e7b98040821b008c086834f16462cb45a3884716250d3e1ff84550046413c2eb85e1032a0c5c1a783978046306c1c2c023088231da1a7c45517b6308462b8c7d082e3e2a086c023155e2a6455288471591025604a83ed021a48f4111834f16c5088e3f18ea5090a34a494b80152552388c727822504463b241248d5c869f2d9c1a78aa7084a2c1a1a7cb6506770b743758b1883a311dc734410d812a0fb408681d114da29743f18f7303e737ec020410d87da10bc8bb81f315ca2b843f1810d1d7d07ce57281f315562a4454f8425072a3a6a0f9cae503e60104867887683e72b942fa918f0dba0b74086c649151d02560118b4100460be479f908d080202549b48cbd0be632fc3ad834f11a23db47a087870dba1a7c086833a812b008c1868095197a3cfc20080230be61d6c1a788d11eda1e1c7a0869f0dba07cc19dcc1b0de632ca0f9c165211a3cfc2fa8f172092228c7ca8143091225c40f992490a6618743a741f38bea412478b856f063a159c24c93d305f607ca04ad08d01763cfc20081650332008c2fb9321262e182c0be93cb0a9e3d3c4a7856f0d66256c2d8809509561d6419d8bd916fe32c219dc4010be60d3c7ac833a869f42e4553433b9e821b741cb430d804632fa17cc02315850b762f9833a84b3008c7398c2118ae32e4116c395007904367d2856f0bea3c5c7ca9315063a044c086895c83a329bc52f8a7114ba296c2f986eb084a1cf485c419d9c7207dc58340d182fa036438140c982820c34830409f8e7639e204ac1650ade17ec5c0403f8be63fb2011c1c9004500962f685f119bd008e068809f007e17e40128023019202541728b3303221d8c91d88d103a23e945a8860b0db6458204ac22d01a2027c011871b0fa200fc2fc8095004a03241728b191236245c2da81d11e0a3e945a48b510c1612442a7855d16ae12b431b8b07033a2a9c1ef8b4915f21a047838c8283a3034404f81d113c508b6068809f0b0905760998d24813f057404f8fa50f4a00fc2ec93690bf23c14116802501920b94305802305ba096463f8ccb198e06443b1851d24750b761d7902b273601dc496425982ba027c7d287a5007e17649b485f91e0a08b401280c905ca17b401185b50ad2182c2a787d104b24feca068913080206340ca82dd0ec6) (ReplayFast.packedGroup 6 0x8c0ca8b4702562cfc12c8f49168504ae8d6802302ee242c48685f90f261e3c90e918f114600e4008801702da04ac18a833b06120d2c0e689e11e0a3c5c3a78617251d06560a28195075a07960118f491975065609b817700460794186819505ca096465d41958bf205dc2b7819526d23c1499b91ad0f261e3c90e88a30e9e00e430b8926832b46b40bb856f02e217e43c9878f231e004400b8195055a3c5c0b581bb0a6e03a21a5c49d21250cee2b783ce83cb1f7c3b48de0828b008c5a0813702ee05141868303067634846ed82bb02a6176c99b8f17070a4da42fc876b0332179494780a30c4e07943ce433b82ee0eb476c43038fbe1da40a98de88577008c0fac1cd146d05161fa83850619007e0008145003d05d635791cc828b05d40fa814516310a660208153027237a20a2c17503ea2d940ba81f505321d6c0a2834e85331f8c0bb8f73008207cc0a283ed0ebe2ce20fac1771ee601040a98139039a07d43f18f670bae30f4508936922ce1b2c6fb824397661ae461741f58fc63dcc02081391bd23d9c2eb8f8703ea0fb41028d0283eb1f8c7b98041027237a42db912110f21d7c257417582ea07d458d8b1d163e17cc1218041027206da121c0090bc507d60ba81f516d22db412c8041001207344f341f5826e05d40bb85f303ea01040a98711053216dc245813b16d507d60ba8009094a423c0e689e882eb07d461d85f303ea05dc1218f5d039a05d40208139057606dc61c42bb98824d8c6084175886a05ac7f18f5d0012463c5098a1714161b7416e8175083e27ea121c1f5048617cc0e682bb008216dc09c878109150aee0048a1084873104603938507423fe4020800915bd07d60fa8242856b096c53d4243839a340c121804119fe096638d93ce84870024527421b9446211c5164205878a2a9a0fec75b040907d60e681f51eba07f40bb810d043507d60fa81fd8eb6423c0a28041001229320fac5f302ee07d40fe8009043701040a98711028a04ec102c75f193107f652a914b145e16f486341f582ee0fb4086804102a62c0a086c00914a1007e00080231682008c60d8023003e32f4186875b028a02560118cb2803f007c036c0231979007e186806d039a007c2fa8023012a3c1451b40958eb6008c51b8ca9193e4da47ae8c5f195e31dc5ea841f106501be0118a3680db0c343ad81cd003e008c1cb8aa7146e32a49b49315208e32bc64f905517a9007e0119337146d000600f8000809f1ae42a980c124a9007e7a4806d009e01bc7de80231de6007c04a8c791986307442382cb18a502567798fbd012a008c4bf898328060e5a04ac023131a263ca018258803f3ef4186802312fe260c00f8396809f3ef4011804f168101be7de8272809f3ef4027806f012a0b940118cbb17aa31dc60d871b223a3e048024095809e01bc0b285f92092182c2a78fbd004632ec5ea839718ee306c38d911d11a623544498871012a327c60c9315203e32bc51b92791951025638d898312fe05943a38b8f24a628dc7a5902b0982050c03290fb195d013e7de80231eba01bc02782e519761c6c0119301007a306a027cf3f0bf2182c8468f5d03321dac5fd81650ade4124027830880df3ef4186406d9f7a0be2000c0010129007e22581651fc6412428b4001800201bc00f806d05d21f8c453406d8e4e008c0368a63165a2c4c5a28b4702d2043459f840b08020ea2086c16900462cb4393856f1e0212ac8258f4b06863c5c02b840d09ae153c59d91f503fa482420082fd1e5239c490e87531092123c333885f099501b65fb82f8803f01b4219801f14d605a47a5904b03fa04cc015937f0132010414c81550bda04b41c38719021a2da458e8afb075642a2086c5ed0ad20f6c46088c910fa16fc7f491110b062cd43d88b4b0ebe0ad4445901f0a022d4a04ccf4b209600ac21981fd24024f5c17481690bea00245f48f17028642dc102802123ea097480f84dd243a481c945894101320a1a00fc2e918be007c156818d021a05d402081530e2207d42f68a9f15ce274c09f9135200a374443f8103242107d654d86f3224204fc6e885b5156e274408182b482eb4914072817d086605ac7f1801f02e20ba48cf918f0dfa226c1c390b70e560aec8ca8486821b007c572406d804601b45968b13168a2d0c01f88c910fa4014121406d889601b2037c00120420432000c28f02ea0cec17481f500021f8c9158f730906009402084010a5201bc58c821b1652102c590421b908e2cdc3ad86f30ec242e2037cb3916da2cac5988b1e80030004037821b161e2c4458e8a731eae23447e893c71ce1086e553884716650006147806f16722db4595892112462c7c5b581910ebe0bfc01f85f3072a1c7437588c1118e3fec1db883b108a0c0c41b85910b2e163c1de834b06e61a0c31a821b0c9e0002037c28f10d210e4072902500dd07d61ec843927ee07d2167c51d1ead07d61d781f5074617cc3ad82cf008216d4971912111822a548988a96875f11b455443a395722aac4238a9e859f10e40b585f5231e1b7418b88c11efe2a9c7ab83af152d07d621c816b15d62ab455d8aa115d217cc0c8875f05fe45041168395007e3fec02088c10b2e16e42fa918f107621141b98acd21c24a341de81f524921b14167433b82ea0e5c18643178be63d020bac17520421fcc1394243a5d6))) (q (q (ReplayFast.packedGroup 6 0x14e320805324050a96368925c820f2d940e28ae281f747e408382a481f303e407d8d4c80a719648f68053054d0f4e5018a430d7229421e7c52913b10a5624b80ec81ef03dc5e140fb81f639da07bc29501ee36aa1e3c02314010f160118bd481ff03fc88f43c1805a49ca1b9c74b205e021a07ac0f51ace03dc69842b78e4642f415b87c286931ed454c433d80462e3a153c05127810a863208f2085370d241508d9f053636a2150c2a7054238a2193c3251c160c9c6e14325864a0cf46ea43499b6e390c14e8e6081eb03d40808d3685bf1a5c329864105be1b2218ec1f7154d03ee07d8daa85bf1b0c0be81e105820d2216cc6f70ea1028e051831d06e50b1e329865b0ea9073e0e782d905be0b6c51b41cf93e6073c5c742978c424f7a149c24d22520b1c791429197aa1f4c5fa40ff81fe36a41488d9e81ff0a4c14b40f981f2356c07f8d36805300a412a43bd8da60f1c1a143b795861f3c57143af946e29443e78a4e875337c45ef8c510fa6340a043c083081a021a14ac1051775041e5c98295052636ea07cc10701f236e21d3c0430222020a1d1c645214d0b6622e82d905bd0e6e2d985a2872f035c228924c870b175c2ea84511f8108ae0b2822a86ef1a4434383739e62099a1b8c5ef226d0d76343880286af0d741ad8f96869f071c536434b838e29ba1a1c6990eed0d0663c812516590cee0c88c76866b008c2f885f319590cce0118cba865f33040928b44865304945314317832217cc7ab841b11a2201c7e88f6d07ae06aa18acf5708360bc2189cf790bea4e4a014c02921650c0e0118301838a2d02156ca55038e2daa151c1c516850a661f38ea484bf186c62c4205884a42e20f9c1f71add06de81488f8824f008c65440ad993e1244654401f838e2942000c001038a000400f8fbd015904362b784d2815b3d240118099838e32ec0928a36803f000400f80ad021a02647b980410fc6088c9158127038e06dc1028a15180a303c9c884fc836f049c7b980411ece179c915818f036e28440f988d11eea2a9a0f9c7e305ee120c200875b1ece179c2cf8fd11eda0c5c3c386dd0d3e302c3ab8751077642d412b82491b4906de3ad8569031e181409f91210de6165418b912d118223247bf888b101a21f47ba81ab0b06140462240998002026402081f31e96412c099802b02aa04b40e38259036e33fc61d871b007a40141d588751efe416c5169253171506de2f681b71872448437985950b6644b464084e5145509660b483ed204210ac9aa41f383e630ec0208cff0e3608b455341f3838e01042f681f304b2097c2728c390eb61c6c0db85b50dd204cc1998281a17e4df212fca4b1426286416e42598082071c0f98c390dd20b748108427216107ce2f6813f22421bcc0db85b3062e23047bf8f751442139462d40998002026400481d7838e293a04cc0010be600242b781d7038e07cc04c8a4d14221c6c1d386eb225a10a44ff41f39e9605a400483ed204210ac13882f3002a29341cd8a1083af00240e381d72042286450883a71442097c51541d783ae109c52683a71421075e5108a0913fa10a41d3410d803e04343f18f730082054c0eb8a9f03e604fc1f683a31f660f9438a86d5054648ac13f828100762b446b48df30a0e37ba0ebc7e3038e2a6c02081f322421bcc1f685950b6644b455891591395043654d801f038e0434020871102a604fc0eb8ae7226a40146f3887507da3dfc82d8ab883af04fc2f691210de613340db8595225a0fb455b410d8bea00244e889d3074e10042108429084e272c4e289c907da0ba412d83c9062646441ab9195050902b661e8001003e02b43f1810d235a071c0eb822382d21c9c825846f256e188c80b41d78fc646b40208faf024e1b5c0eb8c7314ae33ac64d82ff09ca4ef466c84911d31075e3f191ad008218342f3818f0de6075c17b848308022a9c7078c9483af28945178a191c1d049e1f690210445043600f87e315d6071c4ea80091f4a4564020815313de2b4c3798df921be37ba056c001003e02b4093810d008204fc38881d71e96412c0158155025a09646818d0126c6325212cc3ed08560cbc23d82690791075e0208d01154e498c1164127838e0002056c01f15d22bac0e389d500120104388815313de13349b183ed1575007e0118c1b0046007c186812705f232f40b480ad038e008c51b8cb31fbe44842d98c9e815b06b4056812b8046071c51b412780460c343f2812b0eb617cc0c78605004646b46e7871105ca0c5c695813f22422304464888b036e16cc406887d194206ac2c18eed024d06568d682e4825733040928e5c824f140465540ad86860f0200fc023015a0c3465e81c7154e17cc0c7815f1eea109c38f88d111a6235446b88071eda20fc4388817062e06d437983410dca1bc4194812703560ddc0eb801e815b0c340568427154d030e09f8dbc815b008c65e81c7154e17cc0c7815f1eea1c7c46888d311aa235c4038f6d107e21c440b8317232e0dc40da86f3066a1b9437883010356007e0118a37196626047d292f1262a32a46578c9f015a030c86440018002007c09587e107f6477c0bb82988257008c60d801f025600020a2cc77193e32a46578bd50ec62552095c145025609cc0bb8023026e0c0c65d8023061a0eb415d936918be1b2c750816d995e1ae45ea412b828a) (ReplayFast.packedGroup 6 0x6aa030c06108ae2d0439a84570f960262030c4570f960f5408c800100c2115c1804061806e115c1ab839108ae046401b897f1586260c19984df02d2494c03c80610e4e06149e8820106160d6c1a8835f1fb611641c48ee105d609742bc82071f220a1a1c8c30102321f2c2f98b4115860ccc5538cbf0c0a063c26f80791f4a109c0af8f750e3e1d6c6598c9f1952234446985690b66221c36d888509da32bc255855d0a890d5e22b844282331f64199402fa6d205f40178036822b0f6c046402f8ade17d476a93151e2e0d5c40f811502320d7c90e874f005e185c30e82870386032c3db80a2870f05941c34381919221f45fc8fe8819b2fe49b140a985d60334054430b8e4e0e047a5816906160d7c57b43878e4e2fdc1c491ef1dc10d1e0118a26868b008c4f042018e4e080201ed2b900790d060e68ae4865f071c5b34313839a2b8a15ec5f50296305418942a3839a2b9a101c1c7144908067a58169070d048630190908207118456140efa7762b0a01eca9f072a2aaa01bc03d0fbe115c0118cbd08be115c01b803d06063e941ea87cb0fb20d14000403d806e05dc22b803d004603bc0818f5d07e2046e35b8ed882070fc40e283ac81df117c22b803701de1f5c0bb803d00460ffc0819369040205f408d839905ea079c15e824d22523cb40b781c1024206ec3dd8565068d046e0bb8895073a314a081c45708be00dc07787d707fe00f401187cb065e0d04081812507660e8447f8af516460b9417a81e71b9a17d498a820304a9040e01182a281df00f401187cb07aa1f94000879707e63c147d2830126d232ec65f83a10e362a9c62f8144806f115c011846308be00dc22b87df004632f43ec8fa507aa1f2c0008735088209ca01bc4570046118c22b845f007a008c3e584690fae040c825846d07e2254c01b9305023500de3b8818b031204a40b385a905ea00dc9c685f502922ebc20888ad1e1900de17a818b031204a40b3904b216a265c0aa91af006e241c077925a8237314c60e8391172103be08d812310ae03bc2b2824d262219fc3238b91024a2bd2236c18b02660cbc1ff8341079a0b949b1833288d3115c3e583d50fca0ff61fe800088c740ac561445f88ae008c51b845708be008c8158444875b2d0c1d68b1288c332ec1d68c1a88bf115c22ec0230885115e3e587dd089b0fdc1ea800087cb071c53843298592293a15ac1c7149908a60e289e4820b294c0e38b6882070ca456240fd81fa34bc5e340fd820a03f40818d2c837f017c3fe417b82a604ea01ec7cb004605ec22683d500021f5c3ec803d037e0ffc11482b507b717d42b78125266e164c5a042b58556373c388812516824da40cc8fbb089205ac0be93c902de02342bc81a51b1d08a63e5802302f611341ea80010fae1f6401e81bf07fe2b1411485f50ade4cdc2c982a2845330745628137011906fe1ff83d5000238bc1148332807b05ec22683d50f9600043eb83ff0046115c1ed803d07c902366e7808c807b1f643eb87cb007a27348f08f5d03323eec46e8449143606fc0b7871d1ff20ad201ec7d90fae1f2c0e381cd14c62a647ae81991f7623742248aa5037e05bc38e803d056b0b9478b91930a7a0ad21edc45702f611341ea87cb00021f6401183da856b0ad427a445787aa008c0bd844d0f9600043eb83ff07aa00047178443888628da226c17b0f960f54225c7dd000105ee0bd83f700460ff465e4445839a2b0a1fcd01f193d0b3612682038406166a114c125168105ee1fc83f704521cd43bc87e500461f2c22282e50bea15bc2f98735024a0b3498a8f17266e2d042de8c9f0aba32a41ab82010b2632bc5538c770c0213bc256871d02b61d7c0c892bb1a0e05ec02f8d0b171e0d7c17a841388264872222c3f907ee08a439a87790fca008c3e58125059a2d047fc82010e3a2a9a221c1c716810fe61fb8229004607d41fc441384aa093426d865901d90fe601187cb059b1cd4561904b03160f34553813322a60b92164c1c716c908a6011822905921f8c3ef8cbc85930ccc11483f919fd08a6114841305923e9452642c98046071c166902b0591104e01182290fc6104c16681c71f4a28da209c0230fc608a47d2902b146e0b260e682c8845308a401184130883008c3e587e30fb232a465f81c50592071c51b904b09be062c5538cb30266051c7ba92f711a22b0464f443f87e231da20bcb4320562b12114c023059a40ac1648229068a104e1fb8cba868b008c3e587e30fb232fc18bc3f10eb60d14553871f26d232bc65483d518ee06447ab88d10db602542fa93f906ae4c54099831705d605121a2d369195e32a47ae8c5f02e231dc1e284170322107c5468cb2859b2d8c3f18b4085932b0c3f18ae0845308a401187e303e90af622880d708260b340598ef884034da40be8c5f14ca05c42278c6303be197c1648201057a05ac36482f503ce15e41a2438786a20e1a20bc7270ade17d449987071e2e1354770441381ae357a205c783023621b443980bb110e20642ce406380c62102204d1dd19e106de092832f16762cfc59e875b036d10162b88c2a836f06dc1ef44038bde337a1fdc5b50dd217ac24543f59e721fe21f2c3e514750f9e51d8a490eb641ac7ac83de87b70f6c51c43e5839a2b1a1efc5eb25c50f6e0e68ac487b321642a443d7801e449a153c2171c3d)) (q (ReplayFast.packedGroup 6 0x6449969014848b07345674239806e011c01791ad041e167c2ad83911f7a0c4a107c3f7008d064e0c8888a82473d943a587ef0e29011e01b8f49008d044e3838193041d011e0118cbf05ba0cd40118037005e0f5402380010226048c11c824502f6183430893910bea15941a4424586060eda11cc3af038e09ca089c04707fe0f54000802305ba00bc0918c1b04be4da48ac8f5d208e05b43658611235a32cc12283b7197a08aca0682d10de6044c0888b8f015a327c65786e11d0608e46b0425f8046011c1ea800118360b7409183ff066a00bc1d780ab04be184411581650c1a1fcc2a785f527b632cc1a2813f197a1bcc0568c9f0bd221ec43f8867101e142c2e581aa868b008c2ad93d324a205b417d87c5039e35f212fc1cd076d048e0918cac808f0b7419a8023006e00bc023825f09be0d141a9939122b232a41a4cb411966063c3018023197a1d6c553871f02be15a464f8349195d0d4e023825f068a11721a4c5b325790d1601b82dd005e18445d5822b20560224088856701ca0fc422a425f8046097c561420f8e0e083a12fc303008e008c16e802f022a4da48ac91ad158609160118cb30b6e15a43018023154e02b464f8caf0e3e056c82e84c6841f0b7401785f520122c043ab4193805e22d490e84db0ead01ce055806e808f00dc01787270eaa1d441a9835f032605ec0b490271e9e0e2412280470c36083c282825f09c201cc30485d106e5064e0118ac303260c0a197c02306dd064e01b8727005e1d441a98171071204549b491591aa24d6a0bdc60d0ba2456480b8fb302d2494c9f34089805e0222091c7cf195102263088f4f20560d7c9f8403782463ef40bd812301120024020856905ba00940179159006e064c9c88cff07e6334c2f4887507da07f467883571921064e1fb812282f70b7401b8ce2811300dc0448a4c8277057c95d4123866600de06e8036818b15dc0118139069100de01b82dd005e0cbc1a291590012010409d80c52722064c68186e919ce335c37087370cda06c42038ba8818b04ec572832f068a0024020817b05ba00bc8ac813b006e339c012836b11f221ec433887510d61244374813907ee0bdc38881531bda432c8408123018a15740c9417b82760cbc1a2800900822bac1fb871102f6310a09dc32f068a002402082dd005e456401b871b0f9a04ec3089391070233542a78cf3095a0fdc61d878121fa06c43368ce0827700dc3e68ae3065e0d14004803707ee054c38887cd008204ec61d43458112457401b432f875200da176c1530e2204ea01bc03701bb00bc7db403787aa00041fb830d07aa00041fb80dd07aa0b74017806d006e00bc0ca41b78d56104a01bc75b066a008c2bb83fb25c604e4464887d05da00dc8ac81b685db008c55f88f922b22af206ec3d500020fdc1ea802301120b740178335147a28cc06e802314761d6c47288e30ad215dc1fd92e30dd20f9c09c88c1119210044e68f7f10fa4e0c4b485e9068a1ac4518818f18de2f1451a42a389de15448764089805e46b417682a301120e1c11ac2dd005e08ac0b291a703110226176838707b60d6c1f682350ef20e6438883d500020cbc05582a3005e18442a7860d0bae010417681651b5e20240c2808907be0fcc2878cd287e71de43c043df8efa2a9c61c8c9105fe361a1edc39906b60a8c17680f1005e4d7c1c38391805e2eac11581650872253c0c24387838e2d8a197c2ed05ba338a151c2ed039a2b8211ac2ed06b60b741ea802500820a8c7de8d05137233a44dd80ab07ee30fc09f81c716d248f411a8c9718e2055e0c8815720290a8e1ad82ed1f7a0a8a176c35b01e20f541c38fbd00820e4437483990e2200043e683ad01560cbc017861100820b745d5822b02ca10e40c28189129e37948d3855b05da36521d6c2dd19cd0e461ea839900020d6c1c38041072202ac7de83ad247a30ec649819116e10eb60e3830a87330fdc1ad43919f7a0b741ea8ceb07ee0e04000438786b63ef41c381cd05750e1e226835a87031f34672435b866600bc7db802f235a0ea41ea835b00460e041f881c705ca2d0465e92e9006d0e061ea83a900010d6e011844486af06445e2425f9f661c9c0b483530712482412f43518e4e2ef219dc60109790c5e0118cb086172d8c5b287cd16cd0c06391802f0ea90b762fb802f0c190aee57187cd15c90a1e0e38a6a840f1f3416e4201838a278a0c9ccf30f9a33d208ac02305762b0a081c5eb0805020676a8f3b00c30184040409999262d946728cf319aa33e43b181930b66124436d885c80c301140248f00805f008c22b802f0f960f5465e87d707f900de1c083de805f00dc39a877908ae1f2c3f28099158600bc0308103183604dc0e68115146d01861f8802f88ae02645618779006e1cd43f280610f960ffc63b88ff05ca080401781f48403115c08ccac3266e07d204cc4570ef200dc39a87e500c21f2c71783ff18ee216c0668cb2806f0f543e58457023200040308333197e00dc56181cd146e3e9418b403788ae046465f875b0666260c4bf83d50f9600042f98061006e015c42d8fff1e9e32cc51b938302660d441af8401070e2a9c85c88d111a623544038fd11eda217c4389137013232a405581ab07e20cea04cccbf0bee407c98b860b193e32bc2a785b3095a130426483c50fe631dc0c883bb0d4a) (ReplayFast.packedGroup 6 0x17542b391012179011e0448023006e011c86e835f1e9e2d02023c17700e6008c01b82dd005e32ac4c28a391686261c20b80ab008e4004308822b082a47c42b98bd705f6314c8d381f31721022687b811500e6008c65d8089168101ce0178735032a00dc7dc8073004600bc0c1812b27224564092806d193e32bc151843e825704ac039418380460b7465440738e6a00bc0ca802300e62d040178183005e456401b900126d23ee4111412782721c741d081268447008c65e8ac301de2a9c6578c9f0dd204e438e812782b60cea039c023168200dc16e802f022a40ac2d38611045640040938073234e008c4c1897f082a47dc17d8aa7078a2e3c0e781f283271cd458a819314cd083e01b802f1c5e3edc1ff41b980460c5c6358ca2832705dc2bb82ec8227008c1c640c399be1ba420240998e3a057c0d84089805e18442ae915905ba00dc180872326ba17543e0868d1e9a174480080470c523bfc36486170cfa0bd40f3881c808f0e14306403785ba00bc1ea8037008e06e404c8611235a153c02080250226083c0008ce70112063c0e280c30aba340c67a84910ad213bc5728f650dba17a443a887b178a219c2844123838e295a044c3d5005e0b74023808903720264089820f19ce46b40208569004a18445b68b1f027e36f443a887f101e0fb459c875f03222f140d58b5b015615745284113805e02641b580c38132022400f8b66813306e401b8047005e0f54089820f000218448d680410326097c0e280990eb608d42ae83ed01862b546178c89044604fc2108123154d030e0c785690be20a8c5e280c3181508d61078113008e00dc01791ad0082064c12f81c5047206e450889cf027e088c6de8aa710ea21141f690151451048e1228dbc818721d406140998226011c01b802f235a01040c9825f038a063c308854f041e17c411c81230372022416e82350aba0fb417b8098848b0f2c43a40998c06324c6798099048a1d8c21084ef095a015c053840a848b12442d9824515c508d64e98a15044604fc5118dbd10ea211480a823484bf064c0c78047005e46b402085690c220f5410781130be208e40918a3f0aba0b243ad8c23199604fc379825e859306e40918cd484bf2f14402887511820b240d54193808e00bc8d680410ad2184410781130be2048c30181b901122d2412f855d16ca2c645ab813f09de36f443a819307da2cca12fc0890472278a122cf650dba43cc67941138472180c0dc8037008e0b74017831304be044c52080090c2201042ae85690b6607146728c29159e336c09f86f3044612b48888aa7060621d2089c25f031e0c4c11c8603037200dc02382dd005e0fac0898041004a15a42d98611038a2b3c9d48ce50eb629042ae8c85154e336c21082448627048c16e8cc686071c7c9a042458e3e057c2568889110a4aec40c88d30a564ad211cc1c7047209140dc8089006e011c01791ad008207341078a6b1632088c09f8aa71b7a21d442283ed202a2cca12fc08905ba2d4211cc1c7024602245a441b99e9200da091c1230472097c3ad8047006e00bc8d680410ad20b74012935f0c22456404483d513c6290452189cf031e3fbc5e281b90266201443a88c1142206ac37982c98f12141c2c1425f805e00dc7a4823922b2293a11cc2450472048c30181c70156011c01b802f235a01042b4935f0c2217cc04483d516ae29ac2778fef02660fb45998191032620140d5424581120b740e38b508473022401b8f49059106e67f7835f02af1d5c3a884e12169048e0e68089005e456410040e396a2071c5204089806e011c01780e30372022411c8ae48113055c0dc80e3008e00dc7b385d71f0e00bc8d680410b3e153c7de8089048a20c41078ae520562eac1158f4f0056010c8fa84730a762dec39287210246335a122c089008e00dc017821f0b3d02260dc80e301122b920c9c75f03250226023802f175610e401b82391e9e08ac8d6859f0ab602244a741b981c6011c01b8f670bae3e1c01791ad008206e410783ed154e32547b48c3c83733ef46814157875a038e02380371ece175c7c3802f235a01040719159041e06e40ab823906062a9a11cc59f2056044411541578372038c023820f006e055c17b8f670bae4da401791591f0e46b40208aa70e3e056c11c839b19123f4c617423998463f4c63f41b9841e038c02380371ece175c01791591f0e46b40208fbd05ba097c1078037008e3d9c2eb8f8705ba055c6428bc11851055e071802f008e00dc2cf891d03723eb2071c047006e3d9c2eb8f87005e46b4020823901c6083c0ab824514222a9c51f92f51451091602380e3048a48f44e74245841e038c02380371ece175c7c38a11048a2a9a11ac3ed1459055e16e8a4101c708e402380371ece175c7c385e70ba200bc8d680410b3e3ef416e83d5041e087c41881cd04be02ac5538303247a08ac0b282d11e9e08d436b853b01c604cc2d887250426055c2488d8d1b0a0db46ba41579846055c63f43039596194454d8dbd10ea211480a83ed1569097e6728aa71852331c567813f0de648f48888c8517e221d211cc047006e3d9c2eb8f87005e46b42cf855b0472083c1c88a11154e273c122cfd307da28a211cc047006e167c2ad86031ece175c7c3802f235a01042b485e705ba083c1c882390eb62a9c12281cd15362b5427783ed156a)))) (q (q (q (ReplayFast.packedGroup 6 0x33645a6876326d214a466687990db620f219fccc916aa017c9b4817f19ba3f2c3fd42cf80124564782901f0f96174c19f8aa711fe0b3c672433f8aca3bc419f90d2859f23fc0c88d0319e61d8c167442988520aec8a0890f15c510a63ee91590c1e2b8c55386e915962b3c21488f885ab11041d18443154e0b546494443957621dc55c4441a2b21f2c55a8139154e454c649443f9566275a214cfdd0e890fce1ee8000807315bc2fe86ff23ae38143b389910f36463c98c80390d521ab487f812906d908a61f783f307c200043e58945045108860f78007004a17d411083ca882f071c59a43f3941628bc51583e907e508a620b87cd0451105e0e289e88827071459c44118b021b3c5e8440b940a288c2cc8a52880f071c530440593be07144e54403945a071c59b43f787ee2a821ffc1c5163d0ff621887dd09010fee4fa89ed13f2423c4fb43f78082054c87543ef93aa274c4e883ef07e71f3400043f1838e29741f48a6e87df271c1f489d285b70b6c54742658a2a09921f5c1c713f10f9e185820d838e4572028c20d04163c9433091bf00a23c021efcaa7139e280c52783af14a10f6e4fb801b13d90f564fe842913b90ebe3cc8425108642e200dc3e90001005e4699114801f006c0078007002e0eba1e5c49b0109039e0738702878305a439785030f190ede9e68692875f13ac93a43ad85060a3413186ae87572fac2cc8b9e874719b463f408b851a0a240f888bc80230044045422d82d21c9c4cd838b1e963ca41168ee087371ba410342e3804a0b8a016c147031600b401582ec840f0b4c0d3820687333c2c1e0818a83a30744752413d892615f209ac13502790e569a18c9e872329544238a2083fb325c60681fd1ed50e365158a2f05a628b21c3c67f091a46ac9ec43858c3a18bc492871317fd086e10d8a1507c2282a10dc3e904350e0630b91cc86eb47dc49592a886e7078c30e81dd0c5e1c3416e436f8c4224a4192421b8436295a1b6c72509650dae7e98c7086d31bac103436780462abc1f08ac686cb008c65683e118e90d8e8df912886bf069c169435b804a4d1a07dc0fb01fd0d5e1d983a117050d4e1cf91ca86931d7c91c88d1068b201c7e88f6d030d0cee5158f5714410aee15d8ae080a709040294325804a470a0b0c025123d030e0b080c2862f0cdc19241d188ea0742189c025177d0b9e01282e68607009489e42d98e420b62180c02506cd0bb6012836885bb00941b242c9804a0d8a155c51b07450a8e0129370852750345b7427f8ac2198a0a7c3ef029d097e0128558848b3d2c34e423d87c21d320d9c0250365084616e8210847315d42ef423580562dea116c8bf2405088e3928896841f009452241f9804a4b920f9c0252465064e1f0854a804f141c01340e58bea3caa070c0e502fa0382018c02503de0da40188282830f1d6c012819107c239c47a0913707760bf436e869f04ae233a0c1d1f7041605bc7f94177804a11ea095cae5084a2a3a08dc025119504560f181e109ea25ba02ec39f190619b402e88b7104208f2071d11b20b1030e38e839f03f20dd204ccb7519062f82023cc5d18ca119463040378ad217ac443402f8266052c9b18040804b00dc7dc8047006e0264391916305ba00bc08d82ab174642f4239843b235a3d9c30890dd0eaa1b0401280410ba2153c36e86671e9a1c5431386c90aba156c29c8f210b62030c095818b00ae038c2688115169104ae0b1928703021e7c14940c38132011c017803702362e8c7b385d10e46184415590bd0eaa3d3421d91ad21ba1b0438a86270d92156c790853d0aba11cc9438f5505ba1a348b180c3052609fc07e80c5818a278a061c3d7143e092496d4099806e3ee40238177001201040179159006e458c16e811b05564a1c061809927220aac2b48b6318721e046698aa719e2181409f85b30bd2057c2568c6b10ea3adc4404099805e0b7401b804702ee046c06182ab250e0024020915922c64e440958781154e2d9466a809919e504ae0bb802f006e011c9c882dd0236030c1559287001201048ac9163154e0bdc1f6812b0e3a057c930839b185e45ec64440c399c60aac9438009008245648b18183030e4c6c0618b9b185a31841d59042818700940618c29154e04fc1ca84b6830f061c69341838306064a0dcc71d0459060e0e28ace82ef00bc7db8037008e05dc5269163070d05de023802f235a046c01b92570082458c1f68177030628445538a2922f6278a0c1ca15145a45cc5114177808e0fb401b9163154e071c095cb1922e62cca08dc3f7008d04560e38a3e81bb124466a4089818a022453540c5838e07144e74089839a278a039c1c711c5011e06e8037008e0aac01182dd005e0ffc79a8073125e02245d190bd0ce61004358860d2722456430885f50a9e2d040c780c51966008c60d8c9f0f6632ba089c023183e32dc09f81b8818b313c6538c9d133e2f4a046c023260609ca044c92f1e6a008c306939122b217d46e782e5168232ec6548c9f154e02646574073806e011c1ff80730aae1172039c04707fe00dc0178073041e1172039cf350046046c0ca80230aee03140464047805e3edc0398037005e0224023860d22b217541998301217a43743608f2106be42fa023c08900e600dc16e802f008e044c86e86c10df20d7c46f8023038e183430888e311ca) (ReplayFast.packedGroup 6 0x412c01281690606003405f810507c20ab407d8421083e2c2207dce9b1a460d341c18e43083a0a9a05fc417145501260098f4b001e012421a8437017e010407d8329035f0f9c01740fb809210dc21a84011e9604cc20182d304b22ce205fc013004a480482581690ade46b405f834d08ee06ba024cf4b004a0c0c23f87cb001a012401783288093003407d8b32801b4f5c7f1800c8027004c5d280250026005424287dd0f9611ec2008049001e06747a781bb174e00be1f0802e8377003c0098b86833b2bcc57d8afd0be60f841a4800080272a9c0078049033a2d8c0b29163259a004c21c83750a523d3c01281f7192206ec1f08cfe8377344471c83871c8e08dc1188e2d1bfe11dc78582771c9e393439c8e48833b003c0ce816522c64b3400984390a520dd40dd8aa6805f00bc00041bba05605947a78025073e07dc6878e39070e06a471e8d710cda03a480f8c7f07c23352074d04d234e06ea009cf4f205600ac0b28025209e4e0c23d93671e7a175c00982e9063203a20cecaa7001e01240ef871d073e2ccc0ce830b08b60ba45b283e1121e0744000419d801e01240ef8b33004a4a7421d85d125522d941cf83e10339077e012847b05d22a9c5998b65073e009418183e11a424aa40ef40498092082a0ebc1c713e1012602482b4834b294c5158a5506760e442f988d1068a284a024c025001e0124174847b090a100421d87cb03ae110c0d28041016e080a0ebc02500920ba424287cb08f610ec200800f03ae01040d2c1a50002071c10d41d783ae0e7c38e890f016e09660e38a2e83a306940204049801e01243e5860d0ba24aa455380fb038e0094527839f07c2193450140fb838e28a2024caa7035a074422d802501f601042b792a9009103ee1cf871d04b2106448781c701f6295a12cc1ad08b6104474d81c7034e0e320e8c1ad043a0b5c012929d06061f749ba85d100824aa4553839f03a239040d381c703ee454c502421d804a11ec24287dd08b5085e2f98348802f0e7c1f08298801f0fb4810923d001e15bc00b842b1f3a0f0423f87cb042e00045b283e91631085e00081c7149e0fa4508420d81d6156c1d340178a8e003c91e80170616083400a8afb034a006c577420da47a005c5b1923d0a8e005c007856f204246b405f92a9035e11dc55381df960e0e7c8e58b66835f17d40d2821507320aca00bc547001e0fb400b8015090a1f2c0d281c707b506960a582bd04423cec86c40bf8bea02fc78b4017a042151c00b40bf891a19fc1df84db16020f343878f948093012400fc1c71405005e15a81c7154e280c2cc883f14a2005c527400f801e0abc82582591e960c449d6400fa47a003c5b1800f008248f4810801f002a151c0d78b66803f003c81083ed08f610c4200923d15f201045b380bf016e2c2a007c2b5247a003c020902107da007c2a3820d002a06940ef81c70439069609182030e3a0e7c89c81a5034e362a05bc0b70a5d007e020847b080210c400f820b838e27ca00fc01f03bf071c55380fb873e14bc52740b7873e2a9a024c39f03ee108c71d400f808248f48108049002a003c05b80fb03be2d9c5b1923d035f2c1c05fcaa7073e10942978b64816f003c91e80b716c6010491e85ed0a8e0c2c5b3871b203e1a0486c8133035e1ba45b2400f817e0ad4810923d009209d43f8820b01f6077c959826b008208340ef8015247a40841f6800f080211dc71181a7038e085c1698a4e842f1034091400f801e1d6410b81c7043a48e446888d31dee3db441f8fc50815087621383d4842f048c20681a7038e0a6c50341ff9b6a369c10b8d9a83bf0fb42188771001d03ee76b9171031502fe024826b002a010491e902107da13ec05b85471f5e407c23b931721b20f2407592c3056a19fc2da818f038e11040ff86e9017e295a024c3ed0092187431281df03ba0dcc5c6867b042a0e12024c3ed090a1f2c23d84310802010491e9021009203ec5b38b630fe24acc10e844d031604cc76b82d315f2278c27b8b55258e2d3210ec71b13c60e6c5aa8b0b009e2d6207dc049008203ec15a90210fe2082c91e92b307da11ec20083eb089a062c0998ed705a613dc33f821d0661113641284f722e10fae38d902107da12143e5847b086210041f5813305a602f40c7844302be06d440c88d90f5e071c1e94443838e288a1f5c3ed08f64084200818502b20e6c0c780bd036a204c41f8ba7038e102a07dc3ed08f610c449c804907da12143e5847b0862010407d813302460fac206c5b50dd23fa477b88b1203a080a07dd0210fe248f495983ed090a1f2c23d8431031645c413081c701f6295c4fc8a25073e454a07dc1a7038e03ec503418d8e361ba4977906a809302dc27d83ed090a1f2c23d84310802010491e9021203e19fc86c813308ba01240c4821d02ce082a024c4fb203e4c5c05b90d9026611742fb860b0a9e19fc02b925f002247d48d78049042a11340c685dd081a1c64221845705a616d45b280bf99aa2a9c67980bf149d117622e833105a62e9222ec2ad250a110a226c1330d9619fc07380a703e20d54137877507a219943ac871908861eac46988d5107e1fdc2268457856a2d8a226c2d316ca2e9c20580bd12020422221cd030bd60ab437481af0d02071c4fc84418cda290480f8a3e867f1f2c47f8ba6837f15a40ad833f037e)) (q (ReplayFast.packedGroup 6 0x4402e801f002b00340f382f300ea00542fa82211212166c32a865900c2093200ac00d03ce0bcc00a8e2500d200a484481f917c900560f381b3210a46fc00a90892692129c8944075801a079c17980750442407c03ec5f5004a13cc1db808480eb00340f3802505e601f423e8eed010e38949c380750105021e0f381b30cea470476b83ac80fb079c01282f300fa389403a8083270e10b412d916b12fa0b8a041c6151252346c0f9407d83ce009417983fd036646fc0339129085a45ac49884a680cf19c401284d900ea346c0a884f1175a04a42d8406587fe0fda00fc00d05e6009424287cb07fa11ec217805d003e000202ec025001a0bcc1fe923d2042121407387cb005a012400083e91422071c58c405193660b4c61e404983ce04c499d912900fa4b140108261050a0a0c3e3929325224e1a016c06524d9009e8f4800c802f00340f382f3064a161c93d825e802b0bb409682dc802700341798270800b0014371400f82960912006c025001e004c00a800d08f610d453f4013804a003c00987cb001a11fc21a80888027004c007800d004a48040138f5d086a05c47f18f8702ee07047b385dd002e1c6430583f527b60e0c17e802d068207345718a8f00922ad2016c02d149e280c5148049883e0bc488e402d940e27545178a5714aa0f841d98e391d360aa47504027801a009c0e68286804f0034062401f87d21e8200bc5030715004e00784370605003e0068025001e0054008848508f61f2c3ee84010026005c0e683fb13ee27c44fc821713e9005e006800f002a009423d842f14fd004e2008a87138629dc54485f3217223444038fd11eda071c52c842f14f2211c0c38a74801f0094006800f0026005c1748011090a11ec3e584010872012400f8027005a2aaa024c017004a0ba423d8439080212143e580110026003c0068049039a293c0d2871d00a222bc47b8a111452085c52840519efe071485c89e88093009c1a5802d880e0f941f08001042e0d3a013c9cb13aa274c1f782170349005e55380170026003c012800d073a00b43e591ad08fe127c0fb8027039a0122013c02524563d9c5bb802680934574526402d802e003c00681cd07bd005e5538013001e009400680170f960aec4e791ad08fe12149158f67093e174495481f7004e2ad45718acf07c202ac6b982750fe241046a340279c7206a40d38d711132372200bc025139e0b6c0138ae1156a2b8c0958016804f00947b987e324563d9c23f85d12552127c0fb8e4f0352069c6bc88991b95004e006800f2042004c01280270f9611fc21781cd0401009e006800f2042004c0e6800d001e40841ef4013804e004c5534027804a1f2c0134013804a004c3f1802788fe10bc4174013905e10bc48e818302ee0b5c4e7801315c20d4c5474013804a2ba4549839f03ee017471c8acd0352069c80f8d7123ce3722007c025001a458c2a387dd26ea173c0078013003f07340e289dc8027010409c802508fe0e740e281cd004a10144f383cf07c207dc71c80511bb5003e8b1882e801b0034007801500230094400400f801a00943f1847f001e10ac9d4400f804a00343f1848505d20b5c23f859f0a9e3d9c2f385d124564aa407d800f08b6127c7a78165205608ac07480570056010c05d93db01064d7c0ab8a7b0dba3c2c145869f0022293c67280ab02121fd4432850d09de33ca008c011002602ac08487f510ca3db428685c10f1213bc1f08c8880270c746428ce719b60f8435c8e4a80232a9c0fb8a2907a60f84725400f801a3dcc07d8f670ba200943f1848505d24aa423f85d70baa174c2cf922b247a039c009801109764d7c7f781570d2a4b0c1e8826b04da003c0ce801f16aa2ca45ac89e7015607dc0608d62803f1b2c2218123017a07dc4738da31b42358c35a8026801f1f8c91e80fb004a1214174800f160e1214174801e801f00943f184851ece175c2ea859f1fde055c96183d104da003c9af82e9247a039c00985d1255200b40824011804a087c0088066802700947b78013041a0122008c025240a021c96183d104c600442d685af074a1534790875480230624111802b00223e3c0b940878ea21d5c2d587250cfa1b1c2a64067a072062c0c2875104f6021c1d28e20805b00943f1848505d248f40738f670bae175490285d12552174c2cf922b00ce4d7c7f780eb001e02fc93d827d04da02941e8812d25860c6c0168020817f071c05f400f84d247ec00740bfa47a121417480eb1fde039c90280c709c206043ab822325860f441318f8f017d031e24282e9247a03ac07390b5031201243a8816323b602fe0b380c7017d059e5078a1d1c6a291a07dcf670ba200943f1848505d24aa42cf85d524561b048b187ed0fb642f43468f4d0cfa3f949af8fef09c23c2c07d8167033b2c2c0e38a0482cf2d9422180bd03ee36746cb822f1a6503ee07d801f160d03ee07d810593c62d5c06080be81f7071c07d80bf83fe0c7405f40fb818e290a05fcda30efe367a043d3d120723fbc043832d104a09ec18981ef113e4a441454049a7a248140c590b50312051c3a8816700424b0c9954013935e3dbc10681730315003e1cc87570ea2092485a400d801a2e9400680150026003c0bb8401086a10dc0128f4b090a1f2c0ce8a81005e075a006c013001e00949008049001a10d422b400d9e96) (ReplayFast.packedGroup 6 0x3c54f40479a0a003c62140319f4a0012009c7cb0802004c00d8068802f18740ee862b02e9001e003800505ee004200ac18f263d001e00282f72266005c6098017002a001c00282f7095200242ec8fa500820dcc03193bd006233fc5d2867f19220f846698ce3092239d474e82371d8500c6002827900120dcc2ec8fa505ee11ec20080d5095210b409888ad004215e41308283051207c494887750d5e0d543478185014a056405d80cf16c6063c0da881510e2138a00bc015000a0bdc004847b0082100400b842b008e041c018893b05a604e455a403180622b92023c00505ee11ec00b842b001201042f685b5080200542548fa51e9604cc0238b651a06324c82d88d11dee15f406e8ce4808f04cc01782d3192901160028aab15720e7c214403191fe104a014d141157624445564017802e001400482f708f6100400a810700821ba4103893d16cd007e9428b8515120e847fc4017800a002402082f708f610040038373002a17642548fa500c619fc00b845b003e340c5d38b65277a00a482d88d311260f8c55340298746312c0cd839f1d5d007e002800906e617640318041003e2e1c05b8c94803f001400480410dd209e47d283730bb20bdc0178193030a062c17e81631fb6083c180857904ba49ec62a4017800a09e400483730bb2018c06a8fa5095216d42b482f708f610042168131115a00842bc826105060a240f8869f25221abc3ba868f06aa02940c280bb019e056400b915116ca18140c781b510262054449883f110a21c40238099075616642568b96802f17b4374888f16ce063c0da88111dee3db42618fe8802b001c00287dd245d001e00282f7090a001417b87cb00121f7423d8041002a005c61f8b1b00020f84606842b000e23440e281a71dee2a742548fa5184a36f46154017802a30ec00280090f961f7402082f708f6100400a801700020d7c03240178b6a00142548c3d05a606340998280802b1f743e5800f003633fa007c0050012010417b847b00020f740dc801b154e10ac649400d9ba60c5c19c83231b7d00167de8004800f30fc58d8c031eea3102002c00d05e6004400682f3000a046c00f4005801a00140f3802505e6003c00a801722c648b423d8439004e15bc00382211e2e407c98b81b7258a00a4859817d07ae41b432b4017801a0014179922d002a003c006800503ce0bcc0188017000e08843858084804f079c012836f00524e1c0d9806706c5005600780150009003e006800503ce00941798177001e48f442d816508720dbc9e98028801f00341798005245a079c013800f0105009e00682f3000a48b43ee802d004a4084073804880271f2c22540058026001400682f3004a12143ee87cb000230ec1ee8c92802700341798013003f00141944013804a1692002c01f235a003400981e705e6001408d801f0ade1f743f18221000e0c3c013842b0866003c0738f17203e011496290b311664b22013c02523d1004e00f91ad001a0bcc002811b004a48043f187dd003e17d42b78005004a003417980e7002601448cf802700ba176c030916d03d607a445980751dae1a4c144835d04cd01d680f9317213a4b2403e405d9e2e0394310872b00ba07a404080750ab64a9a040cf790bea15bc79d9317052a020403ec37f04a5009e012802680c317d40038061213a0b3412a405d914617d4003806101021aaa028c0130fc61f7400f8005004a0034179904b1e9605a40168149028644bc23d8f17258a008402281eb047e014479482a50711014678b85f50ade009490e874f0a2a144498b80b1051202842f283430c421cac25c8234808b1f7400f85f50ade009400682f3000e02c41328283227648741de8376803f0034179801f245a00341798005023601140129200808b1f8c022800d003e079c0098005004a0bcc23d80512506133c0fc9271237e407c84486aa80a30bb416e8d1b06fa0dec1bc802b20a101163ee87e3001a004c0208005004a0bcc7a5847b0266100402282d308ad011615681af1929007e012800d05e612143f187dd0f96004c0028025001a0bcc23d8401086a011400f81cd045101163f187dd0f9601047a5813300360142009c0130009007e00083f107dd001602e8005001a0bcc9164005803e017400681e7000a003c2b782f30fc60884003830f00fa3c5c80f81b712124b240229088810b021403e4017801a0bcc11087e303ce003c90e8325002e18840768908810b0c3c2b781e705e63c5c80f81b712120b84964407d8ade079c16481611e7604bc9648908801f00940074005801a0174179922d001a01740f3801f004a0bcc3f1836f010a11ec21c8029270e407c0d9800500f9021602e801f0063020c00681e70fc60dbc01282f3043a11ec04291bf2382021c8448f110d560ae40188d1a810f003417987e3004a11ec042901f00fa3b5c0f682b905cd02160f382e303664b02041c7e306e600340f3802505e64cec122821d005a050403e931702fa00843e3825d05cd01f600681e705e6097c93d927106490176012800d05e6017424240758bea15bc01280e51146189c369927b0146043414440078bea009403e8007079501a61f0843f181a0b4c608405d8fba1f2c00f801b00b901862b780251e76161c2ed928d240e45b413385132399017600083e1181500a69c386790c760e0200fc00d05e6))) (q (q (ReplayFast.packedGroup 6 0xf7463b8ef31eba0f140b68aa7084a1ebc0dc88d505ca21c499b90c9195100c6002806d0fca01bc199830d006204940ca82f90c2209cc5d5822b080204440ae82d280631c6c8ac860f024a0654374803126d2008c65480ad193e32bc7fc81b1095a05e42a8905e80632d245a08b5107623e32017c7e30fbe1f64021806c8057008c017803f00561f747178c76805705943e580310fbe1f8c65f897f00da31dc7ae8f3f0fe64894553840117aa1c7c83488d510e2010c0988185009240ac015806f016232bc02784c107f232a2021c7cb0037006c022403182ca1f2c0028cbb197e1f9463b871b0bf206647ae8f3f0fe648943b5860b154e100405d854f006201140dc8cb30ade0c2429b84ed195e05b4855853080631fcc5ea8f3f080217e40b292251eba06644bf802505de04c4037902b1e9e010c015803101621e7465792c3009e3ba43568ca8807f008c016402f8046000c016c0051681000e3e580030fba1f5c3ec8cbb00da00b40228f4f10b604cc9b182e4805b1d7c4bf8165007e2304464884510fa401465985f5209202840e18aa7113a2f52001c7cb00060fcc022400382ca06443e580030fbe1f8c26f818527a232fc4bf806d205601240548cb3026600ac30187630be60f8403784010ad200b446888071fa23db444381ab07761e1c27680a70156095c34f8211195100b64bf90b920d21eb4553871917ee02640b6400382ca1f2c0018cbf1a021f84681802f0309000e0c883b50f961d8c0018005197625fc3f2858b05ca012c5538f5711a2234c4498057193e320c01640579832407c65786db1951012e2c582e50bda001465d85b50bf2182c2a7871b12fe0594064904b1e9602140248057026600ac5ea806f0112447419e82fb039e0efc46888d51dee1fdc2bf86dd009634641a681a9042a38c40848d7b04de0a7405b404b8e760e5460c901f009605b473740038ec600943e580031f3a03248258f4b01060b941658133005632ec4bf87e50b6a17b45ea871b009217e420f87ab0c1623440448ef705f6073c1df809f0afd000e3b1860303220ed43e58aa708363d5c46888d31fa23bdc449883f03b20eec1dc8307060a001465d897f0fca162c17285690bda221c0488689000600b619e802d08aa02a2001c5ed0b6a26040618c83203a404464f86ed0cd6407c0018135027a32a2016c16500e20614016814101c23e9c00e409f813e39a205bce5b1caa1cec72c408b8d2e008200fc01f011502c600f80de8153007c9c140a3803e02a2050c01f032d026600f88c28113007c1494087803e09fa042c01f2805020e00f880880c7007c0314081803e034a03ec01f029d01de00f841480eb007c2bc4073803e19ba034c01f0195019e00f910080cb007c7c7405d803e3f6a028c01f0e51012600f8ffe808f007c3ba4021803e18c200ec01f0041004e07a806e800f008c003800512a2011c4718049003a0014012895103c61f5c3ec8989130a4b741f486eb17fe3a4c5c681c70026242c4b182ff0229012600288e3039a23f2023c007000a25447d28fb900ba007498a87d917f9001e002802312a200940f081e3000e242c02387cb00020fa41ee898912de06643ce4047800a254400ed1ad00b9001e0028023003a2614028804912a2001c4c485f9033e01ca00ec00500462544012801d0016011c5ff81731e921f2c00d8988808f011c002802312a217d437f89891fea006a030c0b90515017601281dd003a002c0f18155008e07ea028c00500a10126002804900a3008c4c64049803e07840f1802508020f24002862f0c56007400580190c3a008c4b7841b0412258a006c00d064d011e317861d0e2a3d2438940458046001460d40418c2a466a01ec02508923dda018c01f03c2448a014c1170515007e002801e804f091c3aa401f8046260a00bc5191dd5004e39781690e7e3f342278023130a242c0e388e3002317d40cf400f804625fa003c3e906d100167de8025000a0bdc008801319fe00140048041003e04e42db82f7000e455421e8439086a10bc0688031002e01440098011090a003c0138d03035a1c6c1ab802903220cfc16781bf18d900a600f8005000e455421a82f7087a10e421780d10062005c028801100121214007802700260d5c02082d51715007e00282f7000e455421e8439085e0344018801700a200440048485086a003c013801300822b9c0228a86801f004c002800900820bdc0038011090a1f2c8aa8435085e10f400f85b70052003c0fe836b187d003e01480050012010400f813905ee001c8aa842f087210f40688031002e01440a9801326d21b2c24287cb086a003c01e82431bb900a6009800505ee001c00884850f96455421e8046803f004c00282f7000e45542178439087a0344018801700a2004402484848027001417b800722aa10bc21c843d01a200c400b8051001201040089369090a1f2c2008529086a17ac0098027005204e400f875b05a601741a288d10811017662483af1711007e00280090082004c0039155087a10bc21c843508020bdc24287cb002200c4068801700a2009c01481391a02007c9b183b305a900a60148ae1016e24ec53c402995d200a45444013800a0bdc0039155085e10e421e80d10062005c028800900820044009848480a33d3c81581651ffe4e6c03b89ad02160afa024c7cb15ce) (ReplayFast.packedGroup 6 0xa241e88033164a02e40f380351e9e01fc07b81cd06cd00e61468285012e0f0c76b82c880171c8c3d4875505be014c14483d1164a008c0054029a6ba175401e87d91f5617d42e880370082001400c90dd0e46009401c8029009200ec96c804706b100ee39187d9005201249ae85f5006e01042ea803d00723eac2e880050032009401d8289008f0b0477f804701fa01ba024c2490ea9011e1608543013a229201dc7d90e461d549ae85f7003200a401980b90126437401b80410bea1ea42ea80250bae09bc1e8803b007a1ac40028249048219dc02386c30ace3ac4011804901f200c4760404986ca1b641f48112808f4d742fa85f7003200a401980b90126437401b80410f52175401285d704de0f443ec8fab000a00d49dc802300060734005c00b068d00d62298351065d00a601b804126ba175401e85f50fb200e47d585f7000a006486e8025051a0a140148097006a45c43f882c1239a3bfc79a84b10426011c31e824d1e41011e10c8251067901060128056806f4d742ea89a9007900660ed80050fb2183c7a4868d009e43743918025006e155c8ac839726d24d742ea803d0e5a010438a80470eaa079c00c40478052473201bc7d90c1e3d24346804f004a00dc023828526ba17547d582c10079011e3ec803721ba001c3258081008e0b040264047a1ba192c3ec80370c1e3d24346804f000e009414480470df213140264047806600dc06d8f490fb24374391924725b21884057808d22b242fc11c8048806f00dc3ec9390806f262c3ec860f1e921a3402790dd000e1c8c012808d02f6183422985d70d9a1cb40208755058e00dc14287a9008d013e3ec860f009e3d2434640578bf21d92027c7d90c221f643918025022e15942ae935d0baa00f415b872d00821d541638037182e0a2a026d1b1007900a634b868b050900663ec80251f5600f47908f930542185c14282c12399005e1f08cbc801728ec1e383e101fd001e00381e103ba1f64012863300164a8c14280170d19002e003863303c207743ec80250016183c308868d0051002e00386330fb200949b981e103ba002c00c868d00c100f63ec90bc80231dc401e400980120042025c005024900de0f080368043078c36a80208093001c03e40438be608f201cc65b052d00de329808a8063292451884911465007e0269186802b009424a4003800a0be2000c005003e000400180150bee072c00d401f800617dc0028001088a071c00dc02b0c19000e0028001000601b40118445038e007a00ac1d305f1000e00a8023000a0004001801b195202ac5a0800f01e20734561802b1e9e18449e8822b23ce051c03b80e1039e0bec6bf4015838e0002001c1c7061a00545a0800327160ea2001c0030bda15a43e5830d001e07347a486110c1a2b0c03685d10bee08ac0b28bab0eb632a40558031205615dc0128de5234e364405693d306da138419e809b1b2635cc1128d8a80631f2c30685f7195208ac308854f07c20fa43bf81a118ee01145dc81311e9e051c0588cae80071f2c01b4001800a00043e5800300de0c340188037a35a0252018c7cb002a2d040188fb7075100c63e59159193e16cc9b48caf095a183c65484ef0bda180c2b48f490c1a01b42eb875b03461e9c0b6904718be244c63b8aa705f206440ad92ba802b1f3c3e881e500d9000e18687cb00de414c04a80030c1e0054036875b0f9e040c0c790f70c1e32a42b48605272245640bd8caf193e2a9c27784ad0b661c7c09d40159e92000e1d483330bf2067a000c003000a01bc0118015000a0be40128cbf00620114000813707ba0fa463b8cbd0bf21f7c83e93a10c1e00e46eb854f0aba327c6548cb30d3e1ef4657403180623d2465e4031864200c455380371f4a32a201bc1c516824da465785f30eb6180c39a802509de00dc5ea904701ae31dc0c883e11eae0c5420d88d1060e3f447b688871ec60eec8bf83711a12023c1c74037838a2d049b48caf0eb60ebc82a8205067a327c46893150aca01ec77b8cb3058a3bf2018c031196617d401b9315126500de0189337196500c63ad8fa5195207145a093691eba317c6578c77078a064420f8a8c802b00140128f491f4a01b40078023197e32a43ad83350036137c9e88049196609e45a08569031e0054553872720963d2c929806b00f204cc64f8dbd10ea2f14657855d0146021c22c822c802b063c65f875b0c063e9465484270e3e057c7ba88d111ae1b6c01b8817195e13b400a855d0a8a02ec03a860b023a047c25a83d90bae01741758f370149000e002800300dd007e0158fb6800700c42fc80051e0a0ccc092804300462d0465f8c9f003e4da4301871b0b7232bc256804b05ca15a400183c502da013c05a8144809704945a09369195e029c4bf85f91e0a009499b8f170e12460c654854f243a01a42f8848f0556100477a8ee910c64a8463b401f866604942fc8f05168232fc64f93690c061c6c2dc8caf095a007c17285690bda000c1e2816d0096013e7ae82ef154e0be40ad84251106235c3d7404b8c0631dc0a281910ec644742b188d1110e1ab42ff4003a08e317c63b8aa702422b0c0018fb6803f4da44bf85f91e0a009499b87090b920e4c90e874f029a43fc30a861900d23ba414581450562007a021c005066604942fc8f05008a008c5a08cbf193e4da438d8001195e)) (q (ReplayFast.packedGroup 5 0x1148d6915900263edc000806d000e0fa400c87111b9e0b9401d849109460102005c0051f72008c65e80050016001c006801100360ccc00382e511fe000a00dc0050022001c00682e50046004c3e5800300aa1ba40e68a3720024da45538127195d00460028007001a0b9400583e100463ee400981650022006c3e5801d0c1a08ac2d385d10bee007c1688029092200f4199800527c61ba41488041154e07dc38880770065006e003800d05ca002c0668054801b06b42fa801b000a17d400583e10be61d7c0c88023000e004c8d687cb004a009c0108a3726d200340018333195232bc55385bb00be01640778601095a13bc0ad80e30e3a00cc7fd92bb0dce0bd402280390726075402340218042009e0028025235a1f2c2fa800b0046001c0098003066632a42dd800d154e03bc0ad80e3039a1b7451b8f951f2e4da42478133195e4c343ff817e801b05c4227800c804b001401181188043004c02d8002803b00144bf4011889e05c45d5800d98c6070401081bc8017008c0028011001a28dc00e8fb9001500360028115002200942248f3f039a0014563800d049d0096002801d9f7231ea008c01100ad00560028c76802300440118e2f000600140fa40118ef2015c005c449009a005401281990ee24da44978fa5208e3d747dd84e711ba01a40b59199016605bc01382c30e5a00749488011009e0d6c087800b0065015e002802318ed01560038053800a0cca009c023000a327a006c4470fae00341518643002500862ee802080a3001403640138ee2004a012c0250f91013e012828c809b00942754049804a35ca023c0251a1901060128ec4807b0094722403b804a379a01cc0251a2d003601285f9001900de002806e806b00ac3084033800a0cf2018c02300530014654402781b2035c8ce87d90d95005e011801718ed002e0058d43004e015469f40278466089a00ec31f063609840f7801c8017350c118800a80431ee49874019827e0b92009ceef0f861a2c028400d8fae49ba005c225047634e2003c0050fb2184439187d9000e0064005803705f600cc01e80350d82019c16c91b90eaa19dc25090dd0d761afc0328021004e00a429e8045004a00344cb8ed7002600e401d832b1a7e35b470e80311c2d00ee6c08d531d123a34018c10108d600c201cc323066e34f47088d6b1c1a36640798467006100360068dd2806f002c3ec91b1056d00d63ec801900160bec39186112206087a019c7230eda1dbc03987548053092c3aa400b8032437400387d90e460094002803700824d742e885d50bae17dc2fa8fab007a00a437c8705098a019c01c87a906c2002c3aa82df00a6) (q (ReplayFast.packedGroup 3 0x7c27780ab0ad21b6c024804310da0a7c8b740138006008c00d80130032156c00b81ad0069006e00084bb0016005e006800f838e00fa001c00d039a000a006c037001300047dc800100a2002401f800b001a1f2c0158003000e103c7828053154e17d41d0871d1ff20072006c001001200fc8ac800a801300340e280510002002400387cb004100260008055000607247d28031001e18449c891590012153c00b8013003a12b43f58063003500360e48fa5004a003401840258f9600bc010c04b00a5005e0118018800b001400b401d800a0252007c005001d006e0029342803300146574011800a2f52006c00509f6) (ReplayFast.packedGroup 2 0x1180030002005c002801108a206b40158baa800b0004002828f002e14fc0014005801a0004002800b001d001600681c70002001c0018013001a030400486010a4e0a3c011802d0056059471786111f6e18345d58eed045646b400a80050a9e01442e8840100622c9417281910ebe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30536 : (runProg 6 (evenMask 217) (s30536,get4 s30536 0) p30536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 27] [40] 0 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h78 h86 h92 h108 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30536 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z4816,Z970,Z970⟩,⟨Z1572,(R (R Z5594 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7406,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z189,Z3716,Z189,Z189⟩,⟨(R u86 Z1139 86),Z4946,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R Z1675 u80 80),Z5722,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R Z2680 u120 120),Z7665,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u16 Z364 16),Z4092,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1257,Z5223,Z1257,Z1257⟩,⟨Z1950,(R (R Z5870 u56 56) u120 120),Z1950,Z1950⟩,Z2985⟩,⟨⟨Z593,(R (R Z4575 u56 56) u120 120),Z593,Z593⟩,⟨Z1404,Z5360,Z1404,Z1404⟩,⟨Z2179,(R Z6982 u92 92),Z2179,Z2179⟩,Z3179⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,Z4846,Z996,Z996⟩,⟨Z1588,Z5616,Z1588,Z1588⟩,⟨(R u113 Z2512 113),Z7459,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1162,Z4990,Z1162,Z1162⟩,⟨Z1778,Z5758,Z1778,Z1778⟩,⟨Z2742,(R Z7738 u92 92),Z2742,Z2742⟩⟩,⟨⟨(R Z404 u80 80),Z4249,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1307,Z5247,Z1307,Z1307⟩,⟨Z1991,(R Z6534 u92 92),Z1991,Z1991⟩,(R u107 Z3028 107)⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(R (R Z4678 u56 56) u120 120),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1423,(R (R Z5404 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u43 Z2224 43),Z7088,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,(R (R Z4879 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1610,Z5651,Z1610,Z1610⟩,⟨(R u113 Z2552 113),(R Z7530 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z310,Z3873,Z310,Z310⟩,⟨Z1189,Z5015,Z1189,Z1189⟩,⟨Z1843,Z5786,Z1843,Z1843⟩,⟨Z2831,Z7776,Z2831,Z2831⟩⟩,⟨⟨Z488,Z4398,Z488,Z488⟩,⟨Z1323,(R (R Z5273 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2038,Z6788,Z2038,Z2038⟩,Z3074⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4734,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1493,Z5529,Z1493,Z1493⟩,⟨(R u45 Z2300 45),(R Z7192 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨Z172,Z3656,Z172,Z172⟩,⟨(R u86 Z1076 86),Z4926,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R u16 Z1631 16),Z5685,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2616 113),Z7597,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,Z4008,Z343,Z343⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R Z5051 u56 56) u120 120),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z1882,Z5825,Z1882,Z1882⟩,Z2949⟩,⟨⟨(R u43 Z532 43),Z4464,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1353,Z5301,Z1353,Z1353⟩,⟨Z2088,Z6866,Z2088,Z2088⟩,(R u45 Z3119 45)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4774,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u14 Z1529 14),Z5557,(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u109 Z2326 109),(R Z7256 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z4826,Z982,Z982⟩,⟨Z1576,Z5598,Z1576,Z1576⟩,⟨(R u112 (R (R Z2482 u108 108) u111 111) 112),(R Z7434 u92 92),(R u112 (R (R Z2482 u108 108) u111 111) 112),(R u112 (R (R Z2482 u108 108) u111 111) 112)⟩⟩,⟨⟨Z193,Z3722,Z193,Z193⟩,⟨(R u86 Z1145 86),Z4951,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5734 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2700 49),(R Z7690 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z376,Z4116,Z376,Z376⟩,⟨Z1279,Z5232,Z1279,Z1279⟩,⟨Z1964,Z6133,Z1964,Z1964⟩,Z2991⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4582,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R Z1410 u92 92),Z5370,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2203 u108 108),Z6991,(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1000,(R (R Z4855 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1592,(R (R Z5628 u56 56) u120 120),Z1592,Z1592⟩,⟨(R u113 Z2516 113),Z7492,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3833,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1166,Z4999,Z1166,Z1166⟩,⟨Z1782,(R (R Z5764 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u86 Z2769 86),(R Z7743 u92 92),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u65 Z434 65),Z4272,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,Z5256,Z1311,Z1311⟩,⟨Z2008,Z6598,Z2008,Z2008⟩,(R u107 Z3037 107)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4688,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1427,(R (R Z5414 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u107 Z2234 107),Z7098,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z4890 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1614,Z5660,Z1614,Z1614⟩,⟨(R u113 Z2556 113),Z7535,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z321,Z3878,Z321,Z321⟩,⟨Z1193,Z5020,Z1193,Z1193⟩,⟨Z1859,Z5794,Z1859,Z1859⟩,⟨(R Z2836 u120 120),Z7790,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z500,Z4412,Z500,Z500⟩,⟨Z1327,(R (R Z5281 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2046 u111 111),Z6801,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3078⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4739,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1513,Z5536,Z1513,Z1513⟩,⟨(R u45 Z2309 45),(R Z7205 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨Z177,Z3677,Z177,Z177⟩,⟨(R u86 Z1122 86),Z4930,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u16 Z1639 16),Z5696,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2636,(R Z7643 u92 92),Z2636,Z2636⟩⟩,⟨⟨Z349,(R (R Z4033 u56 56) u120 120),Z349,Z349⟩,⟨(R u86 Z1229 86),Z5055,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R Z1888 u108 108),Z5835,(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z2958⟩,⟨⟨(R u107 Z548 107),(R (R Z4498 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1359 u92 92),Z5310,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6916,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u86 Z921 86),Z4783,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u14 Z1538 14),(R (R Z5568 u56 56) u120 120),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u45 Z2334 45),Z7264,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R (R Z4834 u56 56) u120 120),Z986,Z986⟩,⟨Z1580,Z5607,Z1580,Z1580⟩,⟨(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),Z7443,(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1149,Z4977,Z1149,Z1149⟩,⟨Z1742,(R (R Z5747 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u113 Z2714 113),Z7702,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,Z4224,Z386,Z386⟩,⟨Z1292,Z5236,Z1292,Z1292⟩,⟨Z1970,Z6366,Z1970,Z1970⟩,Z2995⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4600,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1415,Z5379,Z1415,Z1415⟩,⟨(R u43 Z2211 43),Z7002,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z4859,Z1004,Z1004⟩,⟨Z1602,Z5635,Z1602,Z1602⟩,⟨(R u113 Z2521 113),Z7507,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3859,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1176,Z5003,Z1176,Z1176⟩,⟨(R u107 Z1815 107),Z5772,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2787,(R Z7752 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z455,Z4302,Z455,Z455⟩,⟨Z1315,Z5262,Z1315,Z1315⟩,⟨Z2020,Z6722,Z2020,Z2020⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 Z730 16),(R (R Z4714 u56 56) u120 120),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1432,Z5511,Z1432,Z1432⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R Z7128 u92 92),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R (R Z4900 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1618,(R (R Z5668 u56 56) u120 120),Z1618,Z1618⟩,⟨(R u49 Z2588 49),Z7554,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3882,Z331,Z331⟩,⟨Z1197,Z5034,Z1197,Z1197⟩,⟨Z1863,Z5805,Z1863,Z1863⟩,⟨(R u113 Z2921 113),Z7817,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4430,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1339,(R (R Z5288 u56 56) u120 120),Z1339,Z1339⟩,⟨Z2050,Z6824,Z2050,Z2050⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4748,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1517,Z5541,Z1517,Z1517⟩,⟨(R u109 Z2314 109),Z7236,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3271⟩⟩,⟨⟨⟨Z181,Z3684,Z181,Z181⟩,⟨(R u86 Z1129 86),Z4936,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1647,Z5705,Z1647,Z1647⟩,⟨Z2664,(R Z7651 u92 92),Z2664,Z2664⟩⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,⟨Z1235,Z5196,Z1235,Z1235⟩,⟨(R u109 Z1918 109),(R (R Z5847 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2964⟩,⟨⟨(R u107 Z557 107),Z4516,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1383,Z5329,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6949 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u86 Z927 86),Z4788,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u86 Z1550 86),Z5575,(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7284,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,Z4838,Z992,Z992⟩,⟨Z1584,Z5611,Z1584,Z1584⟩,⟨(R u113 Z2508 113),(R Z7448 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1158,Z4981,Z1158,Z1158⟩,⟨Z1771,Z5751,Z1771,Z1771⟩,⟨(R u113 Z2725 113),Z7717,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z398,(R (R Z4239 u56 56) u120 120),Z398,Z398⟩,⟨Z1302,(R (R Z5243 u56 56) u120 120),Z1302,Z1302⟩,⟨Z1985,Z6474,Z1985,Z1985⟩,Z2999⟩,⟨⟨(R u109 Z660 109),Z4642,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1419,(R (R Z5393 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u43 Z2216 43),Z7071,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,Z4865,Z1008,Z1008⟩,⟨Z1606,(R (R Z5647 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2528 49),(R Z7522 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3863,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1185,Z5010,Z1185,Z1185⟩,⟨Z1833,Z5778,Z1833,Z1833⟩,⟨Z2807,Z7769,Z2807,Z2807⟩⟩,⟨⟨(R u14 Z472 14),Z4380,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1319,Z5267,Z1319,Z1319⟩,⟨Z2028,Z6779,Z2028,Z2028⟩,Z3063⟩,⟨⟨Z767,Z4722,Z767,Z767⟩,⟨Z1489,Z5520,Z1489,Z1489⟩,⟨(R u43 Z2250 43),Z7139,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3242⟩⟩,⟨⟨⟨Z156,Z3635,Z156,Z156⟩,⟨(R Z1065 u22 22),Z4921,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1622,(R (R Z5676 u56 56) u120 120),Z1622,Z1622⟩,⟨(R u113 Z2605 113),Z7573,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3886,Z335,Z335⟩,⟨Z1206,Z5041,Z1206,Z1206⟩,⟨Z1873,Z5816,Z1873,Z1873⟩,(R u113 Z2937 113)⟩,⟨⟨Z512,(R (R Z4456 u56 56) u120 120),Z512,Z512⟩,⟨Z1343,Z5296,Z1343,Z1343⟩,⟨(R u112 Z2077 112),(R Z6843 u92 92),(R u112 Z2077 112),(R u112 Z2077 112)⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4770,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u14 Z1522 14),Z5549,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u109 Z2322 109),Z7247,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u112 Z3296 112)⟩⟩,⟨⟨⟨Z185,Z3710,Z185,Z185⟩,⟨(R u86 Z1135 86),Z4941,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1666,Z5714,Z1666,Z1666⟩,⟨(R Z2675 u120 120),Z7655,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z359,Z4072,Z359,Z359⟩,⟨Z1244,(R (R Z5204 u56 56) u120 120),Z1244,Z1244⟩,⟨Z1939,(R (R Z5858 u56 56) u120 120),Z1939,Z1939⟩,Z2976⟩,⟨⟨Z573,Z4550,Z573,Z573⟩,⟨Z1397,(R (R Z5348 u56 56) u120 120),Z1397,Z1397⟩,⟨Z2175,Z6958,Z2175,Z2175⟩,Z3158⟩,⟨⟨Z944,Z4798,Z944,Z944⟩,⟨Z1558,Z5585,Z1558,Z1558⟩,⟨(R u112 (R u109 Z2358 109) 112),Z7292,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z4822 u56 56) u120 120),Z971,Z971⟩,⟨Z1573,Z5595,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7424 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z190,Z3718,Z190,Z190⟩,⟨(R u86 Z1142 86),(R (R Z4948 u56 56) u120 120),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R (R Z1676 u80 80) u92 92),Z5723,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u49 Z2688 49),Z7670,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z367 16),Z4100,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1258,Z5224,Z1258,Z1258⟩,⟨Z1953,(R (R Z5871 u56 56) u120 120),Z1953,Z1953⟩,Z2986⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4576 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1407 u92 92),Z5361,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2180,Z6983,Z2180,Z2180⟩,Z3180⟩⟩,⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨Z997,Z4847,Z997,Z997⟩,⟨Z1589,(R (R Z5621 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u113 Z2513 113),Z7460,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1163,Z4991,Z1163,Z1163⟩,⟨Z1779,Z5759,Z1779,Z1779⟩,⟨Z2751,(R Z7739 u92 92),Z2751,Z2751⟩⟩,⟨⟨(R Z405 u80 80),Z4251,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1308,Z5248,Z1308,Z1308⟩,⟨Z1993,Z6570,Z1993,Z1993⟩,(R u107 Z3031 107)⟩,⟨⟨(R u14 Z676 14),(R (R Z4679 u56 56) u120 120),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1424,Z5406,Z1424,Z1424⟩,⟨(R u43 Z2225 43),Z7091,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,(R (R Z4885 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1611,Z5652,Z1611,Z1611⟩,⟨(R u113 Z2553 113),Z7531,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z315,Z3874,Z315,Z315⟩,⟨Z1190,(R (R Z5017 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1847,Z5787,Z1847,Z1847⟩,⟨Z2833,Z7777,Z2833,Z2833⟩⟩,⟨⟨Z489,Z4400,Z489,Z489⟩,⟨Z1324,Z5274,Z1324,Z1324⟩,⟨Z2041,Z6794,Z2041,Z2041⟩,Z3075⟩,⟨⟨(R Z776 u111 111),Z4735,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1503,Z5530,Z1503,Z1503⟩,⟨(R u45 Z2301 45),Z7193,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨Z173,Z3671,Z173,Z173⟩,⟨(R u86 Z1077 86),Z4927,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R u16 Z1633 16),(R (R Z5689 u56 56) u120 120),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2617 113),Z7602,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z344,Z4010,Z344,Z344⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R Z5052 u56 56) u120 120),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨(R Z1884 u108 108),(R (R Z5832 u56 56) u120 120),(R Z1884 u108 108),(R Z1884 u108 108)⟩,Z2950⟩,⟨⟨(R u107 Z542 107),Z4474,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1354 u92 92),(R (R Z5307 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u112 Z2090 112),Z6887,(R u112 Z2090 112),(R u112 Z2090 112)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4780 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u14 Z1531 14),Z5558,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u109 Z2327 109),Z7257,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u112 Z3309 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z4827,Z983,Z983⟩,⟨Z1577,(R (R Z5604 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),Z7435,(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3724,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1146 86),Z4966,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5739 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7695 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4214,Z380,Z380⟩,⟨Z1281,Z5233,Z1281,Z1281⟩,⟨Z1965,(R Z6193 u92 92),Z1965,Z1965⟩,Z2992⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4584,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R Z1411 u92 92),Z5371,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2204 u108 108),(R Z6992 u92 92),(R Z2204 u108 108),(R Z2204 u108 108)⟩,Z3184⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1001,Z4856,Z1001,Z1001⟩,⟨Z1599,Z5629,Z1599,Z1599⟩,⟨(R u113 Z2517 113),(R Z7502 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3842,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1167,Z5000,Z1167,Z1167⟩,⟨Z1784,Z5765,Z1784,Z1784⟩,⟨(R u86 Z2778 86),(R Z7745 u92 92),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u65 Z437 65),Z4290,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1312,Z5257,Z1312,Z1312⟩,⟨Z2012,Z6709,Z2012,Z2012⟩,(R u107 Z3041 107)⟩,⟨⟨(R u14 Z696 14),Z4692,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1428,Z5417,Z1428,Z1428⟩,⟨(R u107 Z2238 107),Z7109,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1034,Z4891,Z1034,Z1034⟩,⟨Z1615,Z5661,Z1615,Z1615⟩,⟨(R u113 Z2557 113),Z7536,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z3879,Z328,Z328⟩,⟨Z1194,(R (R Z5025 u56 56) u120 120),Z1194,Z1194⟩,⟨Z1860,(R (R Z5798 u56 56) u120 120),Z1860,Z1860⟩,⟨(R Z2837 u120 120),Z7800,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z501,Z4414,Z501,Z501⟩,⟨Z1329,Z5282,Z1329,Z1329⟩,⟨(R Z2047 u111 111),(R Z6819 u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3080⟩,⟨⟨(R u16 Z785 16),Z4740,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1514,(R (R Z5538 u56 56) u120 120),Z1514,Z1514⟩,⟨(R u45 Z2310 45),Z7214,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3264⟩⟩,⟨⟨⟨Z178,Z3680,Z178,Z178⟩,⟨(R u86 Z1124 86),(R (R Z4933 u56 56) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u16 Z1641 16),(R (R Z5702 u56 56) u120 120),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2637,(R Z7644 u92 92),Z2637,Z2637⟩⟩,⟨⟨Z350,(R (R Z4034 u56 56) u120 120),Z350,Z350⟩,⟨(R u86 Z1230 86),Z5056,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R Z1889 u108 108),Z5837,(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z2959⟩,⟨⟨(R u107 Z551 107),(R (R Z4500 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1360,Z5311,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6935,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u86 Z922 86),Z4785,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1546,Z5570,Z1546,Z1546⟩,⟨(R u45 Z2335 45),Z7271,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z4835,Z988,Z988⟩,⟨Z1581,Z5608,Z1581,Z1581⟩,⟨(R u49 Z2505 49),(R Z7444 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1151,Z4978,Z1151,Z1151⟩,⟨Z1749,(R (R Z5748 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2718 113),Z7703,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z389,Z4232,Z389,Z389⟩,⟨Z1293,Z5237,Z1293,Z1293⟩,⟨Z1979,Z6381,Z1979,Z1979⟩,Z2996⟩,⟨⟨(R u45 Z634 45),(R (R Z4608 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1416,Z5380,Z1416,Z1416⟩,⟨(R u43 Z2212 43),Z7004,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3559,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z4860,Z1005,Z1005⟩,⟨Z1603,Z5636,Z1603,Z1603⟩,⟨(R u49 Z2524 49),Z7509,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3860,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1177,Z5006,Z1177,Z1177⟩,⟨(R u107 Z1818 107),(R (R Z5775 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2801,(R Z7753 u92 92),Z2801,Z2801⟩⟩,⟨⟨Z459,Z4310,Z459,Z459⟩,⟨Z1316,(R (R Z5264 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2021,Z6734,Z2021,Z2021⟩,Z3047⟩,⟨⟨(R u16 Z732 16),(R (R Z4716 u56 56) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1433,(R (R Z5517 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u43 Z2244 43),(R Z7134 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3238⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1040 u92 92),Z4901,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1619,Z5669,Z1619,Z1619⟩,⟨(R u113 Z2602 113),Z7561,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,Z3883,Z332,Z332⟩,⟨Z1198,Z5035,Z1198,Z1198⟩,⟨Z1867,(R (R Z5811 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2924 113),Z7825,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4432,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1340,Z5289,Z1340,Z1340⟩,⟨Z2053,(R Z6829 u92 92),Z2053,Z2053⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u16 Z794 16),Z4749,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1518,Z5543,Z1518,Z1518⟩,⟨(R u109 Z2315 109),(R Z7238 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3277⟩⟩,⟨⟨⟨Z182,Z3688,Z182,Z182⟩,⟨(R u86 Z1132 86),Z4938,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1653,Z5707,Z1653,Z1653⟩,⟨Z2669,Z7652,Z2669,Z2669⟩⟩,⟨⟨Z354,Z4040,Z354,Z354⟩,⟨(R u86 Z1238 86),Z5197,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u109 Z1924 109),(R (R Z5848 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2965⟩,⟨⟨(R u107 Z558 107),(R (R Z4538 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1384,(R (R Z5336 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6950,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z933,(R (R Z4795 u56 56) u120 120),Z933,Z933⟩,⟨Z1552,(R (R Z5581 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7289,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z4839,Z993,Z993⟩,⟨Z1585,(R (R Z5613 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u113 Z2509 113),(R Z7451 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3769,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1159,(R (R Z4987 u56 56) u120 120),Z1159,Z1159⟩,⟨Z1772,Z5752,Z1772,Z1772⟩,⟨(R u113 Z2726 113),(R Z7733 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4240 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1304,Z5244,Z1304,Z1304⟩,⟨Z1988,Z6497,Z1988,Z1988⟩,(R u43 Z3005 43)⟩,⟨⟨(R u109 Z663 109),(R (R Z4660 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1420,Z5395,Z1420,Z1420⟩,⟨(R u43 Z2217 43),Z7081,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z4866,Z1009,Z1009⟩,⟨Z1607,(R (R Z5648 u56 56) u120 120),Z1607,Z1607⟩,⟨(R u113 Z2549 113),(R Z7523 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨Z1186,Z5011,Z1186,Z1186⟩,⟨Z1837,(R (R Z5783 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2827,Z7773,Z2827,Z2827⟩⟩,⟨⟨Z475,Z4388,Z475,Z475⟩,⟨Z1320,Z5268,Z1320,Z1320⟩,⟨Z2029,Z6781,Z2029,Z2029⟩,Z3067⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4724,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨(R u43 Z2251 43),Z7142,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3244⟩⟩,⟨⟨⟨Z159,Z3652,Z159,Z159⟩,⟨(R u86 Z1070 86),Z4923,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1624,Z5677,Z1624,Z1624⟩,⟨(R u113 Z2612 113),Z7576,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z336,Z3974,Z336,Z336⟩,⟨Z1207,(R (R Z5043 u56 56) u120 120),Z1207,Z1207⟩,⟨Z1875,(R (R Z5819 u56 56) u120 120),Z1875,Z1875⟩,Z2942⟩,⟨⟨(R u43 Z522 43),Z4458,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1350,Z5297,Z1350,Z1350⟩,⟨(R u112 Z2080 112),Z6850,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4771,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1523,Z5550,Z1523,Z1523⟩,⟨(R u109 Z2323 109),(R Z7248 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3297⟩⟩,⟨⟨⟨Z186,Z3712,Z186,Z186⟩,⟨(R u86 Z1136 86),Z4942,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R (R Z1672 u80 80) u92 92),Z5715,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R Z2676 u120 120),Z7657,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z360,Z4076,Z360,Z360⟩,⟨(R Z1252 u120 120),Z5206,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1943,(R (R Z5859 u56 56) u120 120),Z1943,Z1943⟩,Z2978⟩,⟨⟨(R u16 Z576 16),Z4552,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1398,Z5352,Z1398,Z1398⟩,⟨Z2176,Z6977,Z2176,Z2176⟩,Z3160⟩,⟨⟨Z959,Z4813,Z959,Z959⟩,⟨(R u86 Z1560 86),Z5586,(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u109 Z2360 109),Z7399,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z4824,Z979,Z979⟩,⟨Z1574,Z5596,Z1574,Z1574⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7426,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z191,Z3719,Z191,Z191⟩,⟨(R u86 Z1143 86),Z4949,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R (R Z1677 u80 80) u92 92),(R (R Z5728 u56 56) u120 120),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u49 Z2694 49),(R Z7688 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4106 u56 56) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1266,Z5225,Z1266,Z1266⟩,⟨Z1959,Z5872,Z1959,Z1959⟩,Z2987⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4578,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1408 u92 92),Z5362,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2201,Z6985,Z2201,Z2201⟩,Z3181⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z998,Z4848,Z998,Z998⟩,⟨Z1590,Z5622,Z1590,Z1590⟩,⟨(R u113 Z2514 113),Z7465,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3813,Z244,Z244⟩,⟨Z1164,Z4992,Z1164,Z1164⟩,⟨Z1780,Z5760,Z1780,Z1780⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7740 u92 92),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4262,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1309,(R (R Z5254 u56 56) u120 120),Z1309,Z1309⟩,⟨Z1994,Z6593,Z1994,Z1994⟩,(R u107 Z3033 107)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z4680 u56 56) u120 120),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1425,(R (R Z5412 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u107 Z2232 107),Z7092,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z4887,Z1025,Z1025⟩,⟨Z1612,Z5655,Z1612,Z1612⟩,⟨(R u113 Z2554 113),Z7532,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z318,Z3875,Z318,Z318⟩,⟨Z1191,Z5018,Z1191,Z1191⟩,⟨Z1853,Z5788,Z1853,Z1853⟩,⟨(R Z2834 u120 120),Z7780,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z495,(R (R Z4406 u56 56) u120 120),Z495,Z495⟩,⟨Z1325,Z5275,Z1325,Z1325⟩,⟨(R Z2043 u111 111),(R Z6796 u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3076⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4737,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1506,Z5531,Z1506,Z1506⟩,⟨(R u45 Z2306 45),Z7200,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨Z175,Z3672,Z175,Z175⟩,⟨Z1082,Z4928,Z1082,Z1082⟩,⟨(R u16 Z1637 16),Z5691,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2626,Z7603,Z2626,Z2626⟩⟩,⟨⟨Z346,Z4012,Z346,Z346⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R Z5053 u56 56) u120 120),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R Z1885 u108 108),(R (R Z5833 u56 56) u120 120),(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2953⟩,⟨⟨(R u107 Z545 107),Z4476,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1355 u92 92),(R (R Z5308 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u112 Z2093 112),Z6889,(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z906 u22 22),Z4781,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1532,(R (R Z5562 u56 56) u120 120),Z1532,Z1532⟩,⟨(R (R u109 Z2328 109) u111 111),Z7261,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,Z4828,Z984,Z984⟩,⟨Z1578,Z5605,Z1578,Z1578⟩,⟨(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),Z7437,(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1147 86),Z4967,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5741,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2712 113),(R Z7696 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z383,Z4216,Z383,Z383⟩,⟨Z1283,Z5234,Z1283,Z1283⟩,⟨Z1967,Z6313,Z1967,Z1967⟩,Z2993⟩,⟨⟨Z618,Z4586,Z618,Z618⟩,⟨Z1412,Z5372,Z1412,Z1412⟩,⟨(R Z2205 u108 108),(R Z6994 u92 92),(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3185⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,Z4857,Z1002,Z1002⟩,⟨Z1600,Z5630,Z1600,Z1600⟩,⟨(R u113 Z2518 113),Z7503,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3854,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1173,Z5001,Z1173,Z1173⟩,⟨(R u43 Z1789 43),Z5766,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u86 Z2780 86),(R Z7747 u92 92),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4298 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1313,Z5258,Z1313,Z1313⟩,⟨Z2017,Z6713,Z2017,Z2017⟩,(R u107 Z3042 107)⟩,⟨⟨Z724,(R (R Z4710 u56 56) u120 120),Z724,Z724⟩,⟨Z1429,Z5509,Z1429,Z1429⟩,⟨(R u107 Z2239 107),Z7119,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3235⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1036 u92 92),(R (R Z4898 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1616,Z5662,Z1616,Z1616⟩,⟨(R u113 Z2558 113),Z7537,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨Z1195,Z5028,Z1195,Z1195⟩,⟨Z1861,Z5800,Z1861,Z1861⟩,⟨(R Z2838 u120 120),Z7801,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z505,Z4418,Z505,Z505⟩,⟨Z1330,Z5283,Z1330,Z1330⟩,⟨(R Z2048 u111 111),Z6820,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3089⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4741,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1515,Z5539,Z1515,Z1515⟩,⟨(R u45 Z2311 45),Z7229,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3265⟩⟩,⟨⟨⟨Z179,Z3682,Z179,Z179⟩,⟨(R u86 Z1125 86),Z4934,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u16 Z1642 16),(R (R Z5703 u56 56) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2648,(R Z7647 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z351,(R (R Z4035 u56 56) u120 120),Z351,Z351⟩,⟨Z1232,Z5194,Z1232,Z1232⟩,⟨Z1890,(R (R Z5839 u56 56) u120 120),Z1890,Z1890⟩,Z2960⟩,⟨⟨(R u107 Z554 107),Z4510,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1362,Z5312,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6936 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z923,Z4786,Z923,Z923⟩,⟨(R u86 Z1547 86),Z5571,(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7276,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,Z4836,Z990,Z990⟩,⟨Z1582,Z5609,Z1582,Z1582⟩,⟨(R u113 Z2506 113),(R Z7445 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1152,Z4979,Z1152,Z1152⟩,⟨Z1754,(R (R Z5749 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2719 113),Z7709,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,(R (R Z4237 u56 56) u120 120),Z392,Z392⟩,⟨Z1296,Z5239,Z1296,Z1296⟩,⟨Z1981,Z6449,Z1981,Z1981⟩,Z2997⟩,⟨⟨(R u109 Z657 109),Z4614,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1417,(R (R Z5386 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u43 Z2213 43),Z7020,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,Z4861,Z1006,Z1006⟩,⟨Z1604,(R (R Z5639 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u49 Z2526 49),(R Z7512 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3861,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1180,(R (R Z5008 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u107 Z1827 107),Z5776,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2802,(R Z7766 u92 92),Z2802,Z2802⟩⟩,⟨⟨(R u14 Z466 14),Z4372,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1317,Z5265,Z1317,Z1317⟩,⟨Z2022,Z6736,Z2022,Z2022⟩,Z3052⟩,⟨⟨Z750,(R (R Z4718 u56 56) u120 120),Z750,Z750⟩,⟨Z1466,Z5518,Z1466,Z1466⟩,⟨(R u43 Z2245 43),(R Z7136 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3239⟩⟩,⟨⟨⟨Z139,Z3619,Z139,Z139⟩,⟨(R Z1041 u92 92),Z4902,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1620,Z5670,Z1620,Z1620⟩,⟨(R u113 Z2603 113),(R Z7568 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z3884,Z333,Z333⟩,⟨Z1199,(R (R Z5038 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1869,(R (R Z5812 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2928 113),Z7832,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4448,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨Z2056,Z6830,Z2056,Z2056⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4750,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1519,(R (R Z5547 u56 56) u120 120),Z1519,Z1519⟩,⟨(R u109 Z2316 109),Z7239,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3291⟩⟩,⟨⟨⟨Z183,Z3707,Z183,Z183⟩,⟨(R u86 Z1133 86),Z4939,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1655,Z5709,Z1655,Z1655⟩,⟨Z2670,Z7653,Z2670,Z2670⟩⟩,⟨⟨(R u16 Z355 16),Z4042,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u86 Z1239 86),Z5198,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u109 Z1925 109),(R (R Z5849 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2970⟩,⟨⟨Z559,(R (R Z4540 u56 56) u120 120),Z559,Z559⟩,⟨Z1385,Z5338,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6952,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z936,Z4796,Z936,Z936⟩,⟨(R u86 Z1554 86),(R (R Z5582 u56 56) u120 120),(R u86 Z1554 86),(R u86 Z1554 86)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7290,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,Z4842,Z994,Z994⟩,⟨Z1586,Z5614,Z1586,Z1586⟩,⟨(R u113 Z2510 113),(R Z7452 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,Z4988,Z1160,Z1160⟩,⟨Z1774,Z5753,Z1774,Z1774⟩,⟨Z2731,(R Z7734 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z401 u80 80),Z4246,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1305,Z5245,Z1305,Z1305⟩,⟨Z1989,Z6499,Z1989,Z1989⟩,(R u43 Z3009 43)⟩,⟨⟨(R u109 Z664 109),Z4666,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1421,(R (R Z5399 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u43 Z2218 43),(R Z7085 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3207⟩⟩,⟨⟨⟨Z87,Z3574,Z87,Z87⟩,⟨Z1014,Z4867,Z1014,Z1014⟩,⟨Z1608,(R (R Z5649 u56 56) u120 120),Z1608,Z1608⟩,⟨(R u113 Z2550 113),(R Z7526 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,⟨Z1187,Z5012,Z1187,Z1187⟩,⟨Z1840,(R (R Z5784 u56 56) u120 120),Z1840,Z1840⟩,⟨Z2828,Z7774,Z2828,Z2828⟩⟩,⟨⟨(R u14 Z477 14),Z4392,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1321,Z5269,Z1321,Z1321⟩,⟨Z2032,Z6782,Z2032,Z2032⟩,Z3070⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4730,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1491,Z5522,Z1491,Z1491⟩,⟨(R u43 Z2252 43),Z7165,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3246⟩⟩,⟨⟨⟨Z160,Z3653,Z160,Z160⟩,⟨(R u86 Z1071 86),Z4924,(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1625,Z5678,Z1625,Z1625⟩,⟨(R u113 Z2613 113),Z7579,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,Z3976,Z340,Z340⟩,⟨Z1209,Z5045,Z1209,Z1209⟩,⟨Z1876,Z5821,Z1876,Z1876⟩,Z2946⟩,⟨⟨(R u43 Z528 43),Z4460,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1351,(R (R Z5299 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u112 Z2084 112),Z6855,(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4772,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u14 Z1525 14),(R (R Z5555 u56 56) u120 120),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u109 Z2324 109),(R Z7254 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u112 Z3300 112)⟩⟩,⟨⟨⟨Z187,Z3713,Z187,Z187⟩,⟨(R u86 Z1137 86),Z4943,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R Z1673 u92 92),Z5716,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R Z2677 u120 120),Z7658,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 Z361 16),Z4082,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1254,Z5207,Z1254,Z1254⟩,⟨Z1946,Z5862,Z1946,Z1946⟩,Z2982⟩,⟨⟨(R u16 Z577 16),(R (R Z4573 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1399,Z5353,Z1399,Z1399⟩,⟨Z2177,Z6979,Z2177,Z2177⟩,Z3169⟩,⟨⟨Z967,Z4814,Z967,Z967⟩,⟨(R u86 Z1563 86),Z5587,(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u109 Z2361 109),(R Z7401 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z4825,Z980,Z980⟩,⟨Z1575,Z5597,Z1575,Z1575⟩,⟨(R u112 Z2475 112),Z7429,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z192,Z3721,Z192,Z192⟩,⟨(R u86 Z1144 86),Z4950,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5730,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2699 49),(R Z7689 u92 92),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z372,(R (R Z4108 u56 56) u120 120),Z372,Z372⟩,⟨Z1267,(R (R Z5231 u56 56) u120 120),Z1267,Z1267⟩,⟨Z1962,(R Z5989 u92 92),Z1962,Z1962⟩,Z2988⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4580,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1409 u92 92),(R (R Z5369 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2202 u108 108),Z6990,(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z3182⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,Z4849,Z999,Z999⟩,⟨Z1591,Z5623,Z1591,Z1591⟩,⟨(R u113 Z2515 113),Z7467,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1165,(R (R Z4998 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1781,Z5761,Z1781,Z1781⟩,⟨(R Z2759 u22 22),(R Z7742 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z429,Z4268,Z429,Z429⟩,⟨Z1310,Z5255,Z1310,Z1310⟩,⟨Z1996,Z6595,Z1996,Z1996⟩,(R u107 Z3035 107)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4686,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1426,(R (R Z5413 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u107 Z2233 107),Z7094,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1028,Z4888,Z1028,Z1028⟩,⟨Z1613,(R (R Z5659 u56 56) u120 120),Z1613,Z1613⟩,⟨(R u113 Z2555 113),Z7534,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z320,Z3876,Z320,Z320⟩,⟨Z1192,Z5019,Z1192,Z1192⟩,⟨Z1858,(R (R Z5792 u56 56) u120 120),Z1858,Z1858⟩,⟨(R Z2835 u120 120),Z7788,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z499,(R (R Z4408 u56 56) u120 120),Z499,Z499⟩,⟨Z1326,Z5276,Z1326,Z1326⟩,⟨(R Z2044 u111 111),Z6797,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3077⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4738,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1507,Z5532,Z1507,Z1507⟩,⟨(R u45 Z2307 45),Z7201,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3262 u111 111)⟩⟩,⟨⟨⟨Z176,Z3675,Z176,Z176⟩,⟨Z1094,Z4929,Z1094,Z1094⟩,⟨Z1638,(R (R Z5694 u56 56) u120 120),Z1638,Z1638⟩,⟨Z2628,Z7634,Z2628,Z2628⟩⟩,⟨⟨Z347,Z4020,Z347,Z347⟩,⟨(R u86 Z1228 86),Z5054,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R Z1887 u108 108),(R (R Z5834 u56 56) u120 120),(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2957⟩,⟨⟨(R u107 Z547 107),Z4492,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1356 u92 92),(R (R Z5309 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2098 u120 120),Z6892,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u86 Z920 86),Z4782,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u14 Z1535 14),Z5565,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨Z2329,Z7263,Z2329,Z2329⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z4831,Z985,Z985⟩,⟨Z1579,Z5606,Z1579,Z1579⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z7442,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,(R (R Z4975 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1731,Z5742,Z1731,Z1731⟩,⟨(R u113 Z2713 113),Z7697,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,Z4220,Z385,Z385⟩,⟨Z1286,Z5235,Z1286,Z1286⟩,⟨Z1969,(R Z6362 u92 92),Z1969,Z1969⟩,Z2994⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4588,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1414,(R (R Z5378 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u43 Z2210 43),(R Z6999 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3188⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z4858,Z1003,Z1003⟩,⟨Z1601,(R (R Z5634 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u113 Z2519 113),Z7504,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3858,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1175,Z5002,Z1175,Z1175⟩,⟨(R u43 Z1792 43),(R (R Z5770 u56 56) u120 120),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2781 u120 120),(R Z7749 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4300 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1314,Z5259,Z1314,Z1314⟩,⟨Z2018,Z6719,Z2018,Z2018⟩,(R u107 Z3044 107)⟩,⟨⟨(R u16 Z729 16),(R (R Z4712 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1431,Z5510,Z1431,Z1431⟩,⟨(R u107 Z2240 107),Z7125,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3236⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1037 u92 92),(R (R Z4899 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1617,Z5664,Z1617,Z1617⟩,⟨(R u49 Z2579 49),Z7538,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z3881,Z330,Z330⟩,⟨Z1196,(R (R Z5032 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1862,(R (R Z5803 u56 56) u120 120),Z1862,Z1862⟩,⟨Z2916,Z7810,Z2916,Z2916⟩⟩,⟨⟨(R Z506 u78 78),Z4420,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1333,Z5284,Z1333,Z1333⟩,⟨Z2049,Z6821,Z2049,Z2049⟩,(R Z3099 u108 108)⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4747 u56 56) u120 120),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1516,Z5540,Z1516,Z1516⟩,⟨(R u45 Z2312 45),Z7230,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3268⟩⟩,⟨⟨⟨Z180,Z3683,Z180,Z180⟩,⟨(R u86 Z1127 86),Z4935,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u16 Z1645 16),(R (R Z5704 u56 56) u120 120),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2663,(R Z7649 u92 92),Z2663,Z2663⟩⟩,⟨⟨Z352,(R (R Z4036 u56 56) u120 120),Z352,Z352⟩,⟨Z1233,Z5195,Z1233,Z1233⟩,⟨(R u45 Z1892 45),Z5841,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2962⟩,⟨⟨(R u107 Z556 107),Z4514,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1371,Z5328,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6947,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u86 Z926 86),Z4787,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1549,(R (R Z5573 u56 56) u120 120),Z1549,Z1549⟩,⟨(R u45 Z2337 45),Z7277,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,Z4837,Z991,Z991⟩,⟨Z1583,Z5610,Z1583,Z1583⟩,⟨(R u113 Z2507 113),(R Z7446 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,Z4980,Z1154,Z1154⟩,⟨Z1768,Z5750,Z1768,Z1768⟩,⟨(R u113 Z2720 113),Z7711,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,(R (R Z4238 u56 56) u120 120),Z395,Z395⟩,⟨Z1301,Z5241,Z1301,Z1301⟩,⟨Z1982,Z6457,Z1982,Z1982⟩,Z2998⟩,⟨⟨(R u109 Z659 109),(R (R Z4636 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1418,Z5388,Z1418,Z1418⟩,⟨(R u43 Z2214 43),Z7068,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1007,(R (R Z4864 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1605,Z5641,Z1605,Z1605⟩,⟨(R u49 Z2527 49),Z7513,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3862,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1183,Z5009,Z1183,Z1183⟩,⟨(R u107 Z1828 107),Z5777,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2804,(R Z7768 u92 92),Z2804,Z2804⟩⟩,⟨⟨(R u14 Z471 14),Z4378,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1318,Z5266,Z1318,Z1318⟩,⟨Z2026,Z6739,Z2026,Z2026⟩,Z3057⟩,⟨⟨Z764,(R (R Z4720 u56 56) u120 120),Z764,Z764⟩,⟨Z1477,Z5519,Z1477,Z1477⟩,⟨(R u43 Z2246 43),Z7137,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3241⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z1042,Z4903,Z1042,Z1042⟩,⟨Z1621,Z5671,Z1621,Z1621⟩,⟨(R u113 Z2604 113),Z7569,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨Z1201,Z5040,Z1201,Z1201⟩,⟨Z1870,(R (R Z5813 u56 56) u120 120),Z1870,Z1870⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z511 u78 78),(R (R Z4454 u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1342,(R (R Z5294 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2062,(R Z6839 u92 92),Z2062,Z2062⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4768,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1520,Z5548,Z1520,Z1520⟩,⟨(R u109 Z2317 109),Z7246,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨Z184,Z3708,Z184,Z184⟩,⟨(R u86 Z1134 86),Z4940,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1660,(R (R Z5713 u56 56) u120 120),Z1660,Z1660⟩,⟨Z2674,Z7654,Z2674,Z2674⟩⟩,⟨⟨(R u16 Z358 16),Z4044,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u86 Z1241 86),Z5202,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u109 Z1931 109),(R (R Z5857 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2975⟩,⟨⟨Z565,Z4548,Z565,Z565⟩,⟨Z1386,Z5339,Z1386,Z1386⟩,⟨Z2155,Z6956,Z2155,Z2155⟩,Z3153⟩,⟨⟨Z941,Z4797,Z941,Z941⟩,⟨(R u86 Z1556 86),(R (R Z5583 u56 56) u120 120),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z7291,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R (R Z4845 u56 56) u120 120),Z995,Z995⟩,⟨Z1587,Z5615,Z1587,Z1587⟩,⟨(R u113 Z2511 113),Z7453,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,Z4989,Z1161,Z1161⟩,⟨Z1775,(R (R Z5757 u56 56) u120 120),Z1775,Z1775⟩,⟨Z2734,(R Z7736 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z403 u80 80),Z4248,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1306,Z5246,Z1306,Z1306⟩,⟨Z1990,(R Z6533 u92 92),Z1990,Z1990⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z665 u78 78),(R (R Z4677 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1422,Z5401,Z1422,Z1422⟩,⟨(R u43 Z2222 43),Z7086,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,(R (R Z4872 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1609,Z5650,Z1609,Z1609⟩,⟨(R u113 Z2551 113),(R Z7528 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,⟨Z1188,Z5013,Z1188,Z1188⟩,⟨Z1841,(R (R Z5785 u56 56) u120 120),Z1841,Z1841⟩,⟨Z2830,Z7775,Z2830,Z2830⟩⟩,⟨⟨(R u14 Z478 14),Z4396,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1322,Z5271,Z1322,Z1322⟩,⟨Z2035,(R Z6783 u92 92),Z2035,Z2035⟩,Z3073⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4732,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1492,(R (R Z5528 u56 56) u120 120),Z1492,Z1492⟩,⟨(R u45 Z2297 45),Z7191,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3250⟩⟩,⟨⟨⟨Z161,Z3654,Z161,Z161⟩,⟨(R u86 Z1072 86),Z4925,(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨(R u16 Z1628 16),(R (R Z5683 u56 56) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2614 113),(R Z7588 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3984,Z341,Z341⟩,⟨Z1218,Z5046,Z1218,Z1218⟩,⟨Z1879,(R (R Z5824 u56 56) u120 120),Z1879,Z1879⟩,Z2947⟩,⟨⟨(R u43 Z531 43),Z4462,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1352,Z5300,Z1352,Z1352⟩,⟨(R u112 Z2086 112),Z6863,(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4773,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1526,Z5556,Z1526,Z1526⟩,⟨(R u109 Z2325 109),(R Z7255 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u112 Z3302 112)⟩⟩,⟨⟨⟨Z188,Z3715,Z188,Z188⟩,⟨(R u86 Z1138 86),Z4944,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5721 u56 56) u120 120),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R Z2679 u120 120),Z7660,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z363,Z4084,Z363,Z363⟩,⟨Z1255,Z5222,Z1255,Z1255⟩,⟨Z1949,(R (R Z5869 u56 56) u120 120),Z1949,Z1949⟩,Z2984⟩,⟨⟨Z589,(R (R Z4574 u56 56) u120 120),Z589,Z589⟩,⟨Z1403,(R (R Z5359 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2178,Z6981,Z2178,Z2178⟩,Z3173⟩,⟨⟨Z968,Z4815,Z968,Z968⟩,⟨(R Z1568 u78 78),Z5588,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2363 109),Z7402,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30536 ok30536)
