import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s24557 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 10805829777) (lf 17047060524) (lf 10805829777) (lf 10805829777)) (node (lf 33539064487979) (lf 1099008065611399276) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305037) (lf 8781695104366632828964) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187435657) (lf 13087703092) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766217) (lf 950340894362599432) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172895966150788) (lf 1044923083876270092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1044938474622795836) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600842263877932630150) (lf 15033565200) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915460010125) (lf 1044957719029415956) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 87970862841876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449944113)) (node (node (lf 2080579607) (lf 123157785034780) (lf 2080579607) (lf 2080579607)) (node (lf 797232803100295312) (lf 950357389318963242) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 729171) (lf 936845490254381104) (lf 729171) (lf 729171)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 100067638165556) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 87970057535496) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 9002857875967457067046) (lf 942181) (lf 942181))) (node (node (lf 13624254603) (lf 6715299469142098378768) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 1044951121154342920) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107132035271) (lf 6936741460621285212172) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108407095464) (lf 9003074085033454960744) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10035389090457605750796) (lf 1144006674529714200) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 26941189316623) (lf 10738098238) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 9002776801278559600660) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577896691)) (node (node (lf 10330573011789929414664) (lf 100066161770526) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33538661834773) (lf 122607358165040) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827015) (lf 114359947362366) (lf 1827015) (lf 1827015)) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 113261912113206) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916332548268) (lf 6936768480020026228744) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892515) (lf 8707709972986590625834) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 6715326490739862650896) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055131685) (lf 950349690858405902) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 8781496932788888633356) (lf 13893214411) (lf 13893214411)) (lf 9224444023324234301610)) (node (node (lf 114909770817677) (lf 1144024266716020760) (lf 114909770817677) (lf 114909770817677)) (node (lf 97318524510351) (lf 122606552858660) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573321) (lf 8781713109969049321492) (lf 123709085573321) (lf 123709085573321)) (lf 2023543)) (node (node (lf 2080612379) (lf 1144014372184965160) (lf 2080612379) (lf 2080612379)) (node (lf 134702322573477) (lf 122608163471420) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564270233) (lf 6567788577942053109796) (lf 14564270233) (lf 14564270233)) (lf 3211559))) (node (node (node (lf 7305658333200028598407) (lf 1335324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 15034024008) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 6272532573176966791180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 9002857881465015205936) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863667727) (lf 98965710602256) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538124849165) (lf 1071972719321268238) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 6936741461720796839950) (lf 130306155323595) (lf 130306155323595)) (lf 140203773485231)) (node (node (lf 1220629) (lf 139649251344412) (lf 1220629) (lf 1220629)) (node (lf 3288719405) (lf 950362886608748582) (lf 3288719405) (lf 3288719405)) (node (lf 1990867) (lf 936839992696242214) (lf 1990867) (lf 1990867)) (lf 892989)) (node (node (lf 1302559) (lf 95669054717996) (lf 1302559) (lf 1302559)) (node (lf 12282388647) (lf 134154579509310) (lf 12282388647) (lf 12282388647)) (node (lf 1826971) (lf 7674638258362913259556) (lf 1826971) (lf 1826971)) (lf 3277107)))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 15100813465) (lf 1144014372587618350) (lf 15100813465) (lf 15100813465)) (node (lf 94905178115550791936065562) (lf 6124949611188743929864) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 778271) (lf 6936741474914936373286) (lf 778271) (lf 778271))) (node (node (lf 7379454313395251101828) (lf 13087719478) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 1004392885984198664) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 6272631652368769122316) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 8707746011679214305340) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 6198817661073102192664) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 1098994317488193556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 1098966279941685268) (lf 1695823) (lf 1695823)) (lf 893033)) (node (node (lf 10671562903) (lf 13825064988) (lf 10671562903) (lf 10671562903)) (node (lf 92487031319406406334308386) (lf 122606955511850) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 729111) (lf 1098975076840013872) (lf 729111) (lf 729111)) (lf 3375377))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 7822338320538517733428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064438813) (lf 6125057697579801018376) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 9003056034351061729318) (lf 942187) (lf 942187))) (node (node (lf 11476885643) (lf 7822104113566684741648) (lf 11476885643) (lf 11476885643)) (node (lf 96218878664843) (lf 1071972718918615048) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107668971721) (lf 9002776796880513089548) (lf 128107668971721) (lf 128107668971721)) (lf 7449960491)) (node (node (lf 88520417992845) (lf 6641611576436974796824) (lf 88520417992845) (lf 88520417992845)) (node (lf 61026184060943) (lf 129757338665068) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523156041) (lf 8560081965106489327636) (lf 44535523156041) (lf 44535523156041)) (lf 16577880243)) (node (node (lf 88520954929289) (lf 112160789856286) (lf 88520954929289) (lf 88520954929289)) (node (lf 64324987412501) (lf 1071979318672736304) (lf 64324987412501) (lf 64324987412501)) (node (lf 1630359) (lf 134151156957246) (lf 1630359) (lf 1630359)) (lf 3359007))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 109963645616186) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638307647519) (lf 846751500897583112) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990851) (lf 8707908131370195288106) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 6420223621556246741008) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124898341) (lf 950352989393338382) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 8707908114877520871436) (lf 1679437) (lf 1679437)) (lf 7315497005)) (node (node (lf 114910844559497) (lf 116558433779736) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221903) (lf 1044957720103157796) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724066449) (lf 792723705108496420) (lf 114912724066449) (lf 114912724066449)) (lf 16577781943)) (node (node (lf 10671579275) (lf 109962437656616) (lf 10671579275) (lf 10671579275)) (node (lf 12148056213) (lf 1062965523153518652) (lf 12148056213) (lf 12148056213)) (node (lf 761883) (lf 9002758795676143108132) (lf 761883) (lf 761883)) (lf 3195179))) (node (node (node (lf 22541666230281) (lf 819744752982736926) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 15034056780) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 6272559594774731063308) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 8707908134668730171440) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 7379535378184181071888) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390292645) (lf 122606285127700) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 7231970431693979353102) (lf 130305886871693) (lf 130305886871693)) (lf 1144045712696983758)) (node (node (lf 46732801155093) (lf 11543085084) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941055115281) (lf 950367284655325222) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327135043605) (lf 801734202898137130) (lf 64327135043605) (lf 64327135043605)) (lf 1148555360443678942)) (node (node (lf 10551960982613777367054) (lf 102266124582956) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1107986125593821334) (lf 1062972120760156228) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 6936777502612443775012) (lf 2056395) (lf 2056395)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 109962840309806) (lf 319523) (lf 319523)) (node (lf 102816351084699) (lf 720654014831771656) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826975) (lf 8560081975002093977638) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 13691805772) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 1004396184519131144) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 8560027917512914272268) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 9002947960054632546364) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854089) (lf 1008893188150378520) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707709974640019669132) (lf 122606687879206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 6567779561946705330196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 892977)) (node (node (lf 12282159251) (lf 2080796) (lf 12282159251) (lf 12282159251)) (node (lf 102816485367955) (lf 1044957720505810986) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777875) (lf 1098976176351641650) (lf 1777875) (lf 1777875)) (lf 3358995))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 15033860148) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074925) (lf 8707601867903835865096) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 7674638261661448142890) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 783705503086903312) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816082649227) (lf 1004393985764278284) (lf 102816082649227) (lf 102816082649227)) (node (lf 8560262142083443769540) (lf 8560081960708442816524) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846266603)) (node (node (lf 97316511015049) (lf 98966247473176) (lf 97316511015049) (lf 97316511015049)) (node (lf 34637770743823) (lf 950352990869733412) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523123217) (lf 801722101693562900) (lf 44535523123217) (lf 44535523123217)) (lf 7852564533)) (node (node (lf 10805780629) (lf 15033679902) (lf 10805780629) (lf 10805780629)) (node (lf 64324987297813) (lf 122607492382770) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385289) (lf 1062963872007028816) (lf 5973385289) (lf 5973385289)) (lf 3522847))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9597689991) (lf 9597689991)) (node (lf 127005338427527) (lf 15033909306) (lf 127005338427527) (lf 127005338427527)) (node (lf 1450145) (lf 8781496930589865377800) (lf 1450145) (lf 1450145)) (node (lf 1876069) (lf 8707664940288851722288) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 1144006673992843280) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59927477723179) (lf 950362884998135822) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162573) (lf 792721504877281294) (lf 59928820162573) (lf 59928820162573)) (lf 130307833233612)) (node (node (lf 7674638256168252833928) (lf 837756396002066460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131403384938639) (lf 1071979317867429924) (lf 131403384938639) (lf 131403384938639)) (node (lf 941365585509941392) (lf 882795697656070180) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114816755)) (node (node (lf 837756402512576650) (lf 112161460944936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 134702859460773) (lf 1098994320172548156) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608356753915930) (lf 7674611236765148987428) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457327))) (node (node (node (lf 79790579942186610048679940) (lf 810743601377476654) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 15034073166) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 9002677717688710758412) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 9003074054247129382960) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124972175) (lf 7527172381168909221904) (lf 113810124972175) (lf 113810124972175)) (node (lf 95119232770189) (lf 950352989795991572) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 8781496933888400261134) (lf 121510062301325) (lf 121510062301325)) (lf 1144045712428351662)) (node (node (lf 117108257235077) (lf 139649654046748) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215841098488869093392) (lf 1062965521677123622) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134704738771093) (lf 936842191719497770) (lf 134704738771093) (lf 134704738771093)) (lf 1148555360443678942)) (node (node (lf 87421577519247) (lf 7600977387255553949740) (lf 87421577519247) (lf 87421577519247)) (node (lf 1499289) (lf 1071979320820219984) (lf 1499289) (lf 1499289)) (node (lf 1810525) (lf 846766894060372004) (lf 1810525) (lf 1810525)) (lf 3178813)))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 1144027566727348270) (lf 1368227) (lf 1368227)) (node (lf 1126003273486450842) (lf 738678308946083848) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1013431976714764448) (lf 7674692302657953431590) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5033517067) (lf 1835171) (lf 5033517067) (lf 5033517067)) (node (lf 8560081976655523119240) (lf 950362884595482632) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874249) (lf 6494001588452941152268) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542568) (lf 8781713131959281877052) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44531361882121) (lf 6862945483724127797272) (lf 44531361882121) (lf 44531361882121)) (node (lf 34637904994347) (lf 116010423418930) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405532717199) (lf 9002749779680795328532) (lf 131405532717199) (lf 131405532717199)) (lf 7047094321)) (node (node (lf 1253401) (lf 94568603549726) (lf 1253401) (lf 1253401)) (node (lf 8929061900174174208146) (lf 1098994318964588586) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777815) (lf 1044938478381236284) (lf 1777815) (lf 1777815)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 109963377180726) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685107381) (lf 8560036922513145774088) (lf 12685107381) (lf 12685107381)) (node (lf 1876131) (lf 8707664936990316838954) (lf 1876131) (lf 1876131))) (node (node (lf 80999653353768227677749252) (lf 927820693310242832) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1044957718492545036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769480) (lf 7231970430594467725324) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943819)) (node (node (lf 88520417976457) (lf 102264782405656) (lf 88520417976457) (lf 88520417976457)) (node (lf 61027123585063) (lf 950357388916310052) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436416017) (lf 1098959680723992596) (lf 5436416017) (lf 5436416017)) (lf 134706416615604)) (node (node (lf 119307817394313) (lf 1144009974138388520) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148170917) (lf 1062965522482430002) (lf 12148170917) (lf 12148170917)) (node (lf 14564368585) (lf 1099005863165591656) (lf 14564368585) (lf 14564368585)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 123156242300952) (lf 11208351879) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 112163608428616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 8781713103371979554824) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 7674692308155511570480) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 7600842263873569800208) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 1044951121556996110) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 1071944681774759950) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1067481769849749676)) (node (node (lf 10403094675) (lf 837761893560287260) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082833550) (lf 1004396186532397094) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 696403) (lf 1098968479770247204) (lf 696403) (lf 696403)) (lf 16846250171)) (node (node (lf 10478164998020038606868) (lf 1144030864859627560) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1499191) (lf 129756532932670) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 9002776810074652622884) (lf 2056413) (lf 2056413)) (lf 3309873))) (node (node (node (lf 110511187370119) (lf 819754099167117364) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402149) (lf 2080992) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 801728703997820940) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 8707709977384637136946) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955783) (lf 1144024266179149840) (lf 113810124955783) (lf 113810124955783)) (node (lf 130303739125901) (lf 116008409350164) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 765699907515662356) (lf 130305886822541) (lf 130305886822541)) (lf 7449976913)) (node (node (lf 954846693886673028) (lf 837769590141796380) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879702673) (lf 1098994318696153126) (lf 11879702673) (lf 11879702673)) (node (lf 8117540287063797563540) (lf 801737501433020464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3285391)) (node (node (lf 999887088878010510) (lf 1144026467081486380) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 100067639099544) (lf 1099005866588143720) (lf 100067639099544) (lf 100067639099544)) (node (lf 761933) (lf 8781496945983028166692) (lf 761933) (lf 761933)) (lf 3350935))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 15100813471) (lf 7822230230848925761582) (lf 15100813471) (lf 15100813471)) (node (lf 34638576115755) (lf 1099008066416705644) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 9003056033251550101540) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261177481) (lf 954863187500105782) (lf 110512261177481) (lf 110512261177481)) (node (lf 15637749927) (lf 1004384089891045384) (lf 15637749927) (lf 15637749927)) (node (lf 5302198343) (lf 1062937482385784844) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 1062952873400713276) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842271574581174410) (lf 17046831120) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 130304812884133) (lf 1062965520469164052) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 936836693356052500) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 909393)) (node (node (lf 3691192343) (lf 12482723868) (lf 3691192343) (lf 3691192343)) (node (lf 1466419) (lf 950362886877184042) (lf 1466419) (lf 1466419)) (node (lf 778329) (lf 1044931881311469616) (lf 778329) (lf 778329)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 1008908583192444980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504365) (lf 1044923083607834632) (lf 33539064504365) (lf 33539064504365)) (node (lf 827459) (lf 1098969576328642598) (lf 827459) (lf 827459))) (node (node (lf 10403045515) (lf 6862873421732043227152) (lf 10403045515) (lf 10403045515)) (node (lf 90068884478223274941366282) (lf 1044957718224109576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 8560054939110678544396) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 9003083092232709718120) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605750792) (lf 7379472332187444281368) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 61026184060967) (lf 14161281086) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 6567833605142233874452) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846332147)) (node (node (lf 1261056275853262856) (lf 7822257243650597011486) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 64325524299827) (lf 1044957720908464176) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023647) (lf 127554087092286) (lf 2023647) (lf 2023647)) (lf 3473693))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 116560447045686) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576148527) (lf 792708305369038856) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990891) (lf 8781496949281563050026) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 6862900443329807499280) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538393350187) (lf 1004392886386851854) (lf 33538393350187) (lf 33538393350187)) (node (lf 13758980235) (lf 9002857861673805905932) (lf 13758980235) (lf 13758980235)) (lf 1941613)) (node (node (lf 114910844559501) (lf 112160387203096) (lf 114910844559501) (lf 114910844559501)) (node (lf 131403519221931) (lf 950367284521107492) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912858284177) (lf 9003074038853966594068) (lf 114912858284177) (lf 114912858284177)) (lf 17114783987)) (node (node (lf 3959660571) (lf 7379535391378320605224) (lf 3959660571) (lf 3959660571)) (node (lf 12685058213) (lf 950367286131720252) (lf 12685058213) (lf 12685058213)) (node (lf 1008925627771322520) (lf 6936723459416915230756) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3227943))) (node (node (node (lf 1122313) (lf 1597468) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 17047289928) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 6936615359831718608908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1071953475719905328) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 6863008529720864587792) (lf 87420906365067) (lf 87420906365067)) (node (lf 59927477723173) (lf 1071979316391034894) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 6936768483318561112078) (lf 114912724082829) (lf 114912724082829)) (lf 140203773452495)) (node (node (lf 15944596496403) (lf 837764092583575580) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941189333009) (lf 1004406082137194534) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728659) (lf 1044926383753330726) (lf 1728659) (lf 1728659)) (lf 7852630077)) (node (node (lf 10551960965571011592206) (lf 98967589650476) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12282388631) (lf 134155384815678) (lf 12282388631) (lf 12282388631)) (node (lf 1728715) (lf 8560081973902582349860) (lf 1728715) (lf 1728715)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 102266258800686) (lf 15100813457) (lf 15100813457)) (node (lf 103916399648939) (lf 6493884492663606050824) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 6936768496512700645414) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793297612932) (lf 12483584058) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 950350789967396872) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165191) (lf 6493992581253686394892) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 8560226102284798001212) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 6420178589958019465240) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709976289488486564) (lf 1099000914557960212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028331806735) (lf 6125057704176870785044) (lf 61028331806735) (lf 61028331806735)) (lf 7315726417)) (node (node (lf 10268893319) (lf 139651801792540) (lf 10268893319) (lf 10268893319)) (node (lf 92487031301390908245950482) (lf 950367284923760682) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 680007) (lf 846774597218435122) (lf 680007) (lf 680007)) (lf 3408145))) (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (node (lf 99517413531813) (lf 112162266251316) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094124077) (lf 6493992579054663139336) (lf 4094124077) (lf 4094124077)) (node (lf 876611) (lf 6567833617236861780010) (lf 876611) (lf 876611))) (node (node (lf 13624500363) (lf 1008889889078575120) (lf 13624500363) (lf 13624500363)) (node (lf 129204361732267) (lf 1098994316682887176) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311039013001) (lf 6936768482219049484300) (lf 119311039013001) (lf 119311039013001)) (lf 8255266859)) (node (node (lf 97316511015053) (lf 6715398552731947221016) (lf 97316511015053) (lf 97316511015053)) (node (lf 34637770743847) (lf 134151156957279) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436465229) (lf 8707655917696434176020) (lf 5436465229) (lf 5436465229)) (lf 16846315699)) (node (node (lf 10805780631) (lf 113260301500446) (lf 10805780631) (lf 10805780631)) (node (lf 33538661720085) (lf 1099000916437008432) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023575) (lf 1044942876427747396) (lf 2023575) (lf 2023575)) (lf 3408159))) (node (node (node (lf 1006706695) (lf 878288798419763216) (lf 1006706695) (lf 1006706695)) (node (lf 127005338443943) (lf 112162668904506) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548465) (lf 7674692286165279014920) (lf 1548465) (lf 1548465)) (node (lf 1990819) (lf 8781713122063677227050) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 6862945479326081286160) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 1004396184921784334) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 8781713105571002810380) (lf 59928551710789) (lf 59928551710789)) (lf 7315497005)) (node (node (lf 6493974569610265067656) (lf 15033630744) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 96218744414351) (lf 1062965521542905892) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556881) (lf 801730904363253796) (lf 123709085556881) (lf 123709085556881)) (lf 1144050111280365750)) (node (node (lf 12550660251) (lf 1144024267789762600) (lf 12550660251) (lf 12550660251)) (node (lf 16443154597) (lf 1062972120223285308) (lf 16443154597) (lf 16443154597)) (node (lf 680011) (lf 6494019616045590200356) (lf 680011) (lf 680011)) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 123156242350110) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 17047322700) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713432342661) (lf 6493920523659648335884) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 8781695110963702595632) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 7527109330774125920272) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318390292621) (lf 950349691261059092) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 7674692289463813898254) (lf 130306155323589) (lf 130306155323589)) (lf 1144045712696983726)) (node (node (lf 46732801187861) (lf 139649519812636) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703017) (lf 950373881725190182) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632900) (lf 846770199171924010) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204511772894)) (node (node (lf 86441664369572064459407374) (lf 1144016571476688940) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1499317) (lf 1071972722945146948) (lf 1499317) (lf 1499317)) (node (lf 1663131) (lf 8560090981101837107236) (lf 1663131) (lf 1663131)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 1008918478394589230) (lf 352291) (lf 352291)) (node (lf 138001260109995) (lf 6936615357632695353352) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709622460577) (lf 8707655927592038826022) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1006739467) (lf 13826023502) (lf 1006739467) (lf 1006739467)) (node (lf 11879653513) (lf 1004399483054063624) (lf 11879653513) (lf 11879653513)) (node (lf 57729796874309) (lf 8707601870102859120652) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 8707908141265799938108) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898505) (lf 86871619387416) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707709976289488437388) (lf 116009886548010) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929432590) (lf 6936714443421567451156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7315529777)) (node (node (lf 10671546503) (lf 92369580261406) (lf 10671546503) (lf 10671546503)) (node (lf 6863008549520194945170) (lf 1062965521945559082) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1827033) (lf 103364830937148) (lf 1827033) (lf 1827033)) (lf 3293461))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 139653010587700) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074909) (lf 8781388844198808289288) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 8560081977201117233194) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 810727101253779472) (lf 42333143965709) (lf 42333143965709)) (node (lf 129205167055019) (lf 950352989259120652) (lf 129205167055019) (lf 129205167055019)) (node (lf 7969930299079227113608) (lf 8707655913298387664908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726091)) (node (node (lf 114908697059465) (lf 1008906382290108440) (lf 114908697059465) (lf 114908697059465)) (node (lf 61027123585067) (lf 1004396186398179364) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436465169) (lf 9002812830075578630164) (lf 5436465169) (lf 5436465169)) (lf 7852433461)) (node (node (lf 10268876937) (lf 17046945822) (lf 10268876937) (lf 10268876937)) (node (lf 11363464594523139899412) (lf 950367285460631602) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5973385241) (lf 1071971071261786192) (lf 5973385241) (lf 5973385241)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 734173610880778264) (lf 10134560903) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 139653010636858) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12617908384) (lf 9002857859474782650376) (lf 12617908384) (lf 12617908384)) (node (lf 7852597349) (lf 9002812845468741419056) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401546) (lf 7527046280379342618640) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926403964941) (lf 1004406080526581774) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 846764700405825550) (lf 59928551661581) (lf 59928551661581)) (lf 130307833233580)) (node (node (lf 3422724115) (lf 123155905757212) (lf 3422724115) (lf 3422724115)) (node (lf 792729753094504590) (lf 1098994318561935396) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1008921229322190992) (lf 936838893184614436) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114816747)) (node (node (lf 33537050976269) (lf 1144027566324695080) (lf 33537050976269) (lf 33537050976269)) (node (lf 134702859460757) (lf 1099000917242314812) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 8560054952304818077732) (lf 1827037) (lf 1827037)) (lf 3178801))) (node (node (node (lf 79791760605864921497911300) (lf 819750800632234030) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 17047339086) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747289221) (lf 738678309214519308) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 846774590641766450) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198713999) (lf 7600959357463881646096) (lf 113811198713999) (lf 113811198713999)) (node (lf 130303739125925) (lf 1004399483859370004) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 8707908115977032499214) (lf 130306155323533) (lf 130306155323533)) (lf 9372022478413690945710)) (node (node (lf 117110136316053) (lf 837768490630152220) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 1062972118746890278) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206549) (lf 1062942981286101034) (lf 134705007206549) (lf 134705007206549)) (lf 3162371)) (node (node (lf 8191075032088930599054) (lf 7822338316140471222316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1482921) (lf 1062977069569114216) (lf 1482921) (lf 1482921)) (node (lf 6241820749) (lf 7674692301558441803812) (lf 6241820749) (lf 6241820749)) (lf 3244349)))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 116559910174766) (lf 1400995) (lf 1400995)) (node (lf 1126003273486385306) (lf 765699906710355976) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1013431976714698912) (lf 8560136018197622521894) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9597722763) (lf 1835075) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 1004406080123928584) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 6936723446222775697420) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 9003074060844199149628) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44533509398541) (lf 7527028270378879615000) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189349391) (lf 122607493185586) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 8560036929110215540756) (lf 131405532684431) (lf 131405532684431)) (lf 663601)) (node (node (lf 1261021641035644936) (lf 95668115193886) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8929061901273685835922) (lf 1004400585250062384) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728711) (lf 1062952876890751036) (lf 1728711) (lf 1728711)) (lf 3522841))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 1008918478931460150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685107373) (lf 8707610875103090622472) (lf 12685107373) (lf 12685107373)) (node (lf 1925351) (lf 846770192595255338) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017446539126980612) (lf 9663905808) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 1062972117002059788) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443753096) (lf 7674692288364302270476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943787)) (node (node (lf 97316510998665) (lf 7600959361861928157208) (lf 97316510998665) (lf 97316510998665)) (node (lf 61027123585039) (lf 950362886474530852) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858317001) (lf 9002893894868871446548) (lf 114912858317001) (lf 114912858317001)) (lf 134706416484532)) (node (node (lf 14563942553) (lf 7379508369780556333096) (lf 14563942553) (lf 14563942553)) (node (lf 12148170901) (lf 1071972721737187378) (lf 12148170901) (lf 12148170901)) (node (lf 14564368537) (lf 1071986464424575084) (lf 14564368537) (lf 14564368537)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 113263120072776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 9003074032256896827400) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 8560136023695180660784) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 1008901983706660880) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538393350157) (lf 1044957718626762766) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 6936714440123032567822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307430383788)) (node (node (lf 12013707411) (lf 918826688060915740) (lf 12013707411) (lf 12013707411)) (node (lf 1071952929991475342) (lf 1004399485067329574) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 679955) (lf 765703206855852070) (lf 679955) (lf 679955)) (lf 1144052310303654074)) (node (node (lf 10478164998020038606860) (lf 15033761832) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 34638307680295) (lf 129757338239038) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810587) (lf 6567833613938326896676) (lf 1810587) (lf 1810587)) (lf 3162419))) (node (node (node (lf 84122371432581) (lf 954862087988478004) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879653543) (lf 1004379691844468744) (lf 11879653543) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 846764700271607820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 9002857882564526833714) (lf 7047274535) (lf 7047274535))) (node (node (lf 113811198828687) (lf 7600977371862391160848) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390243469) (lf 122605479116820) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 792721505279934484) (lf 130306960629901) (lf 130306960629901)) (lf 7449976881)) (node (node (lf 954862087250813074) (lf 12214255644) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11879686313) (lf 1099000915765919782) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406036) (lf 846773497706807344) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293443)) (node (node (lf 999886538786652302) (lf 113261241024556) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1531963) (lf 1099005867393450088) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 9002857874867945439268) (lf 6241755165) (lf 6241755165)) (lf 3547567))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 98967723868206) (lf 10805780625) (lf 10805780625)) (node (lf 94905178124558541550665754) (lf 1099009165123027054) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135106764) (lf 8781713118765142343716) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 6198790635083801870468) (lf 123157517459510) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 122606285029384) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 1071944681640542220) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 1071960072789671996) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842271574581174406) (lf 123155503087640) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 130303739076749) (lf 1062972117538930708) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1044923084413141012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 909361)) (node (node (lf 3691241495) (lf 13422362652) (lf 3691241495) (lf 3691241495)) (node (lf 32439284441139) (lf 1004406082405629994) (lf 32439284441139) (lf 32439284441139)) (node (lf 729159) (lf 1062946279820984368) (lf 729159) (lf 729159)) (lf 3260685))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 102266661453876) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33539064504349) (lf 1062937482117349384) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 8707908129171172032550) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 7379382255796850196496) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 1062965519663857672) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455598217) (lf 8707628891700623392780) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 9003083094431732973676) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605734408) (lf 7527046284777389129752) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 34637904994319) (lf 127557510103144) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 6936768486617095995412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515)) (node (node (lf 1261056275853246472) (lf 102265185058846) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 29140480991253) (lf 1062965522348212272) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826967) (lf 129753110380606) (lf 1826967) (lf 1826967)) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 15033876534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 8560081958509419560968) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925315) (lf 1062942977796063274) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 86871082516496) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 950350790370050062) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 8707745985290935238668) (lf 13893197963) (lf 13893197963)) (lf 893005)) (node (node (lf 97317584773257) (lf 113259898847256) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524477583) (lf 950373881590972452) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573265) (lf 747687708834709540) (lf 123709085573265) (lf 123709085573265)) (lf 17114783975)) (node (node (lf 3959676955) (lf 102265856147496) (lf 3959676955) (lf 3959676955)) (node (lf 12685058197) (lf 1044951124644003900) (lf 12685058197) (lf 12685058197)) (node (lf 761931) (lf 8560036937906308562980) (lf 761931) (lf 761931)) (lf 3309863))) (node (node (node (lf 13745036271623) (lf 783715955963707422) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786663433) (lf 113263388508236) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 720657313635139596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 8560172052492199690288) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387275) (lf 100065222246416) (lf 96216999387275) (lf 96216999387275)) (node (lf 59926403915789) (lf 1098994317085540366) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 792711603903922190) (lf 130305886871749) (lf 130305886871749)) (lf 140203773452463)) (node (node (lf 29139004497941) (lf 918828887084204060) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719401) (lf 116009617309734) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 1071947981517602854) (lf 1744981) (lf 1744981)) (lf 14020074998952721350716)) (node (node (lf 10551960982613777399830) (lf 6863008545114027376684) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16577388723) (lf 1044951125180874820) (lf 16577388723) (lf 16577388723)) (node (lf 2056403) (lf 8707655926492527198244) (lf 2056403) (lf 2056403)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 1008894837821472912) (lf 1144016571610906670) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103916399583387) (lf 6936606350433440595976) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 792724798043455526) (lf 1827023) (lf 1827023))) (node (node (lf 7379454317793767399558) (lf 13087752250) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342749833) (lf 1004393985495842824) (lf 11342749833) (lf 11342749833)) (node (lf 8486430125394151096454) (lf 6936714439023520940044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 8707800054874742849596) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 6641539518842936737816) (lf 26939175854093) (lf 26939175854093)) (node (lf 8707655931444491223180) (lf 116009483894820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465414) (lf 6272631656766815633428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7315726385)) (node (node (lf 12282175639) (lf 14227767324) (lf 12282175639) (lf 12282175639)) (node (lf 92487031319405306755432466) (lf 950373881993625642) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 581655) (lf 97867272798258) (lf 581655) (lf 581655)) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 125905692598437) (lf 113261777895476) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094124061) (lf 6936714436824497684488) (lf 4094124061) (lf 4094124061)) (node (lf 942147) (lf 6936768498711723900970) (lf 942147) (lf 942147))) (node (node (lf 7453250302387237781643) (lf 83572547584016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 1099000913752653832) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035209) (lf 7231916387398939181068) (lf 128107132035209) (lf 128107132035209)) (lf 7181262891)) (node (node (lf 114908697059469) (lf 1008901984243531800) (lf 114908697059469) (lf 114908697059469)) (node (lf 25841409253391) (lf 950350791846445092) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523155985) (lf 9002803822876323872788) (lf 44535523155985) (lf 44535523155985)) (lf 9224480056519836713138)) (node (node (lf 10268893321) (lf 116558836432926) (lf 10268893321) (lf 10268893321)) (node (lf 64325524299813) (lf 950362887414054962) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002143725928598) (lf 1062957274937262148) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3440927))) (node (node (node (lf 2617319431) (lf 819744752043212816) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 113262180548666) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548449) (lf 8560136001704948105224) (lf 1548449) (lf 1548449)) (node (lf 1597603) (lf 9003074050948594499626) (lf 1597603) (lf 1597603))) (node (node (lf 774698310208405636) (lf 7822176171160722800656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964965) (lf 1004399483456716814) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 9003074034455920082956) (lf 59928820162629) (lf 59928820162629)) (lf 130307900154029)) (node (node (lf 7674638247921714299016) (lf 139653010358296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403384971431) (lf 1062972118612672548) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085524113) (lf 846766900637040676) (lf 123709085524113) (lf 123709085524113)) (lf 2056315)) (node (node (lf 12550627475) (lf 7822338313941447966760) (lf 12550627475) (lf 12550627475)) (node (lf 16443154581) (lf 1071972722408276028) (lf 16443154581) (lf 16443154581)) (node (lf 1007691) (lf 6567806592340562624548) (lf 1007691) (lf 1007691)) (lf 3260715))) (node (node (node (lf 40134926016521) (lf 13087522846) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 116562057658446) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377215173) (lf 6936642381429482881036) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 9003056039848619868208) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431687) (lf 102264245534736) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304007577771) (lf 950350790772703252) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 8560136005003482988558) (lf 114912724033677) (lf 114912724033677)) (lf 1076488969238724782)) (node (node (lf 83418980840616371656237060) (lf 927837185984806940) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288702993) (lf 1044951123167608870) (lf 3288702993) (lf 3288702993)) (node (lf 102762089264516544363790356) (lf 93469226287146) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204511707358)) (node (node (lf 88521357615247) (lf 7527172396562072010796) (lf 88521357615247) (lf 88521357615247)) (node (lf 12282405033) (lf 1098994320709419076) (lf 12282405033) (lf 12282405033)) (node (lf 2056347) (lf 8707664933691781955620) (lf 2056347) (lf 2056347)) (lf 3473723)))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 1144026467215704110) (lf 417827) (lf 417827)) (node (lf 846779546229620890) (lf 720657313366704136) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1013431976714764496) (lf 8560090982201348735014) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2885787659) (lf 14228676692) (lf 2885787659) (lf 2885787659)) (node (lf 128104984289417) (lf 950357387037261832) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 8781388846397831544844) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 8781695117560772362300) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44533509398543) (lf 6420223625954293252120) (lf 44533509398543) (lf 44533509398543)) (node (lf 1433647) (lf 122606956314666) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 8560027921910960783380) (lf 131405666967755) (lf 131405666967755)) (lf 860241)) (node (node (lf 12282224791) (lf 1144006674932367390) (lf 12282224791) (lf 12282224791)) (node (lf 8929061901273753084066) (lf 1071972721200316458) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1777863) (lf 882808891795603516) (lf 1777863) (lf 1777863)) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 17047126068) (lf 125905692565637) (lf 125905692565637)) (node (lf 4094009373) (lf 6494001586253917896712) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 8707655929791062081578) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 837748699420655632) (lf 42334217707533) (lf 42334217707533)) (node (lf 6862972516324592599178) (lf 1004399483322499084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560226109437932765320) (lf 9002803818478277361676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726059)) (node (node (lf 114909770817679) (lf 100065759117336) (lf 114909770817679) (lf 114909770817679)) (node (lf 61026049810447) (lf 950356289404665892) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448841) (lf 8707709960891962720276) (lf 5436448841) (lf 5436448841)) (lf 134705544077493)) (node (node (lf 14563877013) (lf 94569274638376) (lf 14563877013) (lf 14563877013)) (node (lf 11363716799950764785684) (lf 950373882530496562) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5973286937) (lf 1062977066146562152) (lf 5973286937) (lf 5973286937)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 810737553325326360) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 17047175226) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565315) (lf 8707908112678497615880) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 846773491130138672) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 94567664025616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538393350181) (lf 116008006696974) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 87970460188686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1067481769849749676)) (node (node (lf 82814444134824463330082835) (lf 10603446300) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1071953480082866342) (lf 1099000915631702052) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1008921229322158224) (lf 1044925284241702948) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114816699)) (node (node (lf 10478020865789331144716) (lf 1008922876038512680) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 134702322458773) (lf 127557509644350) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 8707628904894762926116) (lf 1810643) (lf 1810643)) (lf 3211569))) (node (node (node (lf 79791760605869319544422404) (lf 123156980588590) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766245) (lf 15034122324) (lf 11342766245) (lf 11342766245)) (node (lf 125907840311429) (lf 765699906978791436) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 7674692309255023198258) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 7822320286348798918672) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915460059277) (lf 950357387842568212) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629957) (lf 738678309751390228) (lf 130306960629957) (lf 130306960629957)) (lf 7449976937)) (node (node (lf 117110136283269) (lf 123157382332444) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318524526737) (lf 1071972720931880998) (lf 97318524526737) (lf 97318524526737)) (node (lf 134704470204565) (lf 1071950180540858410) (lf 134704470204565) (lf 134704470204565)) (lf 3227907)) (node (node (lf 999887088878043286) (lf 1008918478260371500) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1482905) (lf 1062977070374420584) (lf 1482905) (lf 1482905)) (node (lf 761941) (lf 8560136017098110894116) (lf 761941) (lf 761941)) (lf 3277117)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 15033810990) (lf 1466531) (lf 1466531)) (node (lf 9224218816401005428890) (lf 792721504474628104) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1013431976446263456) (lf 8707709970787567370278) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10403029131) (lf 1835203) (lf 10403029131) (lf 10403029131)) (node (lf 32438747504683) (lf 116007604043784) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 8560036924712169029644) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1049465172316979368) (lf 8707800059272789360708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44533509398537) (lf 7822176175558769311768) (lf 44533509398537) (lf 44533509398537)) (node (lf 61026184060971) (lf 103364831109180) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297862) (lf 6494019607249497178132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1990771)) (node (node (lf 10330573011789929414664) (lf 1144009973467299870) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1482805) (lf 950362887279837232) (lf 1482805) (lf 1482805)) (node (lf 2023635) (lf 1098981673909780540) (lf 2023635) (lf 2023635)) (lf 3375389))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 112162400469046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399665325) (lf 8781397851398063046664) (lf 103916399665325) (lf 103916399665325)) (node (lf 1990887) (lf 7674692304856976687146) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017453136196747268) (lf 139647640633360) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633913991695749628042) (lf 1099000914021089292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 8560136003903971360780) (lf 1663051) (lf 1663051)) (lf 16846250155)) (node (node (lf 114908697043081) (lf 7822320290746845429784) (lf 114908697043081) (lf 114908697043081)) (node (lf 91277957943850287122169870) (lf 1004406082002976804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085573325) (lf 9002947938064399990804) (lf 123709085573325) (lf 123709085573325)) (lf 1103514964915290292)) (node (node (lf 14563877001) (lf 98967321215016) (lf 14563877001) (lf 14563877001)) (node (lf 16443154611) (lf 1098994319501459506) (lf 16443154611) (lf 16443154611)) (node (lf 15101272265) (lf 1099008062188847212) (lf 15101272265) (lf 15101272265)) (lf 3326245))) (node (node (node (lf 11208417415) (lf 112163272884252) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 720654015100207116) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8707709976285125509168) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 95667175669776) (lf 43432789811215) (lf 43432789811215)) (node (lf 59927477755949) (lf 1062965520066510862) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939107644646129676) (lf 6936723447322287325198) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1957999)) (node (node (lf 12013723795) (lf 954855485616750620) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 950357389050527782) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 846768000148668454) (lf 1745107) (lf 1745107)) (lf 958573)) (node (node (lf 85837127663780156267462668) (lf 139653010489384) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11437512784544503578646) (lf 130856044576830) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827019) (lf 6936768495413189017636) (lf 1827019) (lf 1827019)) (lf 3195187))) (node (node (node (lf 110510650499205) (lf 123157383241780) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121824393) (lf 950337595827666952) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412634141899923931268) (lf 87970325970956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1062947375842574386) (lf 7449927719) (lf 7449927719))) (node (node (lf 6420178585566483398790) (lf 112159850332176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304007577765) (lf 950367283447365652) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 801728704534691860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 909417)) (node (node (lf 954862087049461892) (lf 918836583665713180) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11879686289) (lf 950356289807319082) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 96767761170480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3318163)) (node (node (lf 88521357598865) (lf 116559775957036) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638710399027) (lf 1071986467847127148) (lf 34638710399027) (lf 34638710399027)) (node (lf 761885) (lf 8707800041680603316260) (lf 761885) (lf 761885)) (lf 3178821))))) (node (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 100067235512366) (lf 123705863905425) (lf 123705863905425)) (node (lf 94905178124558541550600218) (lf 720652915320127496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 9003074047650059616292) (lf 778319) (lf 778319))) (node (node (lf 7379382255801213173892) (lf 12215148598) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879653541) (lf 950349690455752712) (lf 11879653541) (lf 11879653541)) (node (lf 15503794375) (lf 1098966279404814348) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 7674728343549600366652) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842271574514024582) (lf 10200776728) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 130304812884109) (lf 1071972719723921428) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 1062937482922655764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449747505)) (node (node (lf 10268893331) (lf 13690830876) (lf 10268893331) (lf 10268893331)) (node (lf 92484965266054652776169490) (lf 116009885745194) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 974937) (lf 1071953479075741744) (lf 974937) (lf 974937)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 109963242962996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094124085) (lf 1098966279136378888) (lf 4094124085) (lf 4094124085)) (node (lf 942183) (lf 8781695105466144456742) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 7600743184681767469072) (lf 13624270987) (lf 13624270987)) (node (lf 102816082665643) (lf 1062972116733624328) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595131529) (lf 8781415867995595816972) (lf 128106595131529) (lf 128106595131529)) (lf 7315742763)) (node (node (lf 79724190736521) (lf 94568200896536) (lf 79724190736521) (lf 79724190736521)) (node (lf 61027123601455) (lf 127558315409512) (lf 61027123601455) (lf 61027123601455)) (node (lf 1712209) (lf 7674638249566820237332) (lf 1712209) (lf 1712209)) (lf 16846348531)) (node (node (lf 10268893333) (lf 109961766567966) (lf 10268893333) (lf 10268893333)) (node (lf 64324987412517) (lf 1062972119417978928) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023623) (lf 130852622024766) (lf 2023623) (lf 2023623)) (lf 3522845))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 17047142454) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576082975) (lf 8707655911099364409352) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 8707800044979138199594) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 1144001176434622480) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416811) (lf 1004393985898496014) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 8707800028486463782924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 892973)) (node (node (lf 114909770817673) (lf 1008922874964770840) (lf 114909770817673) (lf 114909770817673)) (node (lf 131403519221927) (lf 1044951123033391140) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085556937) (lf 765702107344224292) (lf 123709085556937) (lf 123709085556937)) (lf 17114783927)) (node (node (lf 10671579283) (lf 7822320299542938452008) (lf 10671579283) (lf 10671579283)) (node (lf 16443220149) (lf 1044957721713770556) (lf 16443220149) (lf 16443220149)) (node (lf 1007709) (lf 8781397866791225835556) (lf 1007709) (lf 1007709)) (lf 3162411))) (node (node (node (lf 13745036271621) (lf 810737553727979550) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128487) (lf 116561923440716) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 6051198665889813790732) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 8707746005082144538672) (lf 15638241477) (lf 15638241477))) (node (node (lf 113809185431691) (lf 1144014370574352400) (lf 113809185431691) (lf 113809185431691)) (node (lf 59927477723149) (lf 116009215361044) (lf 59927477723149) (lf 59927477723149)) (node (lf 112713566560397) (lf 846754799432466446) (lf 112713566560397) (lf 112713566560397)) (lf 140203773255855)) (node (node (lf 46731190542357) (lf 954857684640038940) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719377) (lf 122606687076390) (lf 3288719377) (lf 3288719377)) (node (lf 51132995510293) (lf 792727003643379754) (lf 51132995510293) (lf 51132995510293)) (lf 140204578889967)) (node (node (lf 10551960982613777399822) (lf 100067101294636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16577388711) (lf 1062965523690389572) (lf 16577388711) (lf 16577388711)) (node (lf 1728667) (lf 9002803831672416895012) (lf 1728667) (lf 1728667)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 7527172397661583638574) (lf 303139) (lf 303139)) (node (lf 138001394393259) (lf 8559919828922833928200) (lf 138001394393259) (lf 138001394393259)) (node (lf 2089183) (lf 7674638259462424887334) (lf 2089183) (lf 2089183))) (node (node (lf 7379454317793767399556) (lf 13423370312) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637749925) (lf 950352988990685192) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 7674584201973245181964) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 8781587031169715273788) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898509) (lf 7822131139562495524888) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709976289488486540) (lf 122606553661476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100948774286038799349235726) (lf 6493992585651732906004) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 893009)) (node (node (lf 10671546515) (lf 1835036) (lf 10671546515) (lf 10671546515)) (node (lf 102816619602099) (lf 1044951123436044330) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038938879508502) (lf 1062947379332612146) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 116560312827956) (lf 99517145063557) (lf 99517145063557)) (node (lf 33538661785629) (lf 8560027915313891016712) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 792726997066711082) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 1143997877899690000) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 122606285062156) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906121) (lf 7674638245168773726220) (lf 128107668906121) (lf 128107668906121)) (lf 16040960235)) (node (node (lf 88520417992841) (lf 95667712540696) (lf 88520417992841) (lf 88520417992841)) (node (lf 61026049810471) (lf 1004393987374891044) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465225) (lf 6936777493816350752788) (lf 5436465225) (lf 5436465225)) (lf 2007157)) (node (node (lf 88520954912905) (lf 1144030864188538910) (lf 88520954912905) (lf 88520954912905)) (node (lf 64325524299797) (lf 116010422616114) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777753) (lf 1098986071956291652) (lf 1777753) (lf 1777753)) (lf 3473695))) (node (node (node (lf 2617368583) (lf 878301992559493136) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 116560715481146) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685025441) (lf 8707709954294892953608) (lf 12685025441) (lf 12685025441)) (node (lf 8929278100447367282850) (lf 7674647272159237783600) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918813498284261508) (lf 92368640737296) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538124898317) (lf 950357387439915022) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388872717) (lf 6936642382528994508814) (lf 44535388872717) (lf 44535388872717)) (lf 130307497500845)) (node (node (lf 7674638256168252850312) (lf 17046896664) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 131403384971407) (lf 1071972720797663268) (lf 131403384971407) (lf 131403384971407)) (node (lf 1008921229322191048) (lf 90170691403812) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1007675)) (node (node (lf 12550627467) (lf 1008918477991936040) (lf 12550627467) (lf 12550627467)) (node (lf 103915996881045) (lf 1071979319478042684) (lf 103915996881045) (lf 103915996881045)) (node (lf 614427) (lf 6936741473815424745508) (lf 614427) (lf 614427)) (lf 3309867))) (node (node (node (lf 40134926082057) (lf 918841537910636588) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 1144030867409764430) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 8707529812508821061644) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 8781713125362212110384) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938927759) (lf 1144016569597640720) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915460059301) (lf 1004393986301149204) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960662733) (lf 8707709957593427836942) (lf 130306960662733) (lf 130306960662733)) (lf 1144045712696787118)) (node (node (lf 117108257235091) (lf 11677319196) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288670225) (lf 1044957720237375526) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400632852) (lf 882798996190953514) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204243271902)) (node (node (lf 88521357582479) (lf 109962706092076) (lf 88521357582479) (lf 88521357582479)) (node (lf 1499305) (lf 1099000917779185732) (lf 1499305) (lf 1499305)) (node (lf 9224371956932425629850) (lf 9002812838871671652388) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506491)))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 113261375242286) (lf 1351843) (lf 1351843)) (node (lf 1126003273486450858) (lf 6936642379230459625480) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8302034753247350751392) (lf 846767993571999782) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 2885804043) (lf 1835043) (lf 2885804043) (lf 2885804043)) (node (lf 15637749897) (lf 1004400582565707784) (lf 15637749897) (lf 15637749897)) (node (lf 57729259970569) (lf 9002749775282748817420) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 9003056046445689634876) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175837705) (lf 6715371531134182948888) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189349415) (lf 122607358967856) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 8707601874500905631764) (lf 131405666967695) (lf 131405666967695)) (lf 860209)) (node (node (lf 12282159239) (lf 7527046288075924013086) (lf 12282159239) (lf 12282159239)) (node (lf 8929043885775664726162) (lf 1071979318270083114) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023641) (lf 936852087324147772) (lf 2023641) (lf 2023641)) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 102266795671606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11658617006051033448476) (lf 6936723444023752441864) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1876163) (lf 9002803834970951778346) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 918813493921284112) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810658) (lf 950362884863918092) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8560262138234951729288) (lf 846753699920838668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846282987)) (node (node (lf 114910844559503) (lf 7379535382582227583000) (lf 114910844559503) (lf 114910844559503)) (node (lf 34637770711055) (lf 1004399484933111844) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 9002857866071852417044) (lf 5436448785) (lf 5436448785)) (lf 134706416615636)) (node (node (lf 10805780617) (lf 95668786282536) (lf 10805780617) (lf 10805780617)) (node (lf 12685058227) (lf 1044951123972915250) (lf 12685058227) (lf 12685058227)) (node (lf 15101272277) (lf 1071984265401319528) (lf 15101272277) (lf 15101272277)) (lf 3227941))) (node (node (node (lf 10134610055) (lf 819744752580083736) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 7600977402648716738632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 8781695088973470040072) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 7231970450385677025328) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891648401540) (lf 6862972500923845558288) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 122605076463630) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 1044923084010487822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130307833036972)) (node (node (lf 10134659219) (lf 783718697226534940) (lf 10134659219) (lf 10134659219)) (node (lf 1071953480082866318) (lf 950352991003951142) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1008921229187940496) (lf 1062939682751217700) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16846315707)) (node (node (lf 10478164980977407000588) (lf 116559507521576) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9002857884217955877012) (lf 127558314950718) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 8781415881189735350308) (lf 1810635) (lf 1810635)) (lf 3244337))) (node (node (node (lf 84122371432583) (lf 13087653934) (lf 84122371432583) (lf 84122371432583)) (node (lf 92919941079177) (lf 17047388244) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377182341) (lf 792721504743063564) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 8560136024794692288562) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911367) (lf 109960827043856) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812884139) (lf 950362885400789012) (lf 130304812884139) (lf 130304812884139)) (node (lf 121509793800333) (lf 747685509006147604) (lf 121509793800333) (lf 121509793800333)) (lf 909421)) (node (node (lf 810731505810817156) (lf 12080021532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702697) (lf 1071979318001647654) (lf 11879702697) (lf 11879702697)) (node (lf 9003002018649834406084) (lf 1098971778305130538) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3252619)) (node (node (lf 999887088878043278) (lf 112161729380396) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1384601) (lf 1071984268823871592) (lf 1384601) (lf 1384601)) (node (lf 6241820701) (lf 8707709969688055742500) (lf 6241820701) (lf 6241820701)) (lf 3309885)))) (node (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 139653010538542) (lf 1351717) (lf 1351717)) (node (lf 1126002723126591642) (lf 846764700003172360) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876645) (lf 8781496947082539794470) (lf 876645) (lf 876645))) (node (node (lf 11476770955) (lf 2080963) (lf 11476770955) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 950367282642059272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485877768) (lf 6494019602851450667020) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108541313192) (lf 8781713136357328388164) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10035389073414974177288) (lf 92369177608216) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34637904994343) (lf 103364831207484) (lf 34637904994343) (lf 34637904994343)) (node (lf 8191291231262545068174) (lf 8707628896098669903892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852679219)) (node (node (lf 1261056275853262868) (lf 98966650126366) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 33538661834789) (lf 1004406082808283184) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728663) (lf 107762877497406) (lf 1728663) (lf 1728663)) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1144026467752575030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 8707628889501600137224) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 8560136020396645777450) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 6420178585559972954128) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417261) (lf 950340894765252622) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 8707709956493916209164) (lf 5302231115) (lf 5302231115)) (lf 15772246187)) (node (node (lf 97317584773261) (lf 109961363914776) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524510375) (lf 116009483092004) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858316945) (lf 9003056024455457079316) (lf 114912858316945) (lf 114912858316945)) (lf 134705476960436)) (node (node (lf 7969714099905612644488) (lf 100066832859176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995749) (lf 116011093704764) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272217) (lf 6494001601647080685604) (lf 15101272217) (lf 15101272217)) (lf 3162407))) (node (node (node (lf 13356032135) (lf 116561319460892) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663461) (lf 1144030867007111240) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 6051171644292049518604) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 8781496952580097933360) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863553039) (lf 1144009972527775760) (lf 43433863553039) (lf 43433863553039)) (node (lf 59926672416781) (lf 1062972117136277518) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114897932) (lf 8781397854696597929998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449731119)) (node (node (lf 7748434236364146507923) (lf 11274616860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 1004400584578973734) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 91270203031590) (lf 1728707) (lf 1728707)) (lf 958525)) (node (node (lf 10478164998020038557708) (lf 17047027752) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11437512784544503480342) (lf 130856849883198) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056415) (lf 792723698531827748) (lf 2056415) (lf 2056415)) (lf 3227955))) (node (node (node (lf 110512261111941) (lf 12080930868) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289447) (lf 1004380791356112904) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 882793497290637324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 936852081955291196) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 116557896908816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304007577741) (lf 1044951121959649300) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 846764700808478740) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449944145)) (node (node (lf 954862087250813060) (lf 954865381221548060) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11879653521) (lf 1004399485335765034) (lf 11879653521) (lf 11879653521)) (node (lf 9003002017000365523092) (lf 882802294725836848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3547567)) (node (node (lf 10805829785) (lf 15033794604) (lf 10805829785) (lf 10805829785)) (node (lf 34638710399019) (lf 1071986468652433516) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305045) (lf 8707908128071660404772) (lf 15101305045) (lf 15101305045)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p24557 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15b27ecc0b303b53f5e4fd854113dd3dd60b58f748fcf05ac0ec43df8f5a1f9c1ef477b800a20b43bd4fd58cc6193a0cfc181033d3e1603481a29ed3183c7b44ead8c1211247564c3d8b5206fa619c79f0f151e3e3fd878e9247315c61982631879203e424880e8b1301a40368922834b086c7c2419b834a16240cd45778aba15da7e9c0b30a5a04827b7c55d1edd11d623a80469fa318fc0104fb78b663eda3e8c8350fa13f3e0b381d89d9f17f40b28fb31f26067a3ccc5fb01661e6476781d69f9b070c212816503b13f2e26085ee9f93182c7b44f098bee059c0c08f7a8f931f2478483709f8f17642ed84189f0718447c14fbf8c163efa7e2c51702053e1e2ed85d31f0d01ee03d807700413f0e30d813708a51f960e283dd87ba10143f287eb90821faa7e0c55908be15aa7dfc5bf0c313ef63708fb89f77120c410c8491042163a7dcc7430e8a193a409c83510253ede0b3819e9f5b02cc641476b8c221d547d6876a9d770e1475d4fb58d0a1a6a7d9c165086607627d8c06b03393ebe33482389d6318447584fad8b4616ac7584f498aba3d223d8c7fb0f613eae300854b0c2d1f9e41c87e69f5320e43cc4fa78e663dea7d2c60f03ea17b43b54fa38ea61d443274fa1802e03527cfc3351cbd1dc630787550ee115ee2ae86030af53e762ae857a8aef119c2bb4f9b898213fa7ccc6630da53e5e2ae85769f2b07647c9c79f0f2d3e460e081811ee20792047cebd033d02360468007011d3e3e37086e50c9d3e360b38f758ab23dd27c5c6650e793e263088f87832a07d20f9c1c901c607ca7bdc5b30ab23dea7c2c6b505713e0e0ca8eb09f0307143a78609030a0e1422284050fd621043d581e49eff121425c4f7d870a0ed2402c8191082201240dc83910353dee2b7819f1ef3206442087969eef183c3b54f758ade206c41c87a103b13dce06e81228f3f21043cf4f7183b21ea63d488490f391b6e30586da844f00c41134f6f8c06119c2bc4f6d8d1e1a342d64f6b8d761baa7b4c7551ecf1d1c3b54f2984321a3c7944f65807603527b1c6850d313d8604f80cc9ebf1e6c3d947c38ce21f0a7aec6630d313d6e15f86d29eb319ac3694f578cca1a627aac6b5013e0be415d40d79e121ed2054c0a90bdd034e069800901ad141e34586bb0a0e096a7a9c6630d0a09fc34c4f518ce21ce27a7c6af06213d363548335012e0a8a419c3450d0a09fc78547f590661fd27a5c097065a0a8a7a4c5ff0af53d060528f409e8f1154269846489cf17bc05084e701a93d163e387b29e8708741de8725072d200641688009e830d0415c4f3f8cc61b4279ec7bf0f653cee31a86430db13ce627484fb0bdd3cde01d81769e6b0bac15d448989120082799c4550ad2118a798c1d31e593cbe107865f075a0892796c093021a02e2795c5b90b593ca602f82589e4f1abc3694f25839e07340104f2384260ffc7794ea58f961ddc7524f218c861baa3b9c77300093c7e08683709e3b073420c4f1b8cde1b4a78cc1d3086d3c5e22a865d0ad2119227ac21700820f3c11f44e589ea13942f747db87860c023cdc83b0fb51dfe3bf879a9e2b17a42814f138fbe20dc3e54f0d9e1a1f6a02dc05b0b59120622b84809e2319fc34d4f0f8cfe1a62786c83b0fe10c0610b803d060208da785c05904ad3c2641e87d49e0f094c12a80110c760af2782c673042e0f2c11c47bf90761efa781c217008a19d411e47c38aea1cfa3bbc7770f853c0635a86d29dff116402d851b0d12123277ec6a705413bee36886b38d621acc2f74ef9802e0ab41cc4ef7842e19cc392823f00160e5a77ac7c1107a1f22777c273042e0cfc77a823b0c6218cc7774ef5800e002412b863b05711f860a983868ef31de43f04ef383a602541678437053e1f1c3f84ef188ae011433a847c8f27115c022867508fd1df63be87928f8f20ec3e347dd8f8220f43ee4eef84ae141e00882b88a03141c2eb85008f0f20b43c34eed8f061ffe41b87fe9dd7085c022867504751ede41b87b69dd3196c01682289dcf1afc05582ba8db717fc2db86168daf1b5c31986da9d4b084c027832d0489295e3c488f390921ea2082c6670d2d040e0818011020923c647985390a6a23c2479ca5711e214ac4794a578a6e14cc52b4ea39d4a3a8a772c8e10e6623fa752cea50dee3a82751cea51d4523ee470893100d6289a478c8fb0a5e23c2771c9b50d2627ba752c7090dfa3a92770c0ab0bdd3b7e05286b505793b7634586af0de51a8630585bd0a9a185a34fc6a10c621a7a617c26704be30ba76dc09f05d6033276cc34d0eb31aec376474b9dae1ba2393c5ad0bde1c9c32787530e951d5e3ac87570c9d12ee0e48020896b12ec2ca84b49daf1ae435b85ee9dab210440c4ed38bee15b40eb8ed190363b3e41c87a09d9b16f430585411d92175c30a4ecb8c1a1214260853b0a3d3b26242860b0a82147a763c7550ed93b1630585470c021852761c3f713253b063aa872b07311bc635d82bc8ddf1bc431d86ee9d7f068c75ec7a910921e5275dc1c3084a101220bc40d01520aea20ac4170bda105275cc37f06f208ec00482b89d6f063c0e381fa9d6b0d4412d4eb38cca1a5a758c1cb03e93abe0c1816903412206440887f0c9d1bfe37f86f91d253ab60c281e48143027405085ee9d57056c1cb4ea9841e089a753c03b019d) (q (ReplayFast.packedGroup 6 0x42664218764a12f17d43998fa71ef642560c089a0a127025c18d829ea1230e7c6ac508f875a352a846cd8b074e3532845c2f903494226153841aa0ef0dec1894f7d855e193a783c4271ef933464988f07144130460e185fd085a076a3f7cc5d1822045c66847a5a0ee12c20bfc7a50fdd05ee0bf800b02f541863bd87bb1d513e9e0c18fa69faf27f44b48fd713fd409e3ba879ca03f16c48004fd7924e080c10589990b66059c2fb81c1030223547eb8ec513de01ac813819d1f2b1d7c7ca4fd791aa06040e085f70dae034c4fb80b30a6e1b1480f90611fae331a843c03d019942161b38122a1071aec1a682b8a1031ad478d507f8bae185283ecfa9033941ee04f82b8a0f301547fa50778072120283ac6e70edd07a622480db03d141ce22381e6a0e300f411f506f8cd641b6357864ea0d71d1c37187f8a0d31d5420c506786a21bb281ac0dd206a1442832c0dd03c51fe67d18f768f7b1fe43de506388be05ac41d50618a6e12fc06e81e30f561ebc401881309b61bdc288505f891a16b27ffc56b1ffe137a82ec45f18fd416e3a78774a0b31cec82bc73302d641562198d36a0a71e74479880f207340e40f14fd39fa61bec26d4eb38cca3acc828c63d0e71130e26185048e471c8c39c504f81360332826c4850a39412e1a78758a093165c2d581bea08f00fc23d5045807e19c423f504389063cd2820c1fb207f03d407b8020901b0164406503d89063ad281dc675090140e62c6850e845f08bc0105037888a07140f250358b9e078a819c4850aa53ba62db8ee8a0631e7c0eb502f8b4e1492816c03f08f940ae0c080dd033a3ea480650298b5607d2813cf8d0add40962de8618a04717d40b487330add40862f485049d6b037475a501f8b6a117c0b390010b9e20ea80ec0872037004c0bb50198eaa3dda80bc0390066140280ac03b0199404e0e581faa023005c0bb500f8c7a1cda402c8050ad540363d688111d69146676b8519098d402e242851ea013130c27f5007807211ea0c8c197032140160c081c103c5400e47981e2a003117c2b684d51fff202c40e4feb8be6117c7f5856c9ffb063c0104ffb88be36b239fc4c10a391cee39f86350e753fde7af838a9f871d1c7bb4fb38b7a18527c8c66708f9143637a850c9f1b3de40ce4f758bfe16dc30a4f4b8d760aea7a3c0450cea08fa79ac4bf0a193c8e30086149e0f060c7db4efd9f523eda77cc66708f13bce00287829dd317fc30c4ed3806a00e42bc41918322008275cc4d50a1a203c4044eb58c0e3fda757c60b1f8530be2fb8f74909318247c848418bee3e3241ec2131de520ee2ac8ed290730df475c48378bfa3eca41ac3191e4520c62d98eae844f1984113482f84363c1a416c21b1e6920ae1088f4a8cb319647a345078436141a414c265185d209e00c8ef88fc308543f0482584263bf2411c20f1dd1079e30481e6901b086475a438b842a0e2a1c4c21507110e3610a838c870f08541c3424584220912123c211048d090e10882428547084c151429f84260a7a152c21305490a8610982a088c31154230446388aa118a232c45508c9089610782248453083c114450f8c0e143a2b7c5590add15ae2ac856a83d718240f541e38c12078a0f4c60903d1144e30385128a1b181c28645118c0e1442111c20f04451e4641787908f4b20bc3d24005906e00123dac83d0f69202e41a880c8f1b20d43c643e390720f8a3f1c8390fc5163e420858e90072104405477590921dd20aac84902a91fa642487e88ff31fe44014781905a1e023b9c83b0ee518be418862e8ba320ac2e84791905217423bac8250ba1163e41385d087c7208c2c741558f220552002c775000907960c2860903c905761de872502ba0f8c1cb45778b72180c2bb4fab8c163eaa78bc02f1e2d3d361098f4c9e83086c7a04f0b84323c2a76fc21b1dbd3bde1e08ef69db31a2c76c4ec78c1e3b1a760c21d1d811bc610d86f0847f085c11f423d842e08f223cc45708f111fe22b847e8e5b158439644178436105a0afc56302bd08e610b82388477085c11d4237842e08da12cc21904b1096e10c825a856b086c15a461b8c16186a30cc60b0c31185e30586168c2b182c30a42578432095a12ac21904a9094e10c82528aff15742bf45798aba15e22bec55d0af9131e22d84c688f7115c23d4ea7813a3a9a23ec45708f9147e306851e8c3b182c30e448d88b2123215ec21b05790ade10d82b68577086c15d42b984360ae2290c60d0a411476306851c8a47183429145258c1a14923b4c60f0ed11db6307876c873308741cc439b843a0e6a1cbc21d072d0e4e10e8392872b08741ca4eab843a3aaa0fcc61103f107d630881f483ef18440fb476f8c1e1dba2a3c5bd0a8d3d5610d8f54906708644194ee784363b9a777c2e91ddd3b162de8ec49d6f184475b41fb8c2207ea7fcc4870b593fde0f185cf0a1d3fd601980849fe718f434c4ff18c1a12142d64fef8fd61eaa0f9c61103e5151e30586010a8e185a7f6c5fd038610b40ec4819903221043cb819a9fd31ccc7f44feb900a126a074c0e301d200827f4c5fd08663dd27f3cf9503353f962608fe38c0214f427e4fe18c1206040f24faf842e3eba7efc2411c15201e29f84fc8ff720e440347a78ff61e9a3efc8370fbd3f763d08fa903353d9e3088f669fb7031c010456d8ab2) (ReplayFast.packedGroup 6 0xb34646511585a64452897ccbf1bee0b2c720512da25a0b3c1708dd4a25b32941648c92a25704ac0a1851ea253001c0098178a24f051c229512584c6099c6ee40a383da028c07e5123835e0212406c66f101a08ea890c037223f19bc11d511d83fe07d288dc34d04a9446629e861491d719cc11c48b5916a02dc05888ea92fb31d41648c72916b22d405a897ca22f37cc65d82d71cb144561728dcea22700f411b511183420fe2887ca25088a267a886c6af0cde203411f510b814240526eccdd91c0e0b1c6f351098686441e35d82b6a20b09a46df4e51851208da6f6ca3114a20e145224dcd9b9a441472882c11bd9441616382cd1bb538ae00b817c9b9b38e471582d91b99440e05090d90199440686a80f10dd943fe3378238901b00340078fb88b9317ec05b81dc83bf1a2c40641d583aa17240ef50fd89620a5c25950fb8eda1dbc3a28fa2a1f300fc87bc09b019d43d604f80cea19b086410b8298a18301042bf5031808201142bc50038c72003432581770e723e722e5c6330dd9135e12d87450d161da20d1c1a3219907a621a81da834706841fb83f307de17fc2db90f50406082c7ba8527126228844bb899f1ef623840e081a31d8a150426b8a2b145a117406e857903c6058481841a391c2267c4988a2711f616d40d190c10f2a2894479880f03d240f45028a3521ee28b226bc1c10a4e3b142a08a2b145a02cc2fd84bf09ae037480188088a1f1ebc40987ad0c12037424183e30b96143a87bc6e71d8d40c63d580b30bf640c287acee903411c962db85ff21d61c9475590eca1e719ac39c40439f2e010c7ce50f1889a1862395c3950e561ca47bb50ef83960832876c7390ce215e2875cf9d1f2e056c021c04302ed43a62ec85db0835439e153830aa1c3155486f8552944710b451150df8b723dba86dc20101d1436601d803f0af103a60c780e8a19f198c14c40e981d212ee0c781f903ee064c25d50a19f721dba075c0e501d60082422c03d2141068642281a1219b0fcc51850bd8136040285dcfa31f7b3ddc7de876ca13f080422950978bd213f284ac1cb03ed42462cc85a9096d03b624580ed0a3d3e9e7d390bd074a0e846a64fa799fa362c1d58d4a9f03109c7c0418f838e063c0fa4845908a06844c74d3b8f7a1182422c1a107ee0fbc69d8845148a29d42fb8fa6908b0fcc1fb8845129234ec39d90910e6611346845091929234ec86c50558a2e154a668c033019d068642283f707e60fbc0d08451089a3342800c16b1a6d3ff60b490ba9f2b0a9c20a4ef98bd21db2693c1cd072d334610582031df224c4517897719a2267c4708f7b0bee059c3ca8797038223cc3cf81e303ae037408780b3021a28b4515853d1a4d3be610582031df13dee0c190949df334ec39d8ef91ef641544a44f7ba13e428c84b89ad11fe17f421981c11a4a3f9c08b90e09df334ec4c69097120d34ee69d898d1a7b05a44834d3b82ca05ac4a448318e560e5a248c1931ff906861f783f307ee211486d8ef9131a25dc4bd8733131a25dc0b485b3034222ec86390cb130e26142f99091102e207c407877f1062124469d85270a8a3fac28689889a7734f439d8d3a8923432c4c28483092243344c441a1830626344bb81690b663dec4c2806b03421e543cb880f1daa15bc84885f10b8a261c30d85270a7a2624241850f01ba3e527bdc98d12ee05a47bd4f959322434c4aa4ef987e60fdc42290db1f2a3be40b390ce9a77117c24c8d3a8a1b14d425f850d20013be67ca83f307ee211477c90daa19b151469e4ef99df228ba7cac3f307ee211486d90df145e05947ca8547218e297447f806b219a305438b829319f53e561f783f307ee211486d90df1486060c517816514ce17ec7ca88ff01663194069837b19f643844d690d314ed439621d8452a1c307040eb879d0f4223cc7d481e30222066a7cac5fb21c205942a68a5d0b6a29dc8698f951359438e07781f6a1c3059430d861d0bb616642d78f9503ea26b286fc3f307ee211486d85f70b66059c3998f95133e434c51a50c78c02431a7cac1c11f2a067a86ec0b318c9023e0b385b30382023a86dc94912621ccc4838931129205ac86750d98e7641563999054a1af151430d4d3d8e7634f27bdd0250be23dea86ac0ef03f1434e81486191f4b165c2cc8fa4a1a306040e08ecea053176c2ec90291eed3be60b290ce9a7734ec77c8d3ea19f1cec6844fbb8c0e3eea866cd05052e3052865c5bd0a9a1872864c5971eed431e2a5861aa18b03ec0fb50c3870a11142138e72a183267c49890a311f63afc81b50bf8e6634e27ffc5f308be3ffa85eccff073e33d2422c3f707e605ea3c8c791108942ee2fa8f7a811f061404781e4a057120c81550b9820e151407e50b78f6e1e0a85ac6c5147942ce2cc861899bf0c94193831f19bd42b685690b5216638b41708c9ea16b0b0416b82d5194142ce16482cb195542b68568ddd19160b3c6e550ada15a322416d8dcea1630b0416c82d51c8142be16482cd1cb942b616282c3191942ae02090a98ce608fa853c181011e3f82852c5f3097e3fac3849000a05701ac81550a3830a060c48950918be615ba250c4a9094216b2340c6830d0216b2847c2130582089a846d091211a0e8c84750a18cde0c1411f50919b3a42446c8509f926a425c521509d88be15b284dc0090571))) (q (q (ReplayFast.packedGroup 6 0xfd41f5843f020e1ab412e85e10b4a2cf45b189c1842e08c41dc83c900aa057c12c8acb055209422e9c9dd017e0fac08386ad04ba174c58589c106a60d5c02a8afb8d1609624e0c2f105f22d543b18b4c8ba71ab405f89dd1572099c0838afb0ba627041a6870116a121760138f308ba7041c154821b017e17842d285d30b2608c41dc83c905e63e740af8b7310ba45a257dc3f507d610fc08386ad04ba0e742f085a50612085c11883b90792057c5658aef156220d45ac4acb80aa0964042868b04a203941ab4ab9887e0e745a48bc717ae0f245fa8b0105e60c1455c49dd817e10fc356826d13ba1ab421f83eb043e09b4565825f017e0974561875f16f52b2e12e8bfb15862f1a05fc3eb087e1ab412e83cb017e2e7c5fd8b3d15862b2a05fc3cb07ea0fac21f81070d5a02fc57d825d0c1618441068139028e04bc1848313160a27041a6871b0e0a2fc2582cac322dd2bee12e8b0f04be09b45888ac3164d02fe1e685a50bc20ef40af83cb07ea0fac2ef843f020e4224356839d17362bcc5d0825d07fa02fc5618b5b07b628da05fcb37005a097415f89c11746086432a80bf04522ad43dc81d3157b1fd421b4ab9972220d455c4abb85e645941aa485f895a022242ecb050ba6177422b850510be300c55e8bef09a6074c42e485f88ae1d8c55d8be903a615a442f4ae3a16e08a2128c63f04a2008256dcb37152609bc5d140bf806601540428259017e3f42569cb3d0ebe2d52566c68504b12b2e1368bc6958f3d141144ac38d0a2a3602a825895131a9c1514107887e041a53fc71f02a63fdc1144a0984e22a224cec02904511bce3458254864f1e1c3fb41078d5a09743798a09020e0c9c53f8acb0b2626545b7869f0cca0f347ae863b0c7a1b447b78736864f1ab43798a0914fe183430786ef0bc2177c1f58a8d064e2b1c66f825f133a2b0c1dc8418951b183430786ef16ce2b345ef43278d5a1bcc5048a7f0c1a183c37783270d5a1bcc5048a7f07d617842ef899d151a106a083ca09173e1bcc56983eb020d2b5e02c8252820f1ab42f085df17822b5c4ce841908360ab41dc9159020e283256bc31f06322d8c8ac8b84864f0c7c1938b76959b0c8c8bd4acb93820f2c4ca4a7f84ba29fc5658acc94ff097456b8a7f15b61a1456fc3eb04a929fe12e827114fe0fac8ba4ad784ba2b2e02c83eb04a52a36052810722c2283250cca0d16b62a4c1308b36941b283412f826515112836546826b165d2826379860d0c1e1844377917b06fa040c5698ae30ec22b7c1768acb06662b5a379c6f3141228345e086f30c1a183c57d8b89066a0cb45ef8b671dba286257dcbc105da28663b08bda941b1bcc306860f141a0cec19886ef179e2e5c176876117fd28363798a0986fa2862379c5e10bbe2ea420d917d0de628245d046f3975245f42f085df08361bcc504c3eb133b183c308899d141a2822379c6ad17821bcc5b3825f16820f2c5d846f397522e245e086ad057e1bcc5ef8f4d0f961f7c57d8bb18ebe2f8a57dc25d073a0f2c5a083cd077a09b41358afb176245dc0a9840107b20e1a379cbc10d5a183430786f31dba2f6c3b183cb17c545f68be832506362e228becba106622dfa5d4c0d90d5a45843798ba922f7183c3058a1e97f72cf45cf825f16c52dce5b9876316f52fd65fa876317f545e602a8256a2ef0954129868500aa2a8a8bac05504a545c6200883ca2c30bcc8b04bd38d0a095a5d5cbab17a61d745e55161a2c22f2c3ae83cb17a545861e58bab8ec21d7c6014b6f8ec22e9a4cac995173d27765e3875f17f51bce4ee830b22c21bcc4e049dd8c1a183c8b28edd138327044ee8b2f04da2dba4eec26704be2d224e0cb371746098c5ad49958ebe2eaa356c3f30d5901c6085804b00e11e464ca844913811ab6307860b13b91aae35586ad0f221d9206bc0d71e3d45be8b2835897532ea48b7832722e145be8b78ba097532b8c5ef8325175142de85b80b8a2e700543275159869645628b1c04d22c545c618a833b06722b348ac8b5aa2df0c54194832315ae45645b3516d8d16095a585c60d0c22026c58541078c1a18440288106a2d71aa41514b0b824e2c2a8b4c055004128362228a0ca2cf0fb412d51658cfe183430786af0dd1458e33e824494331834307861111bf267450c80dd11bd1b36366864e8de7183430786bb0d161bca8b0c60d0c1e1aec33f86f2a2bf02943784b0b80a203fa582cb0b0ec62c128aec68b1e15456e0148222a2b3183430880a500b2041a85fc16b217d455e052834b057145561609153804a3aa28a8c05f00b2147a8a7c6b505da3d02833c6af0d16145c833514d80523aa28a5c34f0571452604a83170545451e2df82071f55438e10090e2a1ef00cc09390f6a28b1abc368514388e213f28a0c4a70cce00e423f4fff8b623ffa89fc05909ad44f60ca820103f144ee6558ddd05ca397289cc2b7057a027c1894db78d6a19bc17986d49b0f36ec6c3870d1b6d44161a182b8986b0e6c1eb4c29986a09b41338271185130d6882826f04c630d2882d105185544de6f382e1196944d600580ce9c6738cc71f8df50582396a719ce3305860b546e94e339bc60b2471951338d7641ea898d1311bea32f416b8e5aa26344c465882d5192144c617082db1bc5358e6118d6304c23552897c51f0dd9445689791151942) (ReplayFast.packedGroup 6 0xfb412b4f95887a3e5285bd0d9019d011e2378ed321b240c402350438a52410a49dc4711595229e39d85e90bb21c8c238866b09f909363a3824c914b2294299853912752296452852f114d42ce0c08b589ea315e47a88f9ca15f102c6c6505381ba12fc82981da9ff30a9c87447498e923fe223cc66d08f142ae3bb8782a13b1b24641508b8b7a3fda743ce8709a632ea842c59d0ed1416e31886ec9e9316dc7a444858b7a12142a084b2a0a308cc185503b81fe0d4a244c45909112e6e3c481228f4b150424285bd0f4a2e6a819c66d0cc612c2811ca5702413ff62c787aa9fef150430a4feb8cc61a5a7f1c7450ed13f8640084629e6b0a6c184458b897e203c3ba858b1e693f6631c864b0e713f4631890509f2318dc32487389eff3db412c4dc58c6237127b7c6390c821a627afc09b12393d3617686d6923b014407e48a9923a01b44544f45808a40ea798c3c91e57010411e4f0d895a1a7a770c04117d13b762c98f969d73056c1cc4e7d84a6095402e8f6c88fb1294769847c9cf31ad415d44df842e086c18444d989b2171426f4e5197821862722c4a31f21093612683e89c73056c1dd83969c4f056c20c4e1181b60d9c0904e018cde08f26ecc6b50da1371e33186971b8b18ec3684d258c66190c39c4cfd97e243ca66fc0510109315e31986430e6d30f6786843698730dac734492d83024192455c8ab06ce24b2614c7470edd300e17f86d697ff164c2f74bfd8c1e3b9c04f85ef0ea60aea5fac66b0cda15fa5f8c6350c861b425b7c60916dd2fbe35a82b697d319bc11f4be3855a106a5efc6730479122e24585248a331834242851897b702941ac4bd7888e16925e3c4b7206612d25e0c59720312ec624280e6975701540444ba98ce61ce25d3c41507c20d525d2c5210a4a12142ab4ba38c1e1d54770841a97430a742034b9b8b7a15047bf4b979bca2d0471a4b91974a2fcc3808bfc97132e247228e7d08023a0a5c4cb891c820ff471c4b8988060ffc73c42519eba198c1284b859bb22e1416c82c11c992e1673882cd1c6d2dfe65a856918d52dee0c3815e96ef395c73085691a492dce2ca8c3c900b014401980888937201424d4b6f838a416a03cc18b00f206fa5b3c1f703f2176c8594b638e8e1d0c1cb4b5f832a07e25adc5f321392d663998ffc96ab17ec7ec4839843620e25a8c2c522912d3601a9122969309ac8aa4b41858242ba2adc43b211105562ad8154950b09f45424b3d8cfe3d7259bc68b22352cce3009118965f062488e4b298d764412593c0371ca1196610090d4844f16cc811420f841e089a015c02b0cb1141e1a68506960306245804aad8b6e2ab2588c20321a52c2e1ea90aa960b08247744b0183fe3ac228cc55d1e55029e2f780a70a312bce25f8eb895df01ac8424adb8c7e18dc34c486f8d8a1b1c4374ad388ae116c7f14acb8b6e17fc7cb4ab988b6191422c863f0a8a2b2c28f408388ae116431f86370b7a153425884b301061a62491cab9124609a41378dc682e7115c32486370b7615e47cb81730e712b2e07986eb0a390a26144823a9573315c71382611c0120a66148ab9105237141358c389587087c88a82e3225906363a3818c957702042e084b2957330a46228de304c238420c6c18d0b592ad660a826119e92ac667e83a719e920b644e864e898b027c41640e781ce131428f450d890617ec2da845f02ce15b47f58817101e1432556c5ff0af12a9e21e82a704660c22551c00702ed21062d98840953719fc35b864e952f029435d914a941b2a5c5068b8505aa2cca506c2c314192a5e5cf8b3705922dfa477cf5506ad239e477844511cd2a4e04f908a8d831b043274a919ebe0e32542c13b20f129ee02a808493bb277456d4a0d85822cf24f6c03d223d2706334899d807a08ea4cacb0f16520b6458b472d9e8a456a38ec68504a91ab638f838c8ba709b416b89b48b4b07147f045a38cd20a4417cc03704750a161428ac284a318ec36a410789a627b2072c65f133902fe08383730d5a097405f80e50796094450689dd0d0a3d5a128c0e5079a16942f083bd02be0f2c05f83eb087e041c356825d073a2a4c59b8adb17362bcc130866516b61a1412c8059000e08640a98b37173e0afc5d083fd04a22a0c38e838d0f361ecc3f88823086e2e9c0e982f884a30c2c8b2835681cb10fc4ca80bf087e1ab412e8aa301ca2a1418940e5954602fc1f5843f020e1ab412e85e10bbe168c2d28217046208cc1dc83c90e5a057c0728a9b04ca09c45b18bc715061a14548830e81cb1784551843f079216941dc815f0b46177c39682330462085c10f80bf07ea0fac08383150d5a09741ce860b0c2229ec541830f15221a144e0825101ca2ae410685d29523097412c801500b2193c357835695070aac1548251155929ee53d82f3154e09945b94a7b9562099453d8a91152e45c45414ab196b22ac45af917115dd2a8e551843f17552ab68b98258954f2ab43b18aa6954702fc356825d060a2a1650689dd14131a147ae49dd93ba2a8c1358b4893bb09b450445d384e22a1217cc2f9156902fe05f85d3087e26522e9c0bf07d610fc08386ad04ba27742e98ac317562aec56949c18432041c2f085dd0b4a08c41dc830502be02b412845d393ba02fc1fa83eb020e1ab412e85e10b4a2ae41338acb0ba62d044e08b669597)) (q (ReplayFast.packedGroup 6 0x1e7c6d5504d8b7a150483f904c8f7b1ef410750c1a4022d6a022c045218148167c485ed1ecd2d7e0778b5e8a27120c2988512a4071bec3868bf68adb059c2b65201902e203c82151ff84163ba2769c0ef01d24364769814aa32717dc8c94fdd82ca3f740ea502f8dce3be677c902e9fef17fc2db8ff6a3fb004406741d78bee059c0eb51df8396477a8fdc20723b5414e0e080b30a5a414a8fcc6e70ed907a605881e89fdf03bc84a45a583021692215cfef08553bf677e87a0a1f313b487c51f78a2e1bba795c6731e5547d60e58755083547ce07d87690bd217b429285a903f547c602c834b04a502a677386b501520aea8f7c5530aee15528f6c1611e91285e50b8a24a3d728b436f8a04a3d31ccc53351e7933e479639989aca2cb31dc0858c1c831b183c0c6470b8e163522571c2e50cb62b8a75fc2d31b95315e31891648e17359c1658c768a2b315c7ac44c79dae145426346ff8e161bfc74586f51d191c2e7478e950e163a625a0cebf21622d047164ebf9bba37dc1638dce8b4b01a42d98ebf0b492f8e0108f2517c5478e30787470b5a17947bb47e78bee1f9a8f0c533206906ee1418acc835706ec0d585ac852706cc01a82930262337a8efc20303ed477601a817c9e6b070c2168c11080e02bc79a4fe38de63f8c12a4ea5888e2f5c7f78ba1838610a45d0442b8e9e10ac5d044058e9e10b40e184049523017c12b40c38186032c010482b9d4a20aa49ec61f0c522a4411448f597ea15fc7ce84f90b7240b2466c34b0d0a3c2a360c55f0ac2178c2f286c0915322a4466806f00d223d2454c8a9127911fe333847ea3b716fc30e4d2f8cb600b46978d12a233198c7ad4fe18c861b4a250c4a10d3d39ee1d283a91ab137be6dd8d9307fa100c6b54de98f961edc3ef91189b770ff42008d6c9b673ca412c805d0b5934be3dd85691fc1344e1d888229a2307041ef48d9822a142c46c43af875e1c0c3878dba875f36cc37b8db0875b00440048088874735ec12f8d5c873f0e8c73d8d2f075a0e7c69943a387460ebc6fd83a91bd10ebe1d083af1bdd0e8e6888d1307463462697ce7b1a5e0e9c69b4e7b87620eac1d28e7aa25b00440048084a22b44b488a513f936a44fc561912da25a0b9c1688c88a3b312a434f51d78e3e0e2a8eac0110012095c154823aa3a717b40fd4fb38a9a3eca8e8c0512179439e1048fbe903305a440c8226a013203c47981c121cd3fc604085c10c06119c86f85491fe212cc0b78489018240228e7c487096d473600d800f01a1472e3328738a393004c00b8100a33b00248ce4079800e004c0be8078a38f05640e850018e6640028cec0a5233929065208a4d1f0228b24eece7d04aa1a144ee51c59b8a3d7425b51c3814a0af28e0c3651c1946fe01b823d8cd208f215ac0a5056946f62b1855d02f946ee0c481ff03f144fe88a831113693cae1ea8f2aa27706dc0424c8da27632325edc2b717b60aea26bc4d7227e064c0fd40478b72011a35ec6bd057546e62dd90ed8c0643b42bd51b7804e074c05c51b587962f7a8a6c26d2299013e0278321048946ce02a8277011544ee8d9913b05aa0b5c65f513ba36632cc170913aa3670b8c17282d9195532368d98c8d19160b9c89d4c8d85ba32328d9cde519260b6c6fb4d519ab233d42b48d50a3631af415b51af82ca212281cc80f11e640e28d6c15902ed3f4e2ae85610e792bbe29c8aee900712fc29680dd0bf602cc0e081e30a221eac3d788030f1a3f4a8d5c097053d46a61798be8a34f0e4c1ca80130c7a096a35fc6bf057146960b390a6a347034c7d651a182ce2122881c74720e940d640788f32069163606e88f3101e1dbc36e858c96b716c45ad4805824e201203cc5c100f12a0e10c8a828d571a9c35551018aba440a801c01d2005429610091008a5f14bc852450f8a62143a767c1831d9d40f6298903ca0c716c483147f98e8e1fe2757c20b1d5d1436295850ca2e745cc27f502fa05e1dba8cfc0691385285e3998a4e8f63037406d8a168a2303743d88510a33b0c3c7008308991b0b7c64648cd919a01ac4e3511da152447411f519b919e01ac4e445218dce1482245c4c109152ec600a801b08b203f428f46d58cde08ac36a45438a862ec28ccc5050a0213042aa452181e614fc26085209f9718347e5447388e615e28cbc08d0d3e20a228ec4f309d2147281ac0dd0b1b40d42c68512a32b036c5775073838a41ca29dc4c10a764132873c4bf2073037481c507381b641ca1bac37521cd464e0b3856ea323003400e81768fa33e742bf85b91de10cf63e8833c890319b4240518f859a35aa8c6c04102f9462e1728d84a303010411b4ff18b8205c4023415b8e8e158c0ac815b1fe246028c4c21d04320fa28c3c3ed03bd46161329162849b065c1265183843a086c20a51818e8e1dc41f48ed9083d45fe02c8258a2fb19b43358f9687bf06142248ead04820f7a8bdc03b02f11ec640a87b103c545de7f68f93033d45ce33686d2a2e31b1c6cd516fa1be0f342bb51658c761b4a8b0c6b5082d455632386d29b7301440104dab8b8a076a640c69f1b72366468281d30ad232046d5914b89da411a8a4c03502f11b6e2a586daa24717ec05b81daa047295c09141e7a046079a7fcc43d1ff1447e39a911d88e215fa88dc655045144661c686210451441605881daa1a7) (ReplayFast.packedGroup 6 0xc743e482a0812f0c6c04b8a889f2300a4268810f0175361e16c82df18e511be515853711c111ae237846b0c0911ce30184729aeb0b5c2844d6585b214226adc6110bde167c0fa4d039a1e319c68b82df0a11317632d91528deb361c37a86fb0e0236d237acd850dea360a44fcd850e12360a44ac34f22bd224e4498d65063a356a449c323062e35d2446c6351fe5216e37391f290771b9c07d8ef88b8f10941c28445038a06148d790a70b8e4862409c37908a5200e298902a824302c409047af965e176c87343d59f2e0f542bc46db87763f1a2a3c457001e007c0bb8f910af9143610590ca840f1b1c6c2418d8bb2176c2ad4173831a081c4368201031a05cc863889c840f218c286820710b606040b9818d08ae003c22d801f038222742a58fab0c021b6c2a385af09fe22540bc888f015e059c41d81d71a061e8424a907c8a1b06341058ffc840f06340b99147113905ce7fe850d031a081c041888f1122115c322863702e61b443628ffb11291436449818d1ffa218c42d88910106223c28691ff1129063644e80150036063407f8b11113d0636449818d111a214444e8fbf18ba216c43191df10da06040e081e30f5e204c401889f11223b14763888f0dba144a7dfc0d901ba477c4364c5d913a224c86b886d002a006c07f82091f7e218c428800f0036317444850d7831a2c044464ffd8c8a1924326863f0c6e20b262ec0cf18b9063643185fd03861d3c44986070c8a19242af864d08b218fc31b882d113e2c4443690d7112a156488a885b21ce16fc300818d1122222425f8ffd206d44562ac85fd03861d3c30381671fda1e744798775215212fc4288891220b082c86350d788ae3ba40b98aad0416216c0b088511fda1e7447990a89c6338f471882d51ba1108e2848423168143560fe818921a943065568b0b15953d9e7b3819523a536ee1a881009b1b364c6dd8d8ca15307144964b5f84022d7a561c5091586445262ec0dd18b92dbe77e8fec8ad714a42fc855908be16c45b78809102e13543ae856a9f7f18047df50a38b7615e2829caad079a2b2a0b9c5ff02e50a4614891bea047463c9084c2f8b621ccc61745df8bca177c2d64cf38dee1bf467944298852441280ec43f0a11402621d86d69fdf05040694fb38cd6193a7d8c6b31f310f3e02083cf046d3d2e3298497005d36ce14691b48d4f1a9c5a844db8c0e12fc3ba84da980f04346034c25984a1d746134a0382ce05945014659985a09946e14359840218440778fef21c619641bc83590bce07242cc85ab1b6618ec34582bb06ad0d6610080ef1fde438c1bc835306b207247a544db9012136a7d0c03b1f4205e27d6c181100531162da8fb093fb17e425f852d201202cc8298809188907ae0c080db13fa07aa7c9c5970ed13e3630090e698bb02cc62e4f878a8a47ea7c2d03121513b8e2fb8fce893716c422f85290906126a757c1092345079e0e080db03cd31163b084da91d7070442042b586820ad21eec18507b90f461e888ea833b3e4c0ce4b9b806a40724feca5715dd079e1b380b303cd27ee22389e293df382c671832d1c5927a60e085b32349279e0c18f8487bb0e140e2842707b9278e2fe8433235d235612a86f30d1a1dba284c50913fd1a760fc81f70b5617b47bb458983823fa22c2c6650e6e18f434e45098a1216144da89e30c023b1486390e70d3e3b8c46a808d0b12308a4f1c9690a1216144fb86d70d8a278c86580d31f5a23524f1c69f1dc636d2284c509124e08244ff4509940227fc2c2850903323f5c4da8b110416279c85188d512d2266403481c106de23547ba8527188a27ec06e902320c927860348fe69033082c86b45098b0a26d41f583f113fe14244f0892713c628043a38b111f8630a483a89990bb21b744fd881911aa01a41b780dd0a6616345cd481984163ecc77490c713de27f486089f68a130fc449389ff07e20fac2c289b50a1227a44f188d513f601a41b18c45103227f2622cee91fee1144046869f1dc631124f4c9ff07d6082c4f48ee913c627f44cc87331e1225a2284c9ff07d616144da850904163ba486589e913c627f44f7899902d2089c2d9806f03023e324f4c20b227a48747c384411d5d14264ff850911aa037c4f48f69140148761018f8293d30fac4f189e9084e280418a8b11020626642238cd5089a339a90dc2011f1116161f78584a34317dc8d0458587ee161275ac5fb20a51f961c287e48b0b06844b48a010bfa27fc7ba85271dd2279c493818303460fcc588844d041610cc392899911aa46bc86181c1089227a441b8ecf13c23b1c3ce85850dce23cc4078eb513f5429e0e090a6a433161c1ee50c182d2430290bc4ed1c89139e01f84e6a2db0d1c8b652158426025c02587729e6716ec7cb402f805e3cca909c041079208da022c6030089014e02981ad0109021e043920d802203327dac27f1f691ab60a986ac98eb483463d8c7505a2320a908cd471aae0b446a6518fa4220b8c8c752119ae60b246cd4289806e0a22907d20f1a8e0b846b5520f859e0b2c6a6520ba41602c405a8986a41b48346b982cf1b35483617382d31ad5482e47e80b7117548269048c75058231ca904c2d7058a351a903c3d10e71480615f80d2a0ff0f448545039a0720b7c1698d66a07335cc1628d849b5731dc64182c718e91e2e3c4878b2072)))) (q (q (ReplayFast.packedGroup 6 0x960129193057e157414b9141171600c4330814501362bc403a8179173215a447f83b104521eec400877d1e2e00bc264848f011a0eb40cc816d016633445594179878e3e2a04dc025006a05e203ac145004a0a5c03a8b8d095a46740464075828a01d4012855d22822e2c8c9821f0ac2026c5be8309035e2b2408a88ff0ad247ca0d7c0250066051414b919d19bd026e2939193057e00942ae9141171600c43308b83075608a43dd88010f0e05142f185d5035e026c55984ff03a6133c45b853908c1026e2f185d500660bfc04d84fd019d06be2938b8b057e178c2cd85d51592147c1498ab305fe2e4c27e84cd08c2123c0d74293821e024c8db4145804a0a4c2ae914117162c4c10f9193004a0c945788ab3021200c415f8147028a04bc5c6830d06122b242678fc101262e6405d8eed1e2d0c962ae856303664522149d15f004901d6012866300ea457c0129193043e0c340a28b1280eb19945cc8663172600942ae914117161984018829723260afc03a84ad011a0eb40d98af11a2615a43dd88010056119455984c919a101d63328b990cc62e4c31c80250aba45045c5829723260afc10f8075159236e4186829316262bc40db8d2f091e023203ac0250aba45045c586630cca2e4c5c6807517320a5c8c982bf021e2acc58981b722ba0234578848f1a5d01d65cc8b93004a157447f856915e246943b18b82804b00948d18b7c804b01d45c680250e0e2e52012c075171a009438c8b8e804b2a3c03a8b8d023a009413591b30f761e042ae867f064a452c10c800d16ae0134039848f092a11fc5c5432580ea2e343898b9280eb2a3c012826b23661ed43ea835d2326087c34d8695171e36ec33f8075159204442318b5704320c948a5830c88c7464c15f832106e101d634d8dbb091e01d428b84630aa936ee547835d0d361a545c7848f004a09ac8d987b30f7e46145ca469b951e009413591b30f761e041ae9193043e463c564869b15660c3408b8073009a2d5c8338fee8d372a3c135802523661eec3c0918f159201d4096869b20aa3fba34dd193057e482234ad193043e12648de830c80eb2a3c8da8075171e153638b8b7c88c704d4589407596fa46fc8c9821f0baa16448e58075172a118c2a6869521e20c2234ac02504d646cc3d987bf00ea2e541918b5705061a143dd8781231e2b2402c8219237e157c2b1809b004200ec6dd8af088c72df4012826b23661ecc3df832316ae1a1414187bb0f02463c56488012326087c34d830b061a118c589407584d600948d987bb0f02463c56491bf1002464c15f867f0a2e47745ab804d00e601d4084811703322acc8ae8af11b761a540d79209899213b469d8b8a8d2b15842ae869509462e2c01791f38e6e2e626ddc02504d646cc3dd88011b76128c5c5802f1eae2e626ddc26b004a46cc3dd8781231e36ea8eec2831511472e24791ca9b772b246dd84f30aa2145c7f751cb96fa15748e58b950cfe47740d0869aa3bb2df46ddc71117250c968c982bf1b762b245c3832506e1472e012826b23661ecc3df918586462d5c14186850d361bec5c9469b8cc61a6a191c323230946fe2ea85910c2946f62ae848f092e2e2c2758478a36b17542c884510c3146ce8c982bf1d52088c32f8655073a2e647c58b8ea35f19fc8a544b38cce12ca24cc55d093127ce2b484d313e546962ae8563078a47728c9d193234711445894fc1878e3f027c5c5610aba3e2a8cec1b71625464e5be9193089a2c4a8c9cb8305aa14228a5c5610abe198c8364fef8e0a2e52360c3090a11196e35786ec8933123c24b84991716452c5c644638abe158c10c80590136008401d8af10d0a3fbc5c9865b21f236ec5c586c108c619942b48b98a31f012c08880729fdf0c1c2798feea2db0c342845161807646f28afc139162505e60bc8b129b7300cc2af8563013636e20d7c55111e22e320bcc55d0ac606bc0bc515d8aba158c8bd4bff8b222ffa8abc2c3197d324e6499157193e0b44655515785ce0b4c7164c93996638d41678e5c9913322416b82df058a3752644cc8919260b046524c89858e0b646444fd385ae0b7c5a54f2b9de23cac7cb4fc18cd63f4a7d5c6310c661baa7a7c5b11f81079e29b81e69deb1ccc4c6446f92ee11bc5158a0511c2079c4cf4e6f8026005c07e4d818dd63dac7a742a38d520cbc8b18ef5054535fe13e8faa995b36046bf8d831a9231dc26784931a752dfe5bf8cac8e1748243854e6ba2ae39ac3848e6ea2af1bdc37e8e68a0d3072c834412186da04826ddc09b025a145c02c8dba95c700a457148d9865223628a9c09b233914be241852e9a7700c469d4071804601c224dc5f30935200e2da88028adb16cc2b6514d85ae453283ec66120f9025e1638096a1030bcc84046ad87521ab289ec6af1f3143e609690f89ebf049c7af465d8b66464a017c65d005d447601b91b2a22b1c848e54bb188b62ec255ccab902e536ce01b8db293db0bdc8b046bf860a27b2055c0ab0d7d2b4e5698172a1af0d2c785863b22ad056e0ab815a8b17181c2c5452f8b6214ba835d06b1851429e301911c9747073c5d1501f8be6407a5d8cbb102e541f60188464885707148398447085507a60e081e8a05732347f94ffb9a3a0b2c6354ff3862614227dfc2f501a534ee3308d3b041d3eae02a916c95130d448ae47c98d52) (q (ReplayFast.packedGroup 6 0x19fc334864e817b2bfc3868b0281732efc57c885d15a9025e58184d315f901c616b82db167500a688d82290cbe2fe2002c029004e2baa001c003076e0012017c6550ca62d4a002c003058a02bc284829b06ba0ee4184400380060e7457a8005005e2eb441a8bae805f009c1628095012e1eec3c3802f1e5a02f405c8acf0992042408d8117176a2a5428b8551095a1c5c5db402f858a009c04a80970f761e1c2ae859b0b2200bc0388bb5023602ec26484d11772120423c800d007246bc25c4071805e0b141e180af00e20394336914481cb0a6c1ae916c80e30b1414d835d015e13ac8b6402f858a0f0c59c8027073a2ecc33082290f661eec4008781005e0f1c5de402f88aa2c64013855d0ad23c5c05984cf11fe2ed40a38135152a2b3c135921502c601c2002c0e5078603940028003058a02540bc8bbb15ea2eb45ae802f004e074c3e587cf0eee1e1c19191b71e5a2a5458c8109159e01440d74179877203960028003058a0a6c1ae80af073a03941db86c081cb0b1404a8bbb16ba2ce4017825f0e590016072800500060b1404a839d004e05e41dc83bd076e2f3459d8bd1005e197c563421387820efc5e84179858a02545dd8bad005e1f2c3db8097873a0f0c1e38b39012e2ef2072c003058a02541ce8af5160e00bc1dc83bd0f962bac58487b701c9025e32f8228800b000c0bc8685000a2c1c3808afe800b0e7441a809707f6001204bc1d3004e1084162809505360e742f385e5086e025c41e87f30fe21fdc20e838f062a0c7418d87b70f8e1e1c57082a5236e2b5c30f811704522aa413b8b4e82f3179c210800305360e742f2817904260fec20e838f107a0c5418e831b04b601645704213873a20d4002c005175d05e621081790536179c2f2841a82f3000c57a80058ac2158c1f0839a8007001420085e7015e10842f2829b0706107404b82c506ba15842af855d00062bb410c8ae702f21a2c1fa8fd7061208cc836830e82f3001420085e70842179414d8383083a025c06bc705160d02b61a8822e812f1084162809505360d74057839d03a6258c184822b12b220f41b191b700930c9c21b4003800a10041ce8317107a0e7416280050802025418b829f0f961f7c3bb800307b62be2001c3870712000c3138246800b00142018af9015a00a4162809504260e740a98097005e1f2c3e787b70fbe088c114825d04da097c31086230cbe0e2c3bd83d9009205e41e380d682f32d845668bc481af2fe40dd8b78812f02b4002840306322f74201809701ae00a41628095073a456c3d987c702a6084c5b286a716a218ac3b9804d15aa2c8c5ec8a9d036e1c5c5ea8297235e00340b640d784be2d9204bc029058a0e7406b825d04da097c5b68b6102f22de432f82290f661f1c04b8b3d16e1035e18d82c5073a035c8ad431982a602b4014800508060b141ce821917ba2efc1e38be10cbe08a43d987c70f36475c1ec8319012e2f648d7871717a90e862b0855f20dd0e3613b917886332b540ef8bdc8523179484240ad800a100c0568b3e828b099c5a340ad800a100c05640eb84661422002c2c5012a0014075814507860f2c57b8b6117a20c5c3568f13053d05165968b3b15d60c5c1e3829f16a61f2c3ef86ac81d70b1404a839d043e00a40a2815301d5001600282c5012a0e74075802702a605141488b3b0f960f1c3ef86ad16a50a4614f9093062a2b04117802f169d08be34591871e15051649e8de9054903ae1628095073a2bdc57583c700522c2432f82290f661f1c0a2802f160d001600283c315ed00161628095000a1de43e6829f063202b61e18bbe800b054c0138383058a025414d8213015e0e741c687e10c5a18a415287cb000a01240568275015e0a6c1ec8049045e086416285e70bca157c2b1859d159a094c3b4841f052203ac81f83a1075a0c0a1d0c1170742232a1d6c3f519bd0e8608b82711186239c5ea430387862a62148c23113d502b610c85e70bc6157c2b180ad004208c4284422f8432179c2f1855f0ac61a2c0ef8259015a08ba0a2c7c70f360a9414f90930c520c5c1c4838d07b2054c55f81df15d9041e05785d508ba178c282855d154a27cc540402f863a45aa012c02516620514083802f07860a420d7c037051a44ea083c14523462df40128b31020e0094598814507862a3c8d18b7d0bc615742ea866902f20a3c0d78b9906023ebc7818f31000e2acc1818b8b0a0a2bc45c984d30ad22734514826507522d5c5c083e10375041e5c7810706060e82083cb8f075a0094598814507862a3c2cd85911e8e2e2c25b8497020e3f047708b9908c62bc2083cb8b1566468c5be85e30baa2e4c28282df020d118e5478025166205141e18f471716125c8d18b7d04e215742b481a1138d0eb68d18b7d004a2cc40a283c3108a0e863868b92864b10d42844293987a1f820a2c1451706009459883cb0ebe2e6211ec55d034105b60978cde828b17942f3841b170615842b1839917022e1c1fe823d028a2a3c0128b31007a468c5be855d035e2e3c0b68271093206844e1423d8ac60094598855d231a2acc5c185610ac60e645c08b8707fa2bc40e983a112e506be147823c82db15742cd8591096e12e42768f44828b0094598884517262e0c0128b311b661d8c5cc409b8aba158c8c640758cf6013a012c025005f2e3c58984510a99) (ReplayFast.packedGroup 6 0x13c4668685005e3f4c05e826b01ca0a148a083d901d6208c37d87bb15c22fac3c38093021a134c05d40eb873a2f9c1db83c70cc22ee453f8c0081cb2a941e3875d155502f6342802f00e32d3c37d8b4a805f086c2b0855f005d013e0258039009e09b42268b24809f11345864039809601240148003004a0e74038804f0c621a1407581d3017a009c2f2859d01ca1da401c8b4f0e022d1a01cc25d23e245d42b0856304da2b64796896b0f062a0c3db8039045219845f240eb967609b45e240e587b203ac1f08b3901ca2cfa075c3d904da0f845db8bd501cb0ff414940bd817a09b41358aa0817b2a1c1388b46809f097456f804b00e202bc024825d0052000c012835d0bca16743b483eb04b20154027896b03a602f459d404f8ac2158c153804f186902f61358a98809f086c2b0855f05563ecc189404b809209740018025043602bc2f1855d0baa013c05680bd00960e3407282a923aa3bac339850507862f245e88bc305be27ca025c0bd0006009402780ad04ba0f2c0258a99154a2aac17782df1dd6041c54f404b817a0f2c0018025009e02b4024825d04e20f0c01380af17922f445e283b9119a02e45d68ad1178608540a98093009611542b487730ffa00aa05ec003004a013c024825d017a0f2c16d80ad043603ac8ea80e5154a1d8c55540e58abe158c01b9168817b02b412e82710796074c16d8027015e1d7c5fc83b9119a02e45de8ae517da08540a9809300963cb422a8ef28173178c2ae85d51e8a1e4c2518502815b086c2b0855f0d6a19bc327404f8092097400180250aba1a14027827107960f0c5fc8bc505b6074c05682f31dd6259c2b48be4815b2f1405c8bf8809f012412e8003004a013c18182db03a60f2c55580ad05e61d8c55240ad8aba3bac4b38569153d013e12e8003004a18c401b823b0abe158c10d805500420ab415483eb105d012612e8003004a0e74024804f0c621a1457f827115020f2c1e1803716122bdc11d82f30159013e1ce8003004a0124014825d043615842af804f150209c457f83cb078619a45848af70c9e1ad4056c7631605013e10d80af0bca178c2af85630b3a175401b838d00aa008415491d50ed23bac3378b03012e141416f89f88093097410d85610abe15740028aeb05ae09b41358aff150223343429141157e2bf4049810d0cc208a43dd87870176025c017c6b51fa900a60018025009200a4575802f04ba097c1358aed15021a2c1a69178805f000c0128049000a00a457582d7005e2afc057839d0bca167411187b50faa04d4576868b069a013c072843d1eee3602017c0490052000c012821b06ba02bc54b8895087a0c4c8d7871715fd00a60248003004a00a4017821b06ba2a5c0578895087a0c4c8d78717178900be0018025043601240148a97112a10f41ae80af062602b48d783fb057e0d3c002855d03a600bc03a80bd063e06844ab40bd8092000c012821b06ba2a5c0578895087a0c4c8d78005057e0fec056802f00ea0e7421b87f30f6e456c59f407584be0512017c39d005e2cb41118abd0f7100be12e8a8902c500a60248003004a00bc21082db03a601d405e825d00522b04562826b0d160d348bc8a7c805301240028003004a0d74057839d0126043479687830f6e00a4189804f165a2b8c5b8402984ba086c8d7802907421a2c0b1cb2d04da2db2014c39d07ae00a459683e1166d02f603a82db009200140018025073a02f479687830f0a1edc3fa915b165a03941fd8436817b0e745608ac5044603943dc83fb157901d602480050006009410d807504be15740d0895e80eb0b6c1ae80af15823cb43c18777017a2d1c1338074817b10848d78ff2805f01240028003004a00bc05e816316760bdc3888b4a82c70afc1ce825f04461ed43ea813515a20bdc1e38add0eba2b9209ac3211e3d02f601782bf00920014001802506ba02bc05e82f7087a1aec1e380e5165a2de45628b710126043468987bb0f6a1e1c3c087d501763e4426484d316d62da409a800900720af4545831504d63c7a09ac55d1c8a11ec5b6848f094a09b48c78a8a81cb1a2c1a686f10022459c12b40bd857e1aec10d839d0ac2157c59d8b6106261a2c1a691af0c9e0e845e280290cda0f5c5e887bb17860f844008f4b04aa0a0454c402f8092000c012802f009e35d4596404f8d160d3484185070022434a017c049000a000c012821b015e178c2ae85d5005e097c132826716762d1c54383c7235e45045a98fd3009e2d2a017c6bb043600bc05e8d75167502f605785e30ac2157c2ae85d5078e35d45a98b470cfe46bc3278fd31696199c027c50513e62d0a017c39d0aba19ec05e83b7078e00bc56081a10ba500be017867b009e1f043da914d16722d4c0a98135167d02f659d8ad105ae088c79e804e81731d8c5f9404987860f2c1dc8003004a086c35d80e5073a179c2f2859d0b3e106444a817907d2058c16d80b916ca2bb45ae8ac5004e074c1fe80491e5902e616d85e50bce106405c822f017a2bd417983fd07b6279205ccad517aa02e413390ab00e908be0e9822f159e0ff41ed8978845f0c7c0e9802705b63cb43c287870fea1f6421b8f1f07fa099c5db4163975a2f4457b8bc5177e2b440b18b6082f31aec10d85610abe1a2c1a6864f0466441a0b1c153026b0f6c13380750fba475a072c5610abe))) (q (q (ReplayFast.packedGroup 6 0xaac3a98755098a0bec04980b9085a1d443aa801f06321cbc0bf8093017210b40e185fd0ea217641fc873b0e723d4433285b9011a0aa476083e11cde2c7458f8d6b1a9a307c6cc8d5d19a61aac137867b1055007e0bf8093017210b42ec8327012602e421687510eaa0c640bf83f9012602e421685d919fe0e7c80081651d82005c005801f019e090c2bf857708e213b483588a51b2d090e121890e864f4094774808d02f64004454832398a61d74627431f88a21d543a982b705ee0aac0bf8093017210b4284831f0646243448589090d8e0a741108e4121fe373a191c7550ea60adc2168323125224543638221064e2e246fb8ec1001608da193d0ff1a990c8e14e84471c750c7e3aa8753056e024c05c842d0ea2176418f8d9305521b1c6cd84471d721b4c67f8bf514050c7e04980b90ea21d544cf8165085a33fc18cceb905510c0e774873a85ef11441f787550ea60dec15b8093017210b43a8839505510bbe259869e855717b422582ab08a23e22155c4510eaa1d441ca8093017210b43a985ed03ee470c154cdef1b15024650e8ded148a110c04842a59fda1e7440788f30b8e060452088e5207a28e214dc9131f0224d2149c733108109de2879064848f21fc1cf90f110d6090e1118228847b34e469084031a6508be003901a8453252485f8447125d088e0c08b5914e908560b289e08427070c7b8907282ff02e40bf85d921ce17b459783f1042326c47c08a44838b1c246f68e7682ff17648738a30804f009c61b41798012404205cc755144a024c3aa85d90172439c52840b98eaa17a449c8a5102ca2c444d281c1030220dc3ce87a111e63ea440d81e3044e036452791ff11da03746228a4d1d922922049c7550172260404980b912e9024e0bc8f8112f60fc404941798bda024c59780b912a5024e04989050173024c2ec90e7120d024e4bb80931622263a049c98f0eaa02e4049897f21662542049c42701721cec0cc817b0eaa1d344c68ef512aa17d40b482270126205c40f881b088223cc3bf88430eca05e445d837d0e2234b20bcc18121522f5c622898912de26140b1c6e7209902e63a887550bb247fc0388f7502c2149c4c1895511763e040e2897b0e8e30a436e81631312150483a8985017225ba0b1c1810a22200c25f89851d8a261a083c747020e30a20a9c7470bda486c0ca810703f6472476041458bda17640fa818f0b32010a09ac6670cca3e5a083c19507d207ec1f78a8881d716dc2f485e50bb23b1428290d902ee004c0ab905e81cb06040e190350a221e742e28fcc81af18c42f285d900863e5c009815708da417a05ec5d92006151c3b387510e723e8c021868902ae177a05dc00b011102e622381ea815b111c0f34097931e05944a540938aca05ec69b816b1a7902467f6817f0809009e0138e1a80eb01ec0df40718b6e3d42027c5d90c31012618490ad0a1100e633790ce805f0c2c5a08508805745cc36b4029988209a472d402784de370a002c6c512c9000e015803906ba02bc0278ff3009e00a406b839d004e00ac00280390092088c3dc87f50052000c1fd8f1900e9000e1ce8003004a00a401380390056001402482230f661efc3dc87f50f6a1f5401786b50f761e1c76f82bd012201c408691b700eb1c145e6407180521c14570402f8a1215842b18315054e3c7c38b870515c22fdc5e6834b005e074c5ba8bdd0cf210dc12183fd07b20e6c5dd404f80724072025c4a5200d01261ae802b0072012480e80af1fe50126015802915d600e40138003004a01c459d81d3047a17942ce876912c100e60158003004a0afc7e9804b000600940158fd300520b5c57582bf004e08f401c8b430d6a086c2f285610abe15742ce87690092193c3358b530ad22762024c6b50c621b4a01cc6b5169e086c2f285e30ac2157c2cd859d0cda193c34890d70a4a2b043b489d30a162d1427586d880570f0c0158027000600942f385e50aba164401c804f057e0b6c0248eeb15ee2f1433780ad178608ec00480371cf22a648e784970832271c2b48212809f00e401580270052000c012835d136a0bcc5c8802b0052480a01cc3c3045600e4284804985b60b7c5e44039805600a400180250b36167405682750d2100ae1e180af005602e401380290072012404b81d3009e2f9c2ae828f12ba15a41e58c00809f134c37d8bea809300a4013802b00720b6c05785d50bc602e4282804903a62c1c37d8b028093256c115896480732f2437d8bcc8057000c8408024804f000c0128039005601240158039004e097c0018025009e2cec038c2f70a11013e015802700ea097c33185610aba1cdc3af8b528057009c12f802900e200ac01483cb009e1d7c600404f8ec61bec602402b804e099c1088029015e0f0c57b8bc9179a2f141dc83cb0d4a19f405c8bad17a22f0c38f86570ad211543178801005500e616d82df00723f4c1e18bc880730b6c15f802704ca09740018025007201d4025c6631e0100e68908302804f00e4013804b05b60f0c5b0404b8072012c5b880290df62dd2025c02700060094024c2f30a11009e01c802916ea097400180250aba2cb416b826d04d62db4545914116d21bec5b886b5004e132479f4027873a2cb457680270cc208a43dd88010aba118478b848f0b0a2de201cc25d0052000c012839d0aba0124013804b0072) (ReplayFast.packedGroup 6 0x1d442ec8f8f01ea051487980eb17ea40040d088ff129208544ea40eb8ea20514879801f01d60d241a8808502e63e3c3b385ed21c605fc3aa860f1d7205ec06b81070b720fe45cd8038828b007c075834901ea024c05c842d028a1c6c3878e5c828b024c05c842d02fe03942f6801f21c61d4404281731f1e03ac1a480f508a607bc0a28755112a02442f485d9032a154c2348505015e30443d087e321c600bc0b9821f0ce600f48f7904102f6057c8008383129205941d941958ea206520a2c755112a1d9c3a885551dfe177c2e1814511e206567468e591c7a0b1c3ae85091d222ea418541458bd217648a140f58eaa03ac44a801f069203d43a8808502e63e3c2208195089a02140bf87510bda17640fa81451f4a12445d4866b1ea200ec186419582fe17b42268f89222103ae00f85ed21c607dc75b81fb032a11342cc87550ea20e64042801f02e63e3c072809102fe024c05c842d038617f42f4874d0bb244447a8813522fa010c0b081770e5e15d40ec803500761e9c8488505108e155447887651cea0e1485a40e59622024400f817f012602e421681c30bfa176407288190dce41d477c8c29209a0364075816103b21e743d088f31f520a6c7bd81e3118a31144d340eb8ea21764038822881cb0244042801f02fe024c05c842d038617f43a887550e9a1764307817303d618c407281611d7205ec8ff8ee90b6e3dd409a917d03b21e843d387e3108e054c3978ba90aea1d941098f07047a154407582438e8e24d2109c093017210b43a685fd01ca05840e1817f02f63ba40ec87a7108e007c042817303d647fc7ba81530e5e1d942ba875117521e843f185d90b6e45f409a87551d7202447838213047b3b1485a8747185209341f78b4d21220fa422890f1069a0c2c21142138172024404985fd01ca058421681c302fe05ec0ec87a10fc6007c042817303d647fc7ba81530e5e3c1c2ba85d90b6e45f43188b110eaa183c2a880eb0e8e0a944d04153959624ec236855081cb084c5888091010a007c0bf8093017210b40e185fd0ea21d542ec807104521dbc36e80e523ce2524536816503b21e7440791e111fe082c35090c714ba410c53340e58bb201c439d842d1292059469b80e506e61102072c6dd1a5a25240a98d0914da082c38d80e511fd084e048801f02fe024c05c842d038615941149075042508a63a3911084271ccc58885d90ede1b7410986190b5e3fa2109c20b0fce21043ce8945115a478448940ad82ce2782048c17f1262024c05c817f012202b40b38a2e83d71d443a980bd9f1e4282056c93114622c44517899f0b6645da048c01f0172024c048842d0bfa1d443aa85d914622c4403891ff133e058447088491fda443c3ce8a2111e61d1c8549075145902460bf8930810b1d443a986390c8222040bf9191010a44443a885d900e22262042c217043a1d442ec8747231216647a8873b073e43c444c401f82fe024c05c87510bda176400f821d042e464404287472312041c2cc8f510e76091a042c17f003e464404980b9085a02144388879088621f442a87510bb22c4443391a100e221ea042c17f003e464410d8639043a024c05c8751010a1594399816b0e7a08f2042c42d0bfa021442b885916223e044294085843a059404280911106221458891ff10d2084c4264091870a110c698408582ca21cc43a85c71622219200fc17f012205ec04280b90126007c2fe80ad13c6111c7e687a11036089c50d40ad8e7608a200fc17f012205ec042801f012617b405680bd03d624444a3921b0e6605ac455873b1a5907ae5888912817b02b40bf809102f6021400f80930ea2059405e8b111852479439d8d2d02a71c4438b886d1a8634fc3318a9a817b024c0428091017210b40e1829314e902b60bf9111012302440a980ad02fe244a056c15302fe07ac4a5817f012602e43a887530bb247fc2db8071185202f431886ed1666250c49780ad115907ae0a9808502fe024c05c8f81085a17f43a885d9125624cc8ff88a10426058403841538bd2024c05c808502a607ac048842d038617f44d891ff118a08541f7899283d705940e185fd13c606042238fcd0f3a1e844798fa9143a078c8ff80d911ba31143d88ec91421054e04880850172024c2fe874d1f9a1e743f4815302ca171c75d84431335054e4d089fb140d0246042809301721d5458881eb02a605940484153962217f42f687472436065461481fb02a63f3406c85190f461e344808a6115de28720f5cb1102fe252a042c085162228c2042c09302fe07ac498801f017210b40e187530eaa1d34502899f088e2f5c3d587eb080e090c0428d7d0e361c4418b831b1b4236946af906719a9090e1058a30810b111c6be80851b4d07ae00f824302fe024c05c81c3055607ac50242ab82fe08346be82ab1409090e12180b883d7267c470893108de07ac7628a2685570d9c4704085863a0ca46b691c319a9007e22582ab05ee0c7c1be801f05fa0bb417f845102fe024c05c842d0ea21d546c98d4d055235ac63d83951d820f846148013001639bc6ae8b3d010a334c1958d99183e098c08588c8803f0aac228801f012602e42168d930487267c2238a04803f114418f8093017210b400f8243057b366c3ae8d9c848705fc3a887530eaa2ea418882bd104e05e47d3401f88a20c7c1be82bf05ee)) (q (ReplayFast.packedGroup 6 0x8da107c3950726190c00b82ba83f70b34695415b9a3e347416c8d0c8257113477440e79b6a36b42498db0806318c480740018062000203ec6991e1e0a2a018c43b08a60dec07340018a121b1c6d28001210200043638da5057e35b40188c7d059e364c80c8ec708724432018c6bf07e62112000cd4f000235b416082c9006100066a786c71b4a00045498c7d05ae0b84018cd7d0896364a016c3f304750006016800100621b1c6d24031805a000415f812b1afa1b5c0188d4f210235b416182c51b2631f421c884480632c8c3aa860f05aa0b0416b8d931ada31f42068f38805b04ac6be8293062a1d541fd825d054a357c10c802d1b461a7c34c8f5d15b6123c33486670cca36946a781fb1b3e36a416c803104d634bc6b68c211a020ac414284af00aa01f40ad8020805b0974149812b1afa0a946af8271184201547b48258800304ac6be80010e2e368a000c02d1b3e04ac6be829307f6083c6b680010f66423c6a78669051e1a62016c12b1afa0a4c18a83fb044a199c34c8697094e128c6108da1023a0dc43eb87d30f6e00046b682a7056600b41478d4e844b04ac6be831507f6368c1078d6d00021f4c1b881090e021c64386829f1b4e36846d2867509d64512107c2a70a1100b61078d9f048a368c32a82251d520e740168d010f8636a479783a7215e364a122c20f1b3e199c34b86d304890a7e0fd825d1a9e04ac6be829307f635b416080010f66423c6cf87171b46199c1548697048b36942538c5d1841000618a87bf0f8e0a7c8d582a10002335431286a9048a369c1a88d5e8553353c0958d7d1ada0b040fd825d07f60aa436b86d309f213ac3708c7d1b42369c08d87c885531d5421d855b0612073c01f84f9019d07ee6a7812b1afa0a4c18a875507f607ec6b682c10062368c1368655136a10ec2ad83091b260c2c87482a90556423c79782251b3e36a41ce84f919f90aae3d987c705421a8c38c86d109e63682154c9b50cda19ac3678d9f1b523a9c68088f50ad2275a018c2c10d3e1a647ae8667091e19446d28d9f104a00c43e587b70ffe2d242308c21099a3c346d041fb825635f414982a7056607ec6d18f5d1aca36920fdcb230eaa183c13685d3136a31f416a82d91b2636947df84171e7104ae1bb80e7a0323b1c07383730dc20d0c1a385091ada357c3638da50dae203489e8d4f1b460b2c1318c7d13b613ec72840e7a0321d142d38f691d8e1d547f180e71ada07ec28483810d8e3694357865b025620346a7412b85920b2c6c98c7d201213cc09584e90a3d07ee7b487550876364c20a841b0ebe07347a18da881cf40642d38ec71abe1aec3ac82a901ce10ec17681fb1b25039e1c08b290a86039c34f85450292093c4ed42a985d242041c08da510721d743398da8854b097c1338d4f1b460a6e334869885271b94145c7450ee1093e6b1826304d23062126cf931cf9040e028810302020724597912c848f1bbc7d587a4847b3ba40be42298c7a3c820fbc4151062106a0f1cd8d1bde0aa41ff8d6881cb084477481f703c60dcc1bd8229222203944ef422987e21ebc4c989bf089226da111d0e91f8e1d641cb8eab0a82004c00580892091084e7b483f881cb03947e1421186f6276a0fdc7611b4907de2258d9303c60dec4de843312bd07be3c889b883c70dcc1bd83eb07ea26dc48f89bf13be276c7748b1113ae264c22489e912bd07761ce83f5034602320e2c603098506560b387991f6d0646260880682bf1d5420f41579912379471a82cb196502ae15c80ab056e073c2f74133a07236aa083cd451a9e0f6c6a540f5856e2e8c15c40eb814e07ea06bc34f00a2145c09980b9814a040204bc60f0c1a1bba049c12b21790246334828b0d3102160b986ed21761ba201ac7351f39007e00f8035107605fc07286e70122024c05c894b012e26c42e38c29148900d60728091017203ac10885d90ea205fc07283ef006a021407580910126252c05ed0d1136102162d78f5114ea16cc4a5403582fe05ec0b080eb012602e401a85af0b72041c7f6403582fe05ec3aa87511d721d1c0b98085003e1d4c2ec860f01ea035c5d487550172024c216817f003e03943a88eb902f217640bd8753010a05cc3a380f5026a057c30780d70ce21cbc0b080bd038617f43a6803502ae02bc0ee87a70ede211c1a68765005e1134388889e82af02f40ab8ed91851055e3aa830d08822b0a01ac42d02f2057c0b983e9032200d401d909102ad057e1b9844b08a21af415441578bd2176428281791052055c22086bd227d055e2a782bf062611340a888f1195a1c446d840f582f6193c39c824f0086055c1f440bd82e6021400f87510ea603d405e4145808605ea07ac75121e61d1c075817f012602e421681c30bfa183c1f780f502c205ec06b85af0b720764083c0e502fe024c05c842d038617f43d08fa913b6252c7f3806f033e269a07ac6c301ca02440bf8093017210b42fe874d0bb22fd407a87a7108e1d9439991e70446252207ac09102fe02e4049842d03861f9c41b894881d7007c2f680eb0ede16ac0fa8093017205fc07290e3010a05cc0f5844d0ede1d543a88c29072a165c21681c30bfa1d342ec91111ea245f409a816103b21e9c42380f523de1cbc0e2876481eb10b437f40eb8bda007c871817301ca0244042817f012602e421681c30bfa) (ReplayFast.packedGroup 6 0x44460345758bfe16dc189830b013e42da1e9d0df07a615da080c1790aea2a8c080452b8a56162a2e2c3cb1e91170e7a390c081bf1ec44cd80df1355049603585310249153e077854f1da505d60ba847283fb11540a641f3a1b240c41864075831207f40f980748b53116422d846283d707ac7de429d853a27fa2cfcd791b120e9c6a4458f82e211ca010cf2500420ab40af4585882a349c20d4575a3923ada2b0c55d22fa3bea2afca13147609044e7455b8a3e05ca236c46d0af9153e10c821b06a5153635986d2897b117425e84fc8a8707040e189a48a730b9463d447b88f610a229bc53d0e7d14be2d68f6d152114b60e590888a33198c7da45138d9e1b32288d0191d8e1d143ac407f80fe0a62287c5f71f6e3de42b6450b8572002411d40fb90b603ec2d581f88a0733fc6ca85691b3913c633f85cb1e1d13666718f9f1c5913163b7876d0b56474a25cd0190b56404a127c24f1ab912ce27184f10bdd0e76185839c895b055c8b6449f8e1e396224cd139005d11be0b5852e87ff1b9c0b98f8e814f181405341d9830207040b385f71dfa0762091c06b0a62048a1dbc25f1be506360c6898c84ef0904711418d831a29da111d0f50615063624c818d095a0fd453a846f1ca206843aa818d1eee3b1c3a1874523b60edc13b822308a60d0c874427784ee299c47f846f0876402424f43b7831a476c23790cb0a8a0edc409875921d10ede0d0869f031a11bc580827714ce10ec804844b0a12297405b8a2f076e1a4c1ff44ad841229d224fc6c51d5d126653b846f1f9229d20bfc3f502fd11be237849914e911be53a8a4f031a1d3c2168a77041216fc30c85d91f863ddc4d68a430e820fd40c284450fca28ba0c6c18d1319105e1dc830a8427001c8fe418d84ee299c10988ff016606342378a7504063ac42cc91df1622105c24f843b0c32187422990e923ee3d341758c830dee321224fc43b04063ac42d48599031e48748ef81cb218a156c15383730bb210540fb81a10c2e0ee42a88309061643e487b91c4882f23fc53384038166127a0c6c94904ee299c10988ff016614dc0c68a1b080626b20c6c27714ce084c47f8537082e02cc2378a750966297c2568a6f0a82422c0c684b88987150430e440381b6100c70841e78892079a25cc27714ce1b5c06986c5198d105e10988ff0972123c20b89ac897311bc10988ff04ee299c53b84b39d8e26b437389fd14d9084e53a846f04ee29dc1058a672032084c2cb837d0c3a142436b8143016e1b14641421388a610e40d08212895b3eb44d7446f94ea11bc24ccb1114ed12060d0869e88e31764864446f949e10b424c827714ce11c447f8b550f3a23cc237827714ce10b424c847111fe2d543ce8a770e9e17ec53a8c291f861b742ec84ad0902422c53644ad8a5a162a238ca77085a29d413b8a670416432c2348a5d095a26b453686c50a6a11c42a28db11b2e10fc36b44ad8bf612fc303874f135a11bc52187ab088a2c842c7449f8dae034c84e8508893307040e189a2892b2e942a944938bd217ac20c4491803e3f0a13bc2771f1a29d213bc27714ea18042488e5114ed124613b8a75218e23fc7628a771622120213bca75040626b44a48a75092229dc4c681c104ed124653b8a75041623fc1018ec50903293c4a4898d14ba26b42da806b082e1204521846f0f5a3ea44f389d707e611c2240c747185241d436e8a6d01ba14e42418513102220543fd878f093e1c5c09142778302082c47f87551eee3b142cb874114ba2ccc2da827714d911fe17784b888f730cc092441794ba105c50d447194863e04517446f948640dc4d64429838610a2234c7471eee0fac00f446588862e82231c52502e5118632786cf20a111560608fda887b13b418944379f961bb2211c74f1e6910760b28802882f14e406d91950807295c802440188061002203c407082e37d41738c90882f0b8c1728cbc880f33246ff82e11d251016189830922fa3762201cef107a910068188f2b17be1f421ffc6c918710ff63de907c8363007400681b102ed0fee55684ed1ee90fa666d83b1199d0f1e10e8217073d0f0e1e183c705aa0b5c66143c7a26e39821e1cdfb1bce0b6c64b43c19aee35641608d88876f0fdc4e48ec313a2275c4af81c120c50eb671883b705920eb21dbc3b71be50efe1d88e52850b319c1428d0e8653390c1948ce0876f38c41618de0875b38f41608e5887430e841d682c905aa359a1d6cd490586351a1d0cd4d1ad60b046bd439d8a120e665a08399073a0b0c16e8dd4873b37941688dca87332d0485882e3172d0e4e14789c0858f0b1c284439187223c721c7c09f05750e362f98f4e83af07040c08efd03ad0e2e1c5826704ca303a1c5cc0904e232721c4cc0b193209a465842c799260b1c1c482c522ad0e261638e4105b63292163c2dd05be0b1c65040d5802e002c06a42a5854a343a1c3c3211c110c061808237006e052a1c1c1650b8d0dc681f84ba86bb14d422f84d8864f02bc18a43198d8e0c7c18c8d84863f1b1c6b943198582355a18ac3151b0e355c16b8c82862b35248c58c7682af32240ab42f79c6e32a416f8e4c85570b1c66642a99f0a3e5a0abc15705520b9475f42a999160b3464f42a582b60b1c68b42a1802e002c066429f801238aa145c09f1ec90a161628d0c848b19cc8384225806e))))) (q (q (q (ReplayFast.packedGroup 6 0x97c3888df6899b397426686a089a30afc06644cd9cba3c3472c86651e1e1be472f44a78126129c70587111c39129e049804d025200a6014826704ca3132094c66902521c1c19bcadb05cb43ec53c42698dee397a0d4cb7b00f505267498db30eba3a5a09ec1a91af5013632c872d1bb9008e02680228127276c172809306fa09a40a485a30ef1024e1728a7908a2024c13487bb0f4a1de427e813d065a0cdc50e426985ca29e422887a50e0e09a219bc373066d0b9653c80930622129c1bc837d0a1213441728a1c894f1e0c049831114f211443c3877b0f7a1d34786869f0f6e129c28084cd0abd1ef61f88f69225a1bc23ddcf0d0e0e1dca134c2691ab91ee6281818c8f6f38743878e188f631ec428447b3847208dc319909a8f63114429c477f8bb23c52366c5d9204109a66cc8269183d024e04982eb0d9a04fc09d83790d2218cc4ce877f13b51b364ed80931db600cc04f82eb210e1e0a049c093027e0df436640938f620bec1b987b300661edc40290f723a2337c7af853b03fe0394049874c8f6f1ec41b9832d14391ed6228874c8f671ec417d878308a203923d8c7630a111b063608e1c8ee31df4284448b8aaa122c2ab42e58ee22a5c17247a58f1e1dbc3a280908f0f1e1c3c7477b86861e3c3b9877b13b51e663458b370f32095a3cdcd7f185245d23ccc0111ed21bc219bcc750a110b9619b82e48ea31a543a8478f8a5e1e3a3c8cbcb0dee2f3a3c7ce930dee3a523c3c7730ef73c343bd47519d8e1d42231c64908b60ffc231452f8dfa1c2474c424d98520932254c9db06620f9e5e9871d095201741f3852e8d731ae435bc68b15121bcc12b874700be3ddc2f486b7225d1e1609d803317551ae633f86ef0dd63eac35c900b1e211e0e228877f9aba307c1308d4c8efb1144811477b8ef61bdc6fb8e1d04c2313a3bdce1f1bf2098462847798ef23a343848e8a8ef31c3c38a8e928ee71dcc74786f71d191dce381870f1d311d5e2609150859b37e41668e4286631d5c74a8ced06763a02196c33106590cde19b87728ecf1d9c74947779d1637cc1378c4a8e9b35346ae82631b310cc61988cdd06563382198c33706623822196cce71c2e0cb471d44cf8e9a3a32266c4cd1d1a133c65f47578eae09bc6288c13067631223abcdf919b60cec6f840278eae009a172ccef18c60b9466d47739be23a0c1728cb68ee33b1c8d8876c89a3134470e47679bea0b3471f47578eae098c1348c2c8ec711448b847579bea31341308e1a86671d5c1998e1f0656390a3abce3b1d0a0cbc70b43398522183c614876f0b2e39f2199c339066638223a8c6bd0ed9133e2678e8889a3326c1728dc286230c4456144cd9d0e13442668cb88e9b38f41668df2880316dc200473f9b661a82396c26118811c7e3848e5a8c43188465545ad8226338a0d4c1b9035216b2094c217043600ba075c49107f10316815802f013e1aec24c913320321d5422983f30b2e169c343874303420fdc3ac80eb0282031409481770a3e175c7a840eb8b2e03ac599857481d71a1c2ce85ab0eaa183c10690ef20d203ac5b1860322691c6638c825f04ce37d238ccdc304da386a389cf6911291c36388871b1d191c1e3348f0e8e031c4438b8e928dff32e40868ce88d9b45c4284438780220ae218dc31b19c20c5c66e4321821a0c8464d431b86360e1a08ec11d022e32ea352c6a51896045460943298652334a2cac03714f514de1e58ba880b714dc2ca8b3280af03fc02b805a80e7082c2294023804601ca001c003156d0c3e3668c0d021a304a163c30f058d1b36088811718c51b2613882651c35015e02b80fe8d831d7471043298222307a18ec329063a0c6c67846b3803e1db2356c2d91d251aae0a084528d531aa461682711be91aa6136826b1899196632c826b04be30da231c45908c51a9e24b8d3a8d4b04740888cea8d471c443828e988d431d74730469b8d5e0bb41a18bef01561d547d586d289fb0ba41a18380827b05241a485170205024e09d8033069201444028f5f19be04f404984a7165e13042ed84fc8d2b0d0c35d869185d641ea14ac2950d0a0cfc8bc468982860bfc069413d806604f442f42898cde0bf4144467d8cda40b233dc03702d919e628b904a898716f4261466191d201bc46540e18cbe22e407088b08cbf036c06e896c8caf25c436f898a853b294414e8a1c800b1b1c00246558d8e1b144fa45d198ca31fc2b48c86854b33ec67a82d91a0d07ee31a8fe082b70a940ad82c103f512f62ac856d097a17420bbc177235a389a329c4931dcd194616b8d4c8a73366c29c8d4c810f00cc043464382ce33fa320c2bf088118be2a28cc7208e3a72316cdf919820b2c721462b8d963ffa314cf712009189e0b3818c8c0b1d5c302462586fa10ec84f40b9854e02e2308c74f14a910de101845283e743cc0f940eb9dae10dc30880ea83fb007c7bb40ed898214fc07681fc8c4738fc740832b1c351886620810b19c5187e06986032201185e0b980f103f1183609a86988bf717dc2fd8a668c0b3df420d45e380d601b449045bb80d601b448c43dd888a0f72263c5e3098d0a2e17a828a8adb17dc2b6458f8b76163a2f5c03f242d04de1a481371f89177e2b28c8087bb1d3c1ee44c78bae131a1accb5f06b1174e2198c2e8b8f19cc90341e98bfa07a22c5c7ef22ca) (q (ReplayFast.packedGroup 6 0x8c37386e5010a0a1c01c84ef028e155408e84ab02fd021635782170cde02120bfc17307e606848be91ef1fb207aa01cc007004629e4373817f02e600a44ed8039219a07aa143c007004629e40bf84530dce1abc36885530cde051c026803913b505fe37381730d5e198c89e8f3f03d613cc26f411b9fd6146c2dc90fc822b386471e832b1cfd043e087871b0e2a396a087ce590e2e3a2a04ac115012a043a08cc45908b6156a08ac11518c5008e00380230d6a29e408d8ec717b60bcc3b7876d0b2e1d142ec811d07e60fdc0d0854722fa046208ec9db1eba0132087cce3021e396208dca79000e008c35a82ed1f32046c3378ec705760adc1bb83790eda276c013817f2259046e8a785a90233086c87d41159956045465d40c588a2024204ac11b021a33aa023c047012a396408e8c4a812b046408d8c40808f32ac08e8c0c805300a40238e0a80470a1c011809506aa287413482e5018902561438355143a24041b380c480470a1c01180951cbe1bf472d40958e0a1c5c74a404780520e1a011c287008e0e8c011828f000e3d7434f8dc50a920cba011c31d074604241438007008e19bc10b8e0b1c5a397c0628c41066632ac04a83b704ba0a8c8b182bf0f8a1e04011848f1fd618ec7cc43b795b643ea199c0470666001a1d1c047051e0a1c00380470cde085c56d90fb13b6240c1db836307450ede06283a386aa287a1c3c6c9186d0cee134830f11b90c76143831c866f31b465c856919850c761aa831c86670c141c942e5825e224a143c047050e001c02382fd0cde085c11d800f05c90cbe199832e853709a450e4047808e017c14d43338e061c6c72f432f8e0a3a3a14dc31d06aa0a6c1998a1c863b0ccc50f429b86ee011a13cc7150e063a52023c04713b505262288256825337d465e82cb1c7d025e2798688808f052402480470252052402480470066001c0298355009a011c5fd8f6f1eba3c3413c8683012e36e45688b9d179a148c46c42799eba1a7c257868084af483c63d41ad82f61ee20a4c7b5000e198c7b78336825304e41d18d4c818b382c716832f1cbd025e72c83b71c31013638c8e0b224a396a023c04d0cb2382a017c055035a0fc40de8f7e800f011c003802f025205243458279053501763908ba8805f001c815802f00ba011c53c809707ee0fbc1f981a3003e095c062802f003e095c76387690932469c34687430c66096c1178739073d095e1a6876c812f086412b809718520d2c4ed84530ede1db479485a9027205042cb868d1f460bbc14a4257812e3b1c614882e80bb011c003805d058e40ac53c8129029209e404bc34d0f310176023805d04ea29e404b805d000e011c017834d018906ae18e84d8812f017453c805f8eda0fcc00f405d800e011c19d868b15120e1c379809704ae017c02e83e71ece1d1c8f18453041a16440d543e7808e0cec345838704ae084c5448007094e05221c3c0470676001c1a6802f0e0e052219cc33914f10cee0038128863701543108ff485f706dc83c42958d523774620826f1cb509fe262876d02fe0832139c9db1206287c1b18e5f19c60cec72a413f8d4a1334620410b8e26077a048c49f183d001e003827b008d001e0238007067e09cc0238007067e042c1be80911ec61e3a085c13f17922f2c02380071dde0cfc1c082eb0f1e32fc419829517a633bc627810b0ee6236c254848a827f011c003833f027e09ce34581978f323daa09fc78f027e0df40238007067e2f4c41986f70f221dcc5e683e7091504fe02380070f1e0cfc7b180918c6218cc1c38256800f011c048813f062209cc34583470de6095c0038015043229e43fc87471eee08cc00f4007808e04fc188827301220d1c3458257000e065c379421186362b5a048c0910f1d065e1f58236812304fc18880470d0a024209fc27f027e011c13d827f08ce0bec6fb82bf008e08443458d7f068e095c6278213032e13242808e9309da09bc3538e88842309fc23382fb1bee011c2d68e9304220dcc1378c4f150a18861f891748b5b09fc74c8e4108ce011c4198cef066a0dcc50e427f84fe1c242288d988a031a2c12b86b70eae1bba233c0470a020d1c233455f8f3629e2280c27f0f1d119e13d838084ff011c233819784fe20cc1a386f317a6065c02f86b90286084c25391d923c5129e7d586ef1d963c42233c04704fe1d8c28483730e3a0c6e6148a788127001c9064047894e011c815850101250c3e1878620808f011c25386ab094e0c6a023c4a70292024c14784a7012600bc0d083f707e615742af80470c06032c18d84e308ce29e4307801f018a17bc37391ad21c1168e6ee83fd1cad119e3598a78820b119c0824047805e027c067803f00760c6c2ab8553008e16e42ec857d14f244543b491f90189157e04f80d3019a4054301803f008e3acc2bf42f1813e0bc48434501851e0522266c5ad1cb10ca61948d7a894f024c25384cd050e0dec3d844cd86f6027c3a88a78894f024c143837b0ee104fe09f8d9a893f31ec0858cd286371c3424f8e5c84d30c6c4f7413d973e2e7409e41498e021c7c72e40938126276a094c6a304d23972049c093094e04a470581490e3236cc36041498252024c70e8e0b0df6387c3ae867f1eae3882094c4a7012604a4266826702921c62266ce5d1cb61cfc8924129812604a42538093099a) (ReplayFast.packedGroup 6 0x11d204ac5b302ce06747f640859cf636441d88d4a80ff30746c1826f1a91017e0c78370807310841e9818d0bee00e202cc96906da22ea02ac9a700d62312029c16716dd00e601c8fce80a323844cf8a27100628b201cc7a10f4e206c25e402f8bf2299a014c0b103ad009e013806900da24fa013c8f7004701bc4564015a336247a003c5e31395000e011801500060d14017800304f6008a001c023002a001c013802900723c2c3188ad715120164229812f169a028c001831b07e20f840248103011a456476f853b08323f1c2f28efa80071a3434786310d7e00dc17c85951c022eac02981b9027a02fc0018748807300a40118015004e0d2c02c8453025e06bc17d80488053008c00a802715120164003803900521afc53c89db18522b3414a403980460054013802f95120842014c023002a009c5448219000e0d2c024866f14f230a40f5863f22fd009e0148023002a0164013802f217a001c1f7825b0d1e077c28e8dc4805f0054014812d00460a0c08740298052009c00a8023000e012476f8a7902163b1a013c0230496092400a83510432001c1f983f70342157453c860f0ede1db42cb85ab0b4e17642f485ed0a8e45f43934015804e008c017801504fa157a00ac023004e00bc01c91790d1645d400a8c2904e500e60118281004f00bc01380230672009c0178015000e0144480838105fe00e2028cb3d120201444ed4027804609ec0178015000e015454980270356237450f827f0651009e0038055002a1abc480813f09e6009c3688f3f0cda2f1c2dc81a080ab0c3c00a890080730314187402f80aa00e400a837306ee017c03f80230f0a2a142e0800701a613e427984b10b361684017407f8046015402f800705120dcc284833f0291017e02a837706e6008c1a38039000e1b5c02f86bf09e6276c13c877680bf015400a80c51201015603f8015004629e402f845305f609fc02a834d15f601241f8859480ff008c140805f802a001c4808a79027e0c3c279902f0aa5014618786bf052900e600380391412008a01cc2830045009e2798556802b001c01180150072009c09d805f1ea61afc028807f13b60cc450f405f86f2009e0038039004e2a4c02f81ab1439017e0138007002a00e435f80230d1645e402f829513b5009e0038015007229e40138ec711dd009e00386bf004e114c4ed81390529017e3458f5c807300e400a8023000e017c53c807f8522183c1be83791852093412a85d90bda18c42a6405f807200540118339007216a400a80230432001c53c8c2903d618c4337866313b6096402a82948073008c00380150072014634586af068e1bac32d837d0d6e14fc36b40398046005402380490d16001c01c8453010a3b2c102853f223a0532023c68b069a065a01cc007050e012200ac02304f60052015cce10596336a00aca7900be008c003828104ea0a0c34586af04320fcc1fb81a307de00ac376825b002600540768bf119fa0e5c117839e8057008c1a6804908a60504087402984ea008a013c6af1e7e032489e4023800e008c01c8029004e1a5417f8c03227a13cc50e86230e2a0452013c027005200e4011800700560e0417e89db167a1ed2015c029007229e400380230d5e0dec36b86d30c62196c2608a1d008e00ac30181a0808f183c28b84ef065a1a6c884859d2031009e0148039000e008c357837f06fa011c02886d7227a1b4c318865b098201fc015813b004e276a03fc02906fa001c36b802300721abc36986310cb6130489e805114f2011c1bf85d913b63ddc01385a70262147a028c02906fa00e400380230d5e1b5c369853f20b5011e1be86af1e3500a60238029000e0254011404d85420742023c04d005200e453c8023000e287406b890100fe03d40d0855d0c06011c27c810f0d5e19fc08d86ec808f01240238895152e029402887550172247422981ed1f9503d600386af0cde1b4c182828d008d035e35780d707e606842ae86030202086c549810508a6046436780f4823307f409781191f7104163018299029a19fc0828f9b209504061348049024e032489e829881af1abc10b866f0da608ac1fb81a103fa165c2a38fb8812b2cf4087407f84d22a4c04a404d8052043c00380230d5e3cfa014c039000e008c0d8807f08a6276c0268029028e06dc33d407f823a001c0118a79007206c4357825d00fe132427584f309de06842b2855d02020a6402480d7143a240407a82bf0b461bfc19083fd19b504060d083f707e60a34840833b0a2e3f1408090e0828f420414d407f823a001c011803903621abc2ab905507e60fdc0d085b9028e0a6403f84a50da22fc450e90f322fa09a42be85d902f205dc3784147851a05fa08ec007004600e40d882a3023a01344ed411d8546008c00386af0072047429f86ed0c7a18c427784eb03623cc48408537143a15fc0c6814716ed0a8e53c8023000e1abc01c811d0a7e1bb434383f303f9051e38b8e1b062e38fa08ec007004600e43578147000e008c53c803903621b8c151811d000e0a1c01142a3850e449c14c42878d5e19bc36841b18d5e19fc7f586ed0a2e3b2c79f417f8daa36dc422833a828f3714376403994f2001c01186e70dca021401c837706e644f43da89da8073001c0118a790072043c22986e702e6198c0f58b3d07e6068c7ec81b1078d00e653c8453000e))) (q (q (ReplayFast.packedGroup 6 0x440c538402f8d8e0312002c05500b247ec293802f07ee3e1c2108051000a01c405b801f1f8647fc0c685fb0a1a2c4405f843b0162267c4d3846f135502c636280b1019205ac0848a491f0228e2064ca27137a28b4349849a816302c450b40bf88420144017800500aa01c405b86c50a1a01641fb869f23f6149c7c391ff0e76063422086d71d8e112c36e80bf0e6639c438b8ea0817f289c06e8a2c80b300bc02a807100b102de00f8fc323fe06342ac85fb0a1a2c4451589a914b228f48f4816b0b620614475856f1286205c7c38a651f761d047bb4071800a01548ff818d0a1a082c0178b1100a210e421f807107ea142436585090dae150c2fd80b7017e156449f80c908be14d43174071800a01548ff818d005e2c440288421135207641fa894280ab00bc588800500a2108402a8b0521ce16fc10485fb0bb218741f880db00e2034c21d80d7118a23844768f8111c9035e36280b31622150c293818d0ab204148f380d71ffe15044d3410581662c442a185271d6a076c52087a30a8247e43c6880b1c220d7450840d381a601c606d8055041216fc30e8527005e0fc40028b05031a2c440288421145626a451e810f1f021504525843b00e1036e1fa805481af26ac08289a480e301c44d4405582560152038c8fd14ca01c44fb4055805e015421f80d701a7014400280d30dae142405b86c7089a320a06bc005031a01442fd802f162210844d481c11286059c06b81031dc6018c06c87a1103615b422e810b090a3be437380da821700140c68051087e10840178b111352250c0e08ee30f3a23cc06b85fb02ce040c0858111022623f206dc1c10bf6059c0818ee30f423ea447e818101b63114507411191fa01c4532410f838228ac6178a588217265c4f888d3125a2492064c939128a24fc3a786cb0a52136a058c733145a02c45134005800a042c017805123fe06342ac850d003e3f0c588805921ce3e1c2f88987130a16c422f89550c12043c4bd89890d8a40640c28741019101668ff8054800b00bc00280590216007c7e18b11021f25dc4aa89831f0225ea02cc43b12d1001608582bf0882014415f80d32012001402c844f0189037622f85f301b9042e226811b21963ba4087810b005e10e40c68111103215142ec90c90c390476238861a8237014421f844d000a1b5c06980c50a1104460888982823318244c68907131226142ac85f30b66060422f80c8822b169c2cb847e822326140588988821f2554588802e821701444c3410996b6407c40d85cd213104163a784da8207070431441018e9e070c3ba40c9897e120c294882110121352017c101132200bc8ff818d00a217ec2868421019204144a791fb0a4e03d4531838d1036210c08485090876040a084c0b70c55041606480ed87ea253a064c101132200bc8ff818d00a217ec210819901da03d432e88eb103626cc42180c902071844362876481db04040288991005e47fc2fd818d0a1a108421f8509016e059c531845f01da2d6c2e7881d10161b2c26e402f805e240a076c45f02ce15b476885c881bb120c57940c984063ba490e9110816312fc2b5402f82560144210802f132206342ac80ed0412040406e873b019210ec308810301620c1c82387af0a8603d46de8daf16aa2cac26590268163040c4c880dd020202cc0768209031a014439d80b10eba321a081c99108420404076820909861ebc4d98eb514e503264c8810101da082402880c88203014453540ed9322063402880dd02f61cec07681010206253c0b38d0921ba1d741838d068207032407641019322014406e80ed0166063408484210406113c08080d30876150c5aa87a11036253c1138a3482031cec0bd810112621ccc0b58c7082031cec0b381d518e231ac3ce91e711e6035c088900481db1cec0bd818d128628ac8f481670b6616246848203135103764c88051087e29ac22680c98212100a058c73b190e320c399847920ba289a038c0dd038202c43c5812080a33e34882805080d725dc859895480a30144300853d089a186a028c6011d8a01ac0288945127e22b44a78b111226070429884210bfa032400f89311f863ddc2e989350e8606340c2807120ca05847b840c9887210fc49c892703d21e74479858d206e090a02ac01f1f864442028c06b084203b45888051118a04ac0ec818c80a304ac0768b1100d63b140c6805102ce3b1421084390a863b8c3d08fa900aa296c4d581811889015621084390a863b8c3ce88f3087e17dc762892d134e01544d289990a620322076c0ed14e5035e0e0818101ad03b60358ec501da240c7748203020210e421f8543136628040f487a9125904064d98a35083a298a076c90300d606340b38ec501da1cec0bd80510406342407ac733146901460b3842100a103b60c68167084210fc28480b103aa1e8c3c68a6306da0492028c051044e207c3d38ee303aa07042a180b108762662035c9071d8a10844c288bb131216d403586070a62120c4c88b1112aa060406e8803201a05843fd849d08ba2ab40c6855902d2159c2b483e312ee1d0421c843f0b1a260c4b48789107e1d3c091811f05be1d92064c36d019100be2fa802e819742a452b80ca81af16cc77181670339032e2998f72819302c423d40bf82ce02fc683405992d2034c02c920b196503169058c82817f3e8464140a38196) (ReplayFast.packedGroup 6 0xba420a4031809601f48728ee9031a039400983f500ba10ec05d86f30e3a3b1c018894f02ce305467a826f1a0900c677482550062253c45e8069183e1d7c61340bb809601f48728ee9031a039400983f5017626444a78167156a33da05dc04b00fa4394072801300ba10ec3aa8e5120321db407886011f8e43a42cb87451e863d3430e86790eb23b3434f80bb049d024634f88bb012202ee3af87611c0e3a841378c5a809701f48728ee9031a004c1fa843b230601740ee912d123a3b1426190250b7a05cc2ec8fc721d218740788f4307720abc7a68f0d009619dc05389b3129e060405d850f02ce075c4f48d0709a604d205dc6ef01c222f405d8cd8814f3ee480c401380fa182c02e843b07f216fc009810321ca039458290e723b63e340c685d50bae3f1c8748e7d05d63d3417480a7034e06cc71c80f9094208a449186fd1ac502ee32f8cf2814f1cec8ed85bf01762dcc0df818b030e03f41cb888d0452248c29289b3014e04648f540bb8e762474786804b1366029c08d80bb072e08a409081390bbe25da090c7331d45046e4d9873b0986091c08c89770a061d7c09e4119a0ae197c751875f07d1029e39d8ee511ca029c46e4103839e005c08d40898c6a0e5a009c5bf00ba10ec3aa8e512032114c3b691db0bae3f1c87485ab0e8a2d8c07c8137037e004c00587591d92022207cc7291c7102de0728452814f112413b407d80fa29e2051d17513b901f602e843b0eaa00447b481031602072c834852d0246276c31284d707f20ef41dd83b900fa02dc090407da032040c0e58755097216743b6860f014e1d547b4805d02062c041fc80f1087641a41dc83bb039614b426b84b90c4a276c80c85ab1d62048c8fa87450b4e16742cb876d0a2219e407c8fcb00fa028c4144103a0321d0c3a287410b4e165c3aa876d1ed210ec008918300ba040c15383730dce1b841ff858508a605cc553823307ea036c09580af028e0dd40c681410d8640cc0b489550232261a0b4c9b103ae252a0a9c3c907960ee47e38f9c82071d547b4805d1fc640643a0810306fa276c09789b1148a344450e412f825e2552081c05d1ed2054c1fa90190e8208340818a1d131e26c46888a4482a710ec0a6c003131e10cc518412f92f6037c4b74011803600440048017025d040e4c989b7020626fa051c1dd029a05b203ec75508762b6c03e80a3025d053623584b0829301fc136826b1845051e1098afb207504ee1028452824711443b54121887620a40ee85b922de01ec2be40db86e6036a05bc0b70d3d040e224800081bf112412091c080bb040c0d080df07ee0fcc1f7843b0e4a105415382af00ba2642081c98f01bf037c1bd83f703460fcc1f781a10876114c09187250406105415382af136601762db85470bfe10ec8c1837b0eaa04ec3b690191fa21bb402e813f1f71037e0e081e107ee068c1f983ef034210ec0908a79129e47fc3928165082a124c15385fd0866434441b81030b6a1e7406c8a6311e63b2406f8126824310ec8c1837b0eaa1db480c85970e8a1d0c2a38585054e0abc3ac864f045a048409fc5ff23fe2ccc8be8574827b34246ce81d3190d04ee8758f1d0085049685b840480f701ec23b803f024901ee067807b0cda049209cc9bd0d26289a06dc039054e3e547fc83bd07760ee47ce857f06160c242dc80da826b28542248a3e8263122430684b6825f460c5f140b78b720fcc01c807d0c6204d436d807d1eae02da092c30906260abc36840f382e603cc09240bb802602ea095c03908c1049e4728ead11b9049631b846281e300e41c840a38d9e405c051407b84460c4a03ac1ff031207e459785ed0eda077c7bb87451f4a07240e38b0121aa03c41fb8617214a276c27886330c8e01ec03a8f31024a0df4414412581ba0402091c43b024310cc001411f8b2e1d0c7a8411b855a07da088c935088624ba080c325000502fe1b380be813b17f4080404d813a0132087c47d009501561758054821717fc200410980721902082c005086d03ee2ee84c681df00e41eb40dd8072110206dc4f90cf9035e01c916081a700e418040c987160e22062c15323dd02fe1b78914816310d40014095800a263a038c4f709cd00e601c806f800a29e201cc3f5007101666958e670ad239c2028c2d71ab100e6002898f087e142402c8439000a294401c80510e9e070c21f85fd0872001421091230f3a23cc03789b11d4a40dc50e8071148901be100806e80e330a488186dd0a5629c201cc439000a29440288005007229a2037d2050d3a291406c80ef01e2287414e8a7106c2119422186df067a1fb201cc005113222743a7844d007206340378a1d1d4a03144d8406f817e0f140584039889a1d3c0e1800508423b8c3ce87e900722874752846500e226c201cc43f000a00e41f98359136100e60028899017e0604304874f03861084771809523421e840318445103629142b6874708ba3ddc2ec803914c201bc1f689da8073152401c86630969031686d8fa502e902fe290817303d502de2dc846c8163180c88f4071a40a2912028c43f0a1211340288059800a252a028c00500a2240202ac09f0ea101462fe8439000a014434e920501b22944522874f08521e743d187e90f1a11940908a1d0a6603ec5384051887200144d8854314a210ac0f48a1d0f3a23cc81b892d148a)) (q (ReplayFast.packedGroup 6 0x2312029c021002600d4029801108a229542168ee9031a001402e817b0c86253a02ec4511dd21cec216800500220fc47c6805d057a2fc41ca405388a23ba40c68005002211a439d872b00a610b402ec2bd05da078a029ca2508661ccc6ce403580a6004c010800504ba00442fe803507d6240c52a81c3085a01740348fe702c2059c0c68f75155a3d24781806119fa15d202ec3f1129d00d600985fd00a60084002801100ba01ac04781c3085a03b40348fe702c2059c0c685b70bfe3dd48298f49006a0f2c030810f0aea0a542518dc6811f00440298a5480d7014c481405d84ba0fe4104805d14aa10b4002836f1af50176104800511da10b4582873b1dca3672029c02108d2017412e800508a608240758b11002600442fe8053134a070c216806b011e01a47f381610c4e00142db85ff1eea414c7a4803508ae0f2c0f5806100320492047c00508a60824489406b96222312029c0130bfa0084234805d04ba0014229820901d62c440e0806b085a023c04889351ef6221c444806900a607ac7f3818d0e6a47b2048c42d088a40dc72a87ab0f3e1fac6088423022e04341188c4902da339a047c46911ca01ac009842d004209740028453041203ac222903701221eac0c6879f0fd63fb421181610b8901ae008802108d2017412e800508a60824075801300d603840c685b71eea414c22b888b03d608cc39a813f018901ae0028453041224e202ec05d0042004c00883f516220014035842d011e02e472a80b30176063205cc3f5011e10b40e185fd16220014305825d017202ec0c6855d0b6e3dd48298e7d022201a47f381611e920f2c8cb84a509460a5205dc9131ef6014a05cc8c1088622fa047c42d07ea001412e808f1caa02cc0c691a1017e0242059c005177e182c12e85b71eea414c73e8e1704ca312425281dc81234684456408f888e1114503407f800a114a035cb110c16097403e818d0aba16dc73e89a5038201ac03f8a3703ca1eb47d489391416279c2c383de80ff238c06f88d680d701ac51b407d946e2694035808f127101ae2248a0a80bb0974010805d07f1004e0108011002611441b989911dd206340028b11130622ec4b78955088e169448383f507e225dc39590c312f5004e009899080bb0014104845280270084002825d00222c440098453041203ac1f5898312f6218c43088bb120e25540f5806906de032c22286310466310c4c48a8d02c6465a009c02104ba004400983eb00d625ec4b788bb0482110c02e406b8022260a009c0050c16097424883f90b7e439c2ea8e7d0026260c4bb897b12de109c7ef402180220084225805f80be263a010c011131e00841f583f100d5008653c898f0022008401c805f800610b452840218042263c008804b148a000c480844d003e3ddc3a187410eda1b948fc817300221cac12e83f91bda2944518889914e20f740f5836f0a6626c472791bb031e017c82a80f7069e08d40618513061901ee3b08c5a8043004401083eb07e2263c035c4911206294c0e18a330122253202ec3631c1a20bc3798ad71c5e398c19a8ce480430044010825d14f22874522824100ba2354706405d948a28742218a5080af000c025c433144500c603f8149183209c46aa402186ca0dbc46d401386ca0dbc45840118062004c1b9807d020a004421d8013054e10541b9807d00ba012c03d83eb174e0f941f0835301b2454c02b818d129e16cc035802102ce267c0cf8ebd200901ee02580110876004c153841506e601741fc80db0772063418480af00e701cc4a740578c1615742db8f750a2e015a039c9b303ae2642025c43b00260a9c87490e700f90046009843b054e43a41b9918300fa01745888755052647e47e490e720321db400883f902e61d0c37083ff0256051c5534013802601f4101843b016e004c03e82031d62064c2cc91df00ba2c0421d804b06fa186430e8fc721d2057417680b90a8202340138c248097004c03e820321c9004e0098031887601f41be8072802701f402e80131f92277c0098031009601ec059807d1f9226ca059c07d03823f241f58a35012317f4219821480f7004c03e8fc91205012e009807d1f922642018c07d00260fc47e4894e804306340bd90588027008403e8013041201741fc807b031a012c0f780308097004c03e820900ba0fe403d818d0042012c4c8809100d2059c0cd87971daa197405d89b2812301f4104894e809722bc02588bc80f7114403e860b087616dc2ff8f7520a6054c030807b0aea073c2b0406189d610f2025c1670b66231c0e0819f0f2a23cc093402181ca004c80c87450b2e10ec3aa80110eda01f4104805d07f211440488b330042233c0258061031a17fc0928ff7021501864c98181038206544e8404b9212245448b81e71235008680c859707f21d543b6874501222ccc3a185a70b5603c40088fe32306012c7e28541011a1a7c0308829077208c401080cf10ee032407e80b3112103f642780df1095039602e895f0026114402e87551fc604ba048c7590dda105435784168097460c30a8bb10bae176c7e390e90c0a0ee43ac851f123a0bbc414403192be26cc4f4894e802701f402e843b00260fd487280e51dd20634025803107760f348948fc7082a4094728861b055a0bac17690b9012226cc4a780e19e1202ee3af81d881230234048404b8772) (ReplayFast.packedGroup 6 0x3c87d40e1801e3c9206fc00f01d1037600784ba8183003c7dc408181b6068203bc20b002201dc86386d680ef264410580050022142421a917080430fdc010895f07ea01dc8ff873b031a00448a386d7000a008428489bd085e1ccc3638e9a80ef00844ed40318c724552010c02100221b5c8a3803080430084018c03100ed0086040803100420814008850923f6050c0484081806200841bc825d040a00442848081007a0fd487f87b318e90206008825d07ea08da03cc0791bfe0b24724407985c60b446e94077802204044c740618d262982018c44b004304ec0028a79001e00841fa801103f643cc12e90ff0276030c006801f0eda3ddc35785971f72010c0c680c500221424110873306d6379a010c13b000a0fd453c801f0022142409d820507ea0fc40108031018a08840028a7902ae030c03c825d0eda3ddc0238743105206cc68191b9031a05ac4c74031840a0fd409d802100220014061825d1dd60f3c11286cd20920392010c00f04ba00c4040880500ee04ec06180c1018e1f6c00883f507e20014006850901ba0314792822101be102c010806106a62872018c20507ea04ec061825d0fb600441f88005006201e6007800d04ba3ebc34f85c1010215247f8815100f2038422a81bb0ac6061c50c86810d32199c08a808301cb3ddc53c40e381c637d43568e5a81c7038c16a82e31cd1038e6ff82dd1bc503867ae82510d3e121c27c84f3157500860108afb06ad037e00781b30351036e30190f30afd033e84a8d5b03e23ac2064cdd705c2329a048c0910a71030e0618039000a032433980cf14f20346007800d1a4a029a067c44d01860324047801100720914284844b0266032e008907f001200e469282ba819302e4064844d0186004401c8f47000a032c0d08a79178215f2065c039000a00441128a792032412407540c9889a030c01c8005002213d41e78635017229e4248801f20323b1c75585970192107c1458a9708960a342c5814b1201032602085db039a014c0be40c38186031601c80051461030e0028a7901860014225808f0022142422683270caa02e4225808f0022142464183190516102c15283a51b1d030e05c80c31d8e00e4248844b011e113400885090632102c2838106818700e40028491148902fe00885090896113418c40bb889a0c5205cc01101b9023e00886d6803b113400cc011011d00360068005113100363258217003a003431c821d10fe02e400c84511dd208f439e839e81730044284887f005b10c4001401980221424323821b042e003400c8639215a0e6401686d8816b18c42e540838bb2425a010c3f704a5006e1708dd2801f003c22b86450c92193400d863f0c6e0044369882d000a16dc8ff85ff21822b4c85b8020801f003c00885090d8e191431b86d31ffa05cc22b863f016a1514041820b0d2e039c44740b59ffa2b4c44880110a1200148e68851016a1d7c65f400f801e3ff43228637112200443698ad2805b4414066400f8c6e132432286d11ffa0014324873702e6003c22d845900360044284886f1d3600b415c8e4d05860b3c7388ccd22560342016c637099219143688ffd0c9a00b40798ab8805b00442648ffd000a18dc00791cd005a008205bc15b1b9a0ea45c2402d805a08fa03ec07d22e10086284864500360c446468021057102ce6ed8de70752343a056c4f31e450276712826118a9026617a907a8123024417182e11905024663982e71aad023e284844b0e1501fe3be839880fb081c161831e80eb399469485691cd901ae03582d505c63612035cd4905ba355a033c3410701019663b8c7b05aa31ca030c35f1bbe372c1958dbe80bb32347b0839880af3bac1ea40539e8e0aa2021c60322f900d6907897d04ad00861a183410b51001e00388d08027180c7994011802600d40d091ff0022008422683f300ae263a010c013006a06848ff83f703460fcc1f7825d06fa0044010805300ba29e47d290290d3a007c2a390030a9e038c0c7876d1eee436c37880430e8607ca02eca51148a0e0c4d84053802600d40d091ff131d00d6009803506fa012e105807e806b29e401a80390022017a01ac491131e00d41fc8075002500d60088a45003e3ddc5188a5113621d041ee4013806a004c0d08f7507ee0fcc1f7804b0022014c52340138026277c009804b08d226fa025c03500ba06847ba83f703460fcc1ec804b000a0044392805314aa10941c28e73088a3ba410189b280bb004c4ef803500262c444c9806100ca066402e804b006a0014009844513d2063477484510122233a032c01300c20fd448f4061806a0f64002801307f2082405b405d8022004c4e2404b809601741f7897a80bb00d402581a107ee068c1f983ef000a004439289831dd2080c861895480a716dc2ff90030a8e1574002860b1622007c7bb876d023e05e48e385ef1dae03ec2708fb909c608b483b404b8026257a01ac01300220afc4c7803507e6276a01ac02113b60fbc0d18a4502ca012c0c18897113624045288ded038617f43a78fed1d9e3f9c3ce87a10b06160403380650fd205543f1809d08123c1c1d980990e624182010c94b07ee276a009c013004200d42288ee9031a17dc1b980050022014c1fa83eb00ba2c4452a81c3085a240c056894e80bb17dc03e81c3085a0174056842d0222364a02ec8ad03b2)))) (q (q (ReplayFast.packedGroup 6 0x30ea025c2e30592087c03c826f187d00f6166815280170044005803d00ae06840258451009e019438381430022012c228804f0112001403e806d0d7631d203ec03d00ae00440d0815d031a012c228804f00ca002c7a281010112001407e84fd0dce15442de90250bb243a47bb85a7096e04841dc86c7171222d4076406d807a015c00881a100ca012c228804f06f2151405a818101120014025845102e5019602584510239012e008803d00ae06840ae800b1e8a0404044800501d2002c025403d80160224002803d009640aa02ad201002100f60448011000a11440278ee90342015418881cf0686165c3a2861d0eb2151407e400b8112002c036803d00fa0054032407d801601b401e805581120044002845100aa408a032d105001601b401e80890022001402e40159d8a3e340088005018e00cc01d806507f6068400a403d807a040a005cec50c020224008800500fa40ac16380570f26068428286cd01f23f0c1dc800a80fb18040448011000a11440278ee90c32394409581a10b2e0c447bb810f0d9901b6041854b0c020224008800500fa114402a8e5120463e347628ee90342023400880050202066c03d83b903c601b203ec0830c6618c430080890022001407380f11ca2069403e40f180ae0684008854b1f1a3b14046817d020213b429e80050c26024c24681da81cf020c2a586331d8a3e340448011000a183c1ce81a508a61d543098187010e068400a8064810718040448011000a3c8c30d85910b2e114480c8f770bda020c3bf8675025e0e72044c011000a023c7c686011d8a077c0c781d10416114407384690cda19bc49d9111034207740448f230b2e40647bb85e909fe05b41cd917b01dd02260088089011e13cc1e180150ebe0a540788c4083a3023c0088601000a1864728861b0b2e13cc0e8866f0ede114c095803483bf19ac073c0110062067c07341db896e075e00a807a83a73e34900404d809a3ce20e8cf5b033e1d4c3b441cfa0320044095876e8287050c900406d80da19842dd919e812f023c90084ac804b11442c885d5012e18542258003161a0b24012805514f10726228844d009100b6008802d0345071e1a18f6a838739641708de08217321c63983a718f1040e008810b07e6040a064c62d01920b3c1648c94833b0eb438a8e32832f34b41608d20832719ac87987231e7206720b3c1670a0505ce63a801082cf354417085d0827735c46cb82c91aa504ce267813305a20b8c6e841339c8e0b246fe402b805604ea020c66f0082040a08ec11d0c3904a600880772401013e3b7876d0b2e013a00dc12900360b3c099404b8022012c90041539c963a641648e0482a3332c74c82e11c0904ee6308c5f0592318a099c2c919210436900809080f301e43b34057802216dc2ff818507e6015a080c0110796069c0c281a08113065c7f5401b8036328a005c101020e002c044410998360b2460c405780ae014a07cc1930021038609d801081a30f9407c40cb811a10d406581671261032e47d8c1680f70c8c3af807a80cb032c06880651855034616c82dd1859032e6238c3105aa313a032c2e3188100de01b806505b6194201bc0651af60b846a4400982a20fbc086844d019600e40b9828f0386054c01b80090ce61c8c692810901a2107c0708133069e1bd2099c14b0265029e0628005014d032e06581c3831e171a099c58b1205032e099840d019504ce01c8173089a04ca0bfc28d02fd07060509200827f103c09f41bf8ae21cea059c0b3037706ec69183a71a5906ee1d283be810b02145588d088373384c3878e0e836f2c3c57483a5163505a601c840b02d106c66e48d0b075237020d7cb0f162e0b5c55741ab81823dda079c0f3002106a617b8e7105a632d2050c2bf0141033615f80cc804f0afc01341a7857e3c120d2c2bf071d067e15f8f26833b0afc79d4031857e00c20cdc2bf2225019e15f806680af0afc02b4053857e014a02ec2bf00b90046008850880e30afc0384087857e021a0cbc2bf18ad024e15f8092832b0afc4ce404d857e01320c9c2bf0ca5063e15f81fa83170afc8c04189857e40520c3c2bf0c3d061615f85c283070afc0d24181857e142a0bfc2bf0449035615f80d482fb0afc1c940d3857e034a0bbc2bf221505d615f90c082e70afc12240ab857e02aa0b6c2bf054105a615f820e81530afc0544165857e0ad20b1c2bf1cf1057615f921282af0afc7d84155857e3eba0a9c2bf20fd054615f83d082930afc89e4147857e3d1a0a0c2bf0a2904fe15f86bc827b0afc853413b857e3d6209bc2bf17d104d615f8ee0825f0afc5fe412b857e4422093c2bf1651049615f8a9682470afc8274121857e2c9a08dc2bf21fd046615f8b0a822f0afc7a04111857e3d92087c2bf1dd5043615f8ef682170afc11f4107857e08e2081c2bf0475040615f823681fb0afc1c040fb857e1b5a070c2bf0571028680a80d7053e180c05040cd81260334070809f083503de01280f705860b0459d40f7973a0b2459a40f387e606840d182bf0b8600b2078c36d119d01b6451891900da24da013c69f1d8a094200ac027002903a60c6805981d2016416d82dd01db3314666856918dd03ae28185d1059e35bc67c85691aed016602c82e716fd03a65bb833705be34d474485691d35029e4c781651299003e00780a681cf) (q (ReplayFast.packedGroup 6 0x43cc4c7804301c20274028405b8072007c7bb87430b2e124422580590c1e003c06284ad00b605b40c38b630e7602da02dc0390042030c876911080b3003c01c801f08963ddc05c85970e8603440af85db039a016401081451e6e43cc2564059801e00e400f844d0896183c0e0870a80af003c010809680a3065c68c4045811e01140d0404b9f0602e201ec0391f82064a007c0110896003c4f6808f007a027c54984e909f613e4059813f17fe014402580010af1012e007808f007a13a427d89ed013e04fc05980511f8217bc01c8845018a012c22681b680a3023c27484fb17fe13e401c88451f2e0164025c0c1031100f60078039018a113401e813500960a7c059873b013a167c028810a8097003c01c803d026a11340d7800f011e180c2ae803d00b627b435a800509ca02ac0008f970b2e039201ec44d001e016c01e83f707de06840b4805d00ae012a02ec00f011e00e400480452351016e20780b880af06dc062404b8d6a023c3018bf50096157422689ed018a001427285790b3216bc0fa898f136243444a6404b8072003400f81aa807b00f400289da807b02e401e800e808f03141108d49018a08841b489030042029c67a403d881600e408d86b5018a001488c802f0112011c01f400f817200f40078009017500f600780090072349439d840f013e02642268001007a1344900858f08e6165c1529019014d00f601c80c30c0600f408f8f76807b008405382a4801f102c01e800f014a049405d844d009604b41d7404b818a0624042400f807a02ec01e840b018a015c04f800f081e103401c803b0222035c0c48021045e05ec3018577089a012c0a784b30bd63b72025c2970115003e226805b007a0c54206840f007a012c35d8039001a001404f811101ae29e4307800f00e219da02dc03d081601660628057889a021201ec0110072024c02b8059024a00f202cc01100723a8c061809d008a04f201ec44d089600e4008817f00b2034c01e405980ae00e40088147034215fc30180c280af11342258039002205fc207840d0316026c0d0803d009604940a5814f051612cc2c980528097001401f403d80220014178803d0b16049401fcec714f100f60028900805f19ac01e401b8036002c51a401b802210c400d8ee90096006c774873b000a006c017808f0c02186c2758f8d1dd206b2017c00500360044048801b1dd200ac02b81a1007e00ba02bc01b060500fe002800b00ee3b147c6808d03ad00be00581288057023c27986010c35006e008803f030a0824101802f001601dc0028f7500b2015c047818f033e00f4762805b09d6032402480db0dfa08bc0bc801b01fe14641ad8657086a00ac19688de80af00fc2db85ff00220614002800b00ee114402b4059807e08240058077002205b4036920080af017486c902a809700bc0258010807f00bc008803f00970684083403f88a2002c03b8011000a00fc02e902b002a480201fc02f00220014047803f09e600f4024403f8022001401f819d0342009a01fc011007b1ad47ad402f802200f40c2802f0342062a017c00b007a19bc0088077007e012c900802e8097002c01e86730cde19a40088147030a18cc3188fe50dd23a8c07a818c807f00f40088185007e06840cd403f802200f40c2818d000a19cc337814708a2016201ec03d011e19ac49d8f8d00ae444201ec03d0cce1994565803f0406082402580af00cb06340058072809701e401fc005007a002c03b8011021a180403a403d8c66002c008807701ba4804318803f00ca1ba406582091d8a021c0b68f370ce2001401e845101c500f600887170dfa1c242978e6b007a3a7c6a08e0518b21a4424b804b07560ddc4dd40dd819601e60028078807f032c0028677007e01e6228902a807f002c03b8011000a00fc900805d1db613b4099871500f1032e318800b00ee004418186770196480427b84ed0c35032e0088005080e0014188902b001600440e386fd0e12054203acee9204a120202bc0050cd6023c331866d0c0224ec7c6807508a2186c008805708a219b4335817b02ce063203ac08f1f1a002c03b800507de3b14008817b031a01d41cf83e1232e277a03ac139019601d41b688b281ab048c06e40c79eaa104c79c40a98bda17842f385db082202a2009c17900260a7a059c40b02c5022605980890362099c0634089837609b412f80d48107020c04440e182d6063206acd1b1c2a0ea471440c79c0634541d48dea818300840bd40b580423cda04ec0c50e660632029c60300a5024e147815481130ec47fd408385ae0b041d88c6880030f3469280e100020044226844b00120c52000c083079a3cdc000816d002100061e68083007646b479b8d2501c21cec2b9855d1fa21f0c0b0801102320354226844b032202e405780e1018a0014210872f0632265420784b3075e3b643a58fc30002263c52281d50f421f8c1da83db03721c6c6b04083879a1cec2b98fd10f8634940df800d036605bc0b880b901c20224008844b0105022600280c300420fdc0e281312331020e01083f107ee06240498123056209641a9407d8d621d6a036cf3707f501967628fe50a7a3dd4822405789e603ea027c1c3195d008e7638f770d5e0302003c007004623e40348940807b054c01e82d105c6375a011c0070bc6008a025c2e300960cfc04e826f04c6) (ReplayFast.packedGroup 5 0x2c1018029920626444d98029129d001e0228007000a0fd41dc90ef009e00b63aa8a78800f006c023400580a6001c0088075021e00140208055008a00b40254055802200140ba818d028201c2029c007002201d4087908100a605d40ae81a7031a174403182e70ebe36f2029c02d008a01d484080530022012402f806709fa12541d7405380ea001c008810f00a600b41dc801a80a701b4282860100a60112003c2f1002201d40cd83f5002201d40ca867303361afc1dc804b008a001c02a8ec5011a01e2016c3b9008d008e3aa8022804300844c74001800200b203dc001033901e6000807a806f000401b4075800203ca039c00101ed01c600080ea80df0004066406d800203e2031c0010a05017e000849280bb0004815405b8002283202cc0012261015e000908c80a700047e340518002106a027c0010831012e000841480930004229404780020532022c00100bd010e000813a807b000402484f3073900ee58a82c9161d00d60008034807302a40634021800202c200fc001222e000402782d505b6323a00ec001141a03dc0bb40198002002c02f4007800e074c0084007802248040058ec5000d004e00083a0801f0004048400d87ea0fc41cb4009800201fa001c0010005001663a800180de112c0008011001200e400680130072112c00080110012030c0078005017240642cb80530139004e01c80010022030c3ed80b9034240642cb8052801b046c0228136800b0bdc0d482c505550006226800f0022112c18c808f089a000401c8095001a00140cc804b0032444427984fb09d223d445380cf0171001604780050842003400e84f909f6004c0c681d91361004e0628001000a15e42d780bc801b112c008844d0002007c002894d07ee011c4ed4001889a0144008804300720014225808f00ae006401d80d709f20034268817900260fdc1f881b5000200f44ed80a314310036028808f003213cc057844b001a0584021801f029e036401080050842263c4d8894d03aa1ea4802405780a2023c2258011001e1c2c0ac85ed0bc200e405a80a0801b11340068019801e0062006c0110072003401d844d01be0352028c00f017d010e02181b3003a02bc031801f018a00142108056803b003c00e40438896003c008844d00a21134008800f06321134008800f0e1600e4021873b0c06018c00f80c5000a108405784f92146015e4a68fdd131d010e22580110086007c04e8059014e06f42bd805680b3112c008800f018a056c047860311ea020c1424051811e0c62021c44d001e004422583c0803f00442258059001e00e400680c5000a007c05c8f770b2e1d0c02d808f0046))) (q (q (ReplayFast.packedGroup 3 0x22006c01b07e6004407e8048801303f40354007803a01140168011000a001c0478019003a00ac0b6818f008a004c025800d004a13cc0218003007613e427d803102ee01bc4808009006603f40848113006a4064763802302920d244ed811500c2335a01ac9db00d22532015c005006a004200ec019000a001c008802b006900660028007011e00440c78451039201cc02d801d008a006403e82030099007600880050392001c228816d011e13ec057803d031e012c006804100a2007487781cb07f60192020c05b00e617b40ab807a8013023c1f98080800f00140048010800b01d4008810f000e05d40028209031a) (ReplayFast.packedGroup 2 0x60018ee9031a006c1fa800b000e0044000802900222d9c0b281048003000c774818d00360fd40058001000e00441598049022e425401440038002001c008804505620124093803e800300040038005002200dc00780fd0306063c01783f303460fbc00b839700ad0006002800d0022001c00080031526)) (q (ReplayFast.packedGroup 1 0x6c001809f240206242688015015a164401c802f01dd000e00580010406006c1f9820908a20014008805d011e009c02c8715003e13ac82980290319) (ReplayFast.packedGroup 0 0xc000800b00ed0006000800380420042000c00108a2001c00280110c16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24557 : (runProg 6 (evenMask 217) (s24557,get4 s24557 0) p24557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [15, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h78 h92 h95 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have good : Claims4 f s24557 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z811 96),(R (R (R Z5507 u60 60) u63 63) u124 124),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1471,Z6694,Z1471,Z1471⟩,⟨(R u109 Z2357 109),Z7480,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z185,(R (R Z4460 u60 60) u124 124),Z185,Z185⟩,⟨(R u92 Z1023 92),Z5962,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1782,(R Z6927 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2603 113),(R Z7771 u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z349,(R (R (R Z4895 u48 48) u60 60) u124 124),Z349,Z349⟩,⟨Z1138,Z6216,Z1138,Z1138⟩,⟨Z1992,(R (R Z7180 u16 16) u95 95),Z1992,Z1992⟩,(R u56 Z2847 56)⟩,⟨⟨(R u43 Z519 43),(R (R Z5143 u48 48) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1250 u120 120),Z6406,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u43 Z2210 43),(R Z7337 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,(R (R Z5595 u60 60) u124 124),Z894,Z894⟩,⟨Z1519,(R (R Z6771 u16 16) u95 95),Z1519,Z1519⟩,⟨(R u49 Z2492 49),Z7537,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4739,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1064,Z6010,Z1064,Z1064⟩,⟨Z1869,Z6962,Z1869,Z1869⟩,⟨(R (R Z2680 u120 120) u124 124),Z7844,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4951 u63 63),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1154,(R (R Z6261 u16 16) u95 95),Z1154,Z1154⟩,⟨Z2046,Z7225,Z2046,Z2046⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z589 u28 28),(R (R Z5255 u60 60) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1313,(R Z6464 u95 95),Z1313,Z1313⟩,⟨(R u107 Z2235 107),(R (R Z7371 u16 16) u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R (R Z5690 u60 60) u124 124),Z941,Z941⟩,⟨(R (R Z1570 u78 78) u126 126),Z6820,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2514 113),Z7601,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z4772,Z277,Z277⟩,⟨Z1096,Z6110,Z1096,Z1096⟩,⟨(R u109 Z1918 109),Z7006,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2731⟩,⟨⟨Z394,(R Z5028 u63 63),Z394,Z394⟩,⟨Z1177,(R Z6320 u95 95),Z1177,Z1177⟩,⟨Z2080,Z7287,Z2080,Z2080⟩,Z2999⟩,⟨⟨(R u45 Z622 45),(R Z5362 u63 63),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1342,(R Z6572 u95 95),Z1342,Z1342⟩,⟨(R u107 Z2277 107),Z7400,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3500⟩⟩,⟨⟨⟨Z139,(R (R (R Z4178 u60 60) u78 78) u124 124),Z139,Z139⟩,⟨Z992,(R (R (R Z5808 u48 48) u60 60) u124 124),Z992,Z992⟩,⟨Z1754,Z6888,Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z7658,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z320,(R (R Z4835 u60 60) u124 124),Z320,Z320⟩,⟨Z1112,Z6158,Z1112,Z1112⟩,⟨Z1972,Z7098,Z1972,Z1972⟩,Z2828⟩,⟨⟨Z459,(R (R Z5087 u63 63) u78 78),Z459,Z459⟩,⟨(R u56 Z1205 56),Z6366,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7314 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨Z724,(R (R Z5428 u60 60) u124 124),Z724,Z724⟩,⟨(R u92 Z1388 92),(R Z6622 u95 95),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2321 109),Z7428,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z822 96),(R Z5531 u63 63),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1491,Z6717,Z1491,Z1491⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7492,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z190,(R (R Z4504 u60 60) u124 124),Z190,Z190⟩,⟨Z1027,Z5972,Z1027,Z1027⟩,⟨(R u107 Z1819 107),Z6933,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z7778,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z4921,Z353,Z353⟩,⟨Z1142,Z6226,Z1142,Z1142⟩,⟨Z1996,(R Z7186 u16 16),Z1996,Z1996⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1276,(R Z6420 u95 95),Z1276,Z1276⟩,⟨(R u43 Z2214 43),(R Z7341 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,Z5626,Z908,Z908⟩,⟨Z1527,Z6779,Z1527,Z1527⟩,⟨(R u49 Z2499 49),Z7559,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4745,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1071,Z6018,Z1071,Z1071⟩,⟨Z1880,Z6969,Z1880,Z1880⟩,(R u49 Z2694 49)⟩,⟨⟨Z381,Z4966,Z381,Z381⟩,⟨Z1158,(R Z6280 u16 16),Z1158,Z1158⟩,⟨Z2050,Z7233,Z2050,Z2050⟩,(R u113 Z2934 113)⟩,⟨⟨Z596,(R (R Z5289 u60 60) u124 124),Z596,Z596⟩,⟨Z1317,Z6484,Z1317,Z1317⟩,⟨(R u107 Z2239 107),(R (R Z7375 u16 16) u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3460⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z967,(R (R Z5722 u60 60) u124 124),Z967,Z967⟩,⟨Z1589,(R Z6848 u95 95),Z1589,Z1589⟩,⟨(R u113 Z2518 113),Z7623,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z4785,Z289,Z289⟩,⟨Z1100,Z6118,Z1100,Z1100⟩,⟨Z1943,Z7027,Z1943,Z1943⟩,(R u56 Z2750 56)⟩,⟨⟨Z398,(R (R Z5044 u60 60) u124 124),Z398,Z398⟩,⟨Z1184,Z6332,Z1184,Z1184⟩,⟨Z2088,(R Z7295 u16 16),Z2088,Z2088⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z659 109),(R (R Z5387 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1347 92),Z6586,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2301 45),Z7409,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3519⟩⟩,⟨⟨⟨Z158,Z4206,Z158,Z158⟩,⟨Z999,(R (R (R Z5829 u48 48) u60 60) u124 124),Z999,Z999⟩,⟨Z1769,Z6904,Z1769,Z1769⟩,⟨(R u113 Z2552 113),Z7678,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,Z4850,Z331,Z331⟩,⟨Z1122,(R Z6172 u16 16),Z1122,Z1122⟩,⟨Z1979,Z7138,Z1979,Z1979⟩,(R Z2834 u120 120)⟩,⟨⟨Z475,(R (R (R Z5099 u60 60) u78 78) u124 124),Z475,Z475⟩,⟨Z1213,Z6374,Z1213,Z1213⟩,⟨Z2175,(R Z7321 u16 16),Z2175,Z2175⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z5461 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1412 u95 95),Z6640,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2325 109),Z7435,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5556 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,(R Z6732 u16 16),Z1509,Z1509⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7507,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z194,(R (R Z4640 u60 60) u124 124),Z194,Z194⟩,⟨Z1031,Z5980,Z1031,Z1031⟩,⟨Z1844,Z6941,Z1844,Z1844⟩,⟨Z2626,Z7785,Z2626,Z2626⟩⟩,⟨⟨Z359,(R Z4932 u48 48),Z359,Z359⟩,⟨Z1146,(R Z6240 u16 16),Z1146,Z1146⟩,⟨Z2020,Z7191,Z2020,Z2020⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨(R u107 Z554 107),(R (R (R (R Z5191 u60 60) u63 63) u78 78) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1286,Z6432,Z1286,Z1286⟩,⟨(R u107 Z2226 107),(R Z7351 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R (R (R Z5644 u48 48) u60 60) u124 124),Z926,Z926⟩,⟨(R u62 Z1537 62),Z6789,(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u113 Z2506 113),Z7572,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,(R Z4754 u78 78),Z261,Z261⟩,⟨Z1082,Z6048,Z1082,Z1082⟩,⟨Z1884,Z6977,Z1884,Z1884⟩,(R u113 Z2712 113)⟩,⟨⟨Z385,(R (R Z4988 u60 60) u124 124),Z385,Z385⟩,⟨Z1162,Z6298,Z1162,Z1162⟩,⟨Z2056,(R Z7240 u95 95),Z2056,Z2056⟩,(R u62 Z2964 62)⟩,⟨⟨(R u92 Z603 92),(R (R (R Z5304 u48 48) u60 60) u124 124),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1327,(R Z6504 u95 95),Z1327,Z1327⟩,⟨(R u43 Z2244 43),(R Z7384 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4040 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z981,(R (R (R Z5744 u48 48) u60 60) u124 124),Z981,Z981⟩,⟨(R u96 (R u92 Z1668 92) 96),Z6853,(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨Z2522,Z7639,Z2522,Z2522⟩⟩,⟨⟨Z296,(R Z4798 u63 63),Z296,Z296⟩,⟨Z1104,Z6134,Z1104,Z1104⟩,⟨Z1959,(R Z7056 u16 16),Z1959,Z1959⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z405,(R Z5062 u78 78),Z405,Z405⟩,⟨Z1193,Z6340,Z1193,Z1193⟩,⟨(R Z2098 u120 120),(R Z7300 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z665 u78 78),(R (R Z5394 u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1351,Z6594,Z1351,Z1351⟩,⟨(R u45 Z2312 45),Z7417,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3540⟩⟩,⟨⟨⟨Z162,Z4370,Z162,Z162⟩,⟨Z1008,(R (R (R Z5844 u48 48) u60 60) u124 124),Z1008,Z1008⟩,⟨Z1774,Z6915,Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z7683,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z335,Z4868,Z335,Z335⟩,⟨Z1127,Z6182,Z1127,Z1127⟩,⟨Z1984,Z7142,Z1984,Z1984⟩,(R Z2838 u120 120)⟩,⟨⟨Z500,(R (R Z5114 u63 63) u78 78),Z500,Z500⟩,⟨(R Z1222 u32 32),Z6386,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2197,(R Z7326 u16 16),Z2197,Z2197⟩,(R Z3263 u95 95)⟩,⟨⟨Z761,Z5481,Z761,Z761⟩,⟨(R u96 (R u92 Z1445 92) 96),Z6664,(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨Z2329,(R Z7453 u95 95),Z2329,Z2329⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5571 u63 63),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1515 u95 95),(R Z6764 u16 16),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R Z2484 u128 128),Z7533,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4698 u48 48) u60 60) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1038,Z5994,Z1038,Z1038⟩,⟨Z1856,Z6947,Z1856,Z1856⟩,⟨(R (R Z2676 u120 120) u124 124),Z7791,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z366,Z4941,Z366,Z366⟩,⟨Z1150,(R Z6250 u16 16),Z1150,Z1150⟩,⟨Z2038,Z7200,Z2038,Z2038⟩,(R u56 Z2859 56)⟩,⟨⟨Z565,(R (R Z5219 u60 60) u124 124),Z565,Z565⟩,⟨Z1305,Z6442,Z1305,Z1305⟩,⟨(R u107 Z2230 107),(R Z7365 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z931,(R (R Z5677 u60 60) u124 124),Z931,Z931⟩,⟨(R u96 Z1546 96),Z6801,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2510 113),Z7584,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z268,(R Z4761 u78 78),Z268,Z268⟩,⟨Z1091,Z6084,Z1091,Z1091⟩,⟨Z1888,Z7002,Z1888,Z1888⟩,(R u113 Z2719 113)⟩,⟨⟨Z390,(R (R Z5009 u60 60) u124 124),Z390,Z390⟩,⟨Z1166,Z6306,Z1166,Z1166⟩,⟨(R u56 Z2068 56),(R Z7270 u95 95),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z609,(R Z5339 u63 63),Z609,Z609⟩,⟨(R u92 Z1335 92),Z6518,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2270 107),(R Z7390 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4102 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z986,(R (R Z5793 u60 60) u124 124),Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6878,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z7654,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z4819,Z300,Z300⟩,⟨Z1108,Z6150,Z1108,Z1108⟩,⟨Z1966,(R Z7065 u16 16),Z1966,Z1966⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z437 65),(R Z5077 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1199 u95 95),Z6352,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7305 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z694 u16 16),(R Z5407 u63 63),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1360,(R Z6614 u95 95),Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z7421,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3550⟩⟩,⟨⟨⟨Z176,Z4422,Z176,Z176⟩,⟨Z1019,(R (R (R (R Z5867 u48 48) u60 60) u63 63) u124 124),Z1019,Z1019⟩,⟨Z1778,(R Z6921 u16 16),Z1778,Z1778⟩,⟨Z2575,Z7701,Z2575,Z2575⟩⟩,⟨⟨Z344,(R Z4875 u63 63),Z344,Z344⟩,⟨Z1131,(R Z6202 u95 95),Z1131,Z1131⟩,⟨Z1988,(R Z7175 u16 16),Z1988,Z1988⟩,(R u56 Z2843 56)⟩,⟨⟨(R Z507 u78 78),(R Z5127 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u96 Z1235 96),Z6394,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2203,(R Z7332 u16 16),Z2203,Z2203⟩,Z3324⟩,⟨⟨(R Z775 u95 95),(R Z5487 u63 63),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R (R u92 Z1463 92) u124 124),Z6682,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7458,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z813 96),Z5515,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1477,Z6696,Z1477,Z1477⟩,⟨(R u109 Z2360 109),Z7481,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z186,Z4490,Z186,Z186⟩,⟨(R u92 Z1024 92),Z5964,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u43 Z1789 43),(R Z6928 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R Z7772 u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z350,(R (R (R Z4902 u60 60) u63 63) u124 124),Z350,Z350⟩,⟨Z1139,Z6218,Z1139,Z1139⟩,⟨Z1993,(R Z7182 u16 16),Z1993,Z1993⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1254,Z6414,Z1254,Z1254⟩,⟨(R u43 Z2211 43),(R Z7338 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,(R Z5603 u48 48),Z904,Z904⟩,⟨Z1524,(R Z6774 u16 16),Z1524,Z1524⟩,⟨(R u49 Z2493 49),(R Z7544 u95 95),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4740,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1065,Z6012,Z1065,Z1065⟩,⟨Z1875,Z6966,Z1875,Z1875⟩,⟨Z2681,Z7846,Z2681,Z2681⟩⟩,⟨⟨(R Z378 u16 16),Z4957,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1155,(R (R Z6262 u16 16) u95 95),Z1155,Z1155⟩,⟨Z2047,Z7227,Z2047,Z2047⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5262,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1314,Z6476,Z1314,Z1314⟩,⟨(R u107 Z2236 107),(R (R Z7372 u16 16) u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R (R Z5695 u60 60) u124 124),Z958,Z958⟩,⟨Z1583,(R Z6821 u95 95),Z1583,Z1583⟩,⟨(R u113 Z2515 113),Z7602,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z4773,Z283,Z283⟩,⟨Z1097,Z6112,Z1097,Z1097⟩,⟨(R u109 Z1925 109),Z7007,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2734⟩,⟨⟨Z395,(R (R Z5033 u60 60) u124 124),Z395,Z395⟩,⟨Z1178,Z6322,Z1178,Z1178⟩,⟨Z2082,Z7288,Z2082,Z2082⟩,(R u107 Z3037 107)⟩,⟨⟨(R u45 Z628 45),Z5364,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1344 92),Z6574,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2294 u124 124),Z7402,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3501⟩⟩,⟨⟨⟨Z141,(R (R (R Z4180 u60 60) u78 78) u124 124),Z141,Z141⟩,⟨Z993,(R (R (R Z5815 u60 60) u63 63) u124 124),Z993,Z993⟩,⟨Z1755,Z6892,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z7664 u95 95),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z4838,Z328,Z328⟩,⟨Z1113,Z6160,Z1113,Z1113⟩,⟨Z1973,Z7109,Z1973,Z1973⟩,Z2830⟩,⟨⟨Z460,(R Z5091 u78 78),Z460,Z460⟩,⟨Z1207,Z6368,Z1207,Z1207⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7315 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u62 Z3176 62)⟩,⟨⟨(R Z746 u16 16),(R (R Z5440 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1389 92),(R Z6624 u95 95),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2322 109),Z7429,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z823 96),(R (R Z5539 u60 60) u124 124),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1497,Z6719,Z1497,Z1497⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7503,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z191,(R (R Z4542 u60 60) u124 124),Z191,Z191⟩,⟨Z1028,Z5974,Z1028,Z1028⟩,⟨(R u107 Z1828 107),Z6934,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z7782,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z4923,Z354,Z354⟩,⟨Z1143,Z6228,Z1143,Z1143⟩,⟨Z2006,Z7188,Z2006,Z2006⟩,(R u56 Z2852 56)⟩,⟨⟨(R u107 Z547 107),(R (R Z5177 u63 63) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1278,Z6422,Z1278,Z1278⟩,⟨(R u43 Z2216 43),(R Z7344 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z920,(R (R Z5629 u60 60) u124 124),Z920,Z920⟩,⟨(R u62 Z1528 62),Z6781,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2500 49),Z7567,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4746 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1072,Z6022,Z1072,Z1072⟩,⟨Z1881,Z6973,Z1881,Z1881⟩,(R u49 Z2699 49)⟩,⟨⟨Z382,Z4967,Z382,Z382⟩,⟨Z1159,(R Z6287 u16 16),Z1159,Z1159⟩,⟨(R u56 Z2052 56),Z7234,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u92 Z597 92),(R (R Z5295 u60 60) u124 124),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1324,Z6488,Z1324,Z1324⟩,⟨(R u107 Z2240 107),(R Z7378 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3984,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z969,(R (R Z5729 u60 60) u124 124),Z969,Z969⟩,⟨(R u96 (R u92 Z1662 92) 96),Z6850,(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u113 Z2519 113),Z7627,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z4788,Z292,Z292⟩,⟨Z1101,Z6120,Z1101,Z1101⟩,⟨Z1949,Z7031,Z1949,Z1949⟩,(R u62 Z2754 62)⟩,⟨⟨Z400,(R (R (R Z5048 u48 48) u60 60) u124 124),Z400,Z400⟩,⟨Z1186,Z6334,Z1186,Z1186⟩,⟨Z2090,(R Z7296 u16 16),Z2090,Z2090⟩,(R Z3047 u124 124)⟩,⟨⟨(R u109 Z660 109),(R Z5389 u63 63),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1348 92),Z6588,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2306 45),Z7411,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3521⟩⟩,⟨⟨⟨Z159,(R Z4234 u48 48),Z159,Z159⟩,⟨Z1001,(R (R (R Z5836 u60 60) u63 63) u124 124),Z1001,Z1001⟩,⟨Z1770,Z6905,Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z7679,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,Z4851,Z332,Z332⟩,⟨Z1124,Z6174,Z1124,Z1124⟩,⟨Z1981,Z7139,Z1981,Z1981⟩,(R Z2835 u120 120)⟩,⟨⟨Z478,(R (R Z5101 u63 63) u78 78),Z478,Z478⟩,⟨(R u56 Z1214 56),Z6378,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2176,(R Z7323 u16 16),Z2176,Z2176⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z750,(R Z5463 u63 63),Z750,Z750⟩,⟨(R u96 (R u92 Z1440 92) 96),Z6642,(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨(R u109 Z2326 109),Z7439,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5561 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,Z6739,Z1510,Z1510⟩,⟨Z2479,Z7508,Z2479,Z2479⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4664 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1032 92),Z5984,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1849,Z6942,Z1849,Z1849⟩,⟨(R u56 Z2647 56),Z7787,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z360,(R (R Z4934 u60 60) u124 124),Z360,Z360⟩,⟨Z1147,(R Z6242 u16 16),Z1147,Z1147⟩,⟨Z2021,Z7193,Z2021,Z2021⟩,(R u56 Z2856 56)⟩,⟨⟨(R u107 Z556 107),(R (R Z5205 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1301,Z6434,Z1301,Z1301⟩,⟨(R u107 Z2227 107),(R (R Z7362 u16 16) u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,(R (R Z5646 u48 48) u63 63),Z927,Z927⟩,⟨(R u62 Z1538 62),Z6790,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u113 Z2507 113),Z7573,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,(R Z4755 u78 78),Z262,Z262⟩,⟨Z1083,Z6050,Z1083,Z1083⟩,⟨Z1885,Z6978,Z1885,Z1885⟩,(R u113 Z2713 113)⟩,⟨⟨Z386,(R Z4997 u48 48),Z386,Z386⟩,⟨Z1163,Z6300,Z1163,Z1163⟩,⟨(R u56 Z2059 56),Z7246,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u62 Z2965 62)⟩,⟨⟨(R u92 Z605 92),(R (R (R Z5311 u60 60) u63 63) u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1328 u28 28),Z6506,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2246 43),(R Z7385 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4054,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z983,(R (R Z5746 u48 48) u63 63),Z983,Z983⟩,⟨(R (R u96 (R Z1675 u95 95) 96) u128 128),Z6854,(R (R u96 (R Z1675 u95 95) 96) u128 128),(R (R u96 (R Z1675 u95 95) 96) u128 128)⟩,⟨(R u49 Z2524 49),Z7641,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4805,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1105,Z6136,Z1105,Z1105⟩,⟨Z1962,(R Z7059 u16 16),Z1962,Z1962⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u1 Z414 1),(R (R Z5068 u48 48) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1195 u95 95),Z6342,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z2099 u120 120),(R Z7301 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3145 109)⟩,⟨⟨Z688,(R Z5402 u63 63),Z688,Z688⟩,⟨Z1352,Z6596,Z1352,Z1352⟩,⟨(R u109 Z2313 109),Z7418,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3545⟩⟩,⟨⟨⟨Z164,Z4374,Z164,Z164⟩,⟨Z1016,(R (R (R Z5851 u60 60) u63 63) u124 124),Z1016,Z1016⟩,⟨Z1775,(R Z6917 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2557 113),(R Z7697 u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z336,Z4869,Z336,Z336⟩,⟨Z1128,Z6188,Z1128,Z1128⟩,⟨Z1985,Z7163,Z1985,Z1985⟩,Z2839⟩,⟨⟨Z501,(R Z5116 u78 78),Z501,Z501⟩,⟨(R u96 Z1229 96),Z6388,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2200,(R Z7328 u16 16),Z2200,Z2200⟩,Z3317⟩,⟨⟨Z772,Z5482,Z772,Z772⟩,⟨(R u96 (R u92 Z1450 92) 96),Z6674,(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u45 Z2334 45),Z7455,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5574 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1516 u95 95),(R Z6766 u16 16),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R Z2485 u128 128),Z7534,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4699 u48 48) u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,Z5996,Z1042,Z1042⟩,⟨Z1858,Z6950,Z1858,Z1858⟩,⟨(R Z2677 u120 120),Z7792,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z369,Z4944,Z369,Z369⟩,⟨Z1151,(R Z6252 u16 16),Z1151,Z1151⟩,⟨Z2041,Z7210,Z2041,Z2041⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5232 u60 60) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1306,Z6452,Z1306,Z1306⟩,⟨(R u107 Z2232 107),(R Z7366 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,(R Z5682 u48 48),Z932,Z932⟩,⟨(R u96 Z1547 96),Z6802,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2511 113),(R Z7597 u95 95),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z270,(R (R (R Z4765 u60 60) u78 78) u124 124),Z270,Z270⟩,⟨Z1093,Z6088,Z1093,Z1093⟩,⟨Z1889,Z7003,Z1889,Z1889⟩,(R u113 Z2720 113)⟩,⟨⟨Z391,Z5022,Z391,Z391⟩,⟨Z1168,Z6314,Z1168,Z1168⟩,⟨Z2076,Z7276,Z2076,Z2076⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u92 Z610 92),Z5343,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1336 92),Z6522,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2272 107),(R Z7392 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4112 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,(R (R Z5799 u60 60) u124 124),Z988,Z988⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6879,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z7655,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,(R Z4821 u48 48),Z308,Z308⟩,⟨Z1109,Z6152,Z1109,Z1109⟩,⟨Z1967,Z7073,Z1967,Z1967⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z5080 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1200 u95 95),Z6356,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5409 u48 48) u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1371,(R Z6616 u95 95),Z1371,Z1371⟩,⟨(R u109 Z2317 109),Z7423,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3553⟩⟩,⟨⟨⟨Z178,Z4446,Z178,Z178⟩,⟨(R u92 Z1020 92),Z5956,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1779,(R Z6923 u16 16),Z1779,Z1779⟩,⟨(R u49 Z2579 49),Z7703,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z346,Z4876,Z346,Z346⟩,⟨Z1133,(R Z6204 u95 95),Z1133,Z1133⟩,⟨Z1989,(R Z7176 u16 16),Z1989,Z1989⟩,(R u56 Z2844 56)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5135 u60 60) u78 78) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u96 Z1238 96),Z6396,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,(R Z7334 u16 16),Z2204,Z2204⟩,Z3325⟩,⟨⟨(R Z776 u95 95),(R (R Z5491 u60 60) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1466,Z6684,Z1466,Z1466⟩,⟨(R u45 Z2338 45),Z7459,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z820 96),(R (R Z5518 u60 60) u124 124),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1489,Z6702,Z1489,Z1489⟩,⟨(R (R Z2381 u78 78) u126 126),Z7483,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z188,(R Z4494 u48 48),Z188,Z188⟩,⟨Z1025,(R Z5968 u16 16),Z1025,Z1025⟩,⟨(R u107 Z1815 107),(R Z6929 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R Z7773 u95 95),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z351,(R (R Z4916 u48 48) u78 78),Z351,Z351⟩,⟨Z1140,Z6220,Z1140,Z1140⟩,⟨Z1994,(R Z7183 u16 16),Z1994,Z1994⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1255,Z6416,Z1255,Z1255⟩,⟨(R u43 Z2212 43),(R Z7339 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z905,(R (R Z5605 u60 60) u124 124),Z905,Z905⟩,⟨Z1525,(R Z6775 u16 16),Z1525,Z1525⟩,⟨(R u49 Z2495 49),Z7557,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4742,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1067,Z6014,Z1067,Z1067⟩,⟨Z1876,Z6967,Z1876,Z1876⟩,⟨(R u49 Z2682 49),Z7849,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4958,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1156,(R Z6274 u16 16),Z1156,Z1156⟩,⟨Z2048,Z7229,Z2048,Z2048⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5265 u60 60) u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1315,Z6478,Z1315,Z1315⟩,⟨(R u107 Z2237 107),(R (R Z7373 u16 16) u95 95),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,(R (R (R Z5699 u48 48) u60 60) u124 124),Z959,Z959⟩,⟨Z1584,Z6824,Z1584,Z1584⟩,⟨(R u113 Z2516 113),(R Z7608 u95 95),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,(R (R Z4781 u60 60) u124 124),Z285,Z285⟩,⟨Z1098,Z6114,Z1098,Z1098⟩,⟨(R u109 Z1931 109),Z7018,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨Z396,(R (R Z5039 u60 60) u124 124),Z396,Z396⟩,⟨Z1180,Z6326,Z1180,Z1180⟩,⟨Z2084,(R Z7293 u16 16),Z2084,Z2084⟩,(R u107 Z3042 107)⟩,⟨⟨(R u45 Z634 45),(R (R Z5370 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1345 92),Z6582,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2299 45),Z7406,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3505⟩⟩,⟨⟨⟨Z146,Z4198,Z146,Z146⟩,⟨Z995,(R (R Z5820 u60 60) u124 124),Z995,Z995⟩,⟨Z1756,(R Z6901 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z7668,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z329,(R (R Z4846 u60 60) u124 124),Z329,Z329⟩,⟨Z1114,Z6162,Z1114,Z1114⟩,⟨Z1975,(R Z7110 u95 95),Z1975,Z1975⟩,Z2831⟩,⟨⟨Z471,(R Z5094 u78 78),Z471,Z471⟩,⟨(R u56 Z1208 56),(R Z6370 u95 95),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2155,(R Z7317 u16 16),Z2155,Z2155⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z747 u16 16),Z5443,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1390 92),Z6634,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2323 109),Z7430,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z825 u78 78),(R Z5541 u63 63),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1500,Z6722,Z1500,Z1500⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7504 u95 95),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z192,(R (R Z4544 u60 60) u124 124),Z192,Z192⟩,⟨(R u92 Z1029 92),Z5976,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1833,Z6937,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z7783,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z356,Z4924,Z356,Z356⟩,⟨Z1144,(R Z6234 u16 16),Z1144,Z1144⟩,⟨Z2017,Z7189,Z2017,Z2017⟩,(R u56 Z2853 56)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1279,Z6426,Z1279,Z1279⟩,⟨(R u43 Z2223 43),(R (R Z7345 u16 16) u95 95),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,(R (R Z5635 u60 60) u124 124),Z922,Z922⟩,⟨(R u62 Z1529 62),Z6784,(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u49 Z2502 49),Z7569,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z244,(R (R Z4748 u60 60) u124 124),Z244,Z244⟩,⟨Z1076,Z6024,Z1076,Z1076⟩,⟨Z1882,Z6975,Z1882,Z1882⟩,(R u49 Z2700 49)⟩,⟨⟨Z383,(R Z4974 u48 48),Z383,Z383⟩,⟨Z1160,Z6294,Z1160,Z1160⟩,⟨Z2053,Z7236,Z2053,Z2053⟩,Z2942⟩,⟨⟨(R u92 Z599 92),(R (R Z5300 u60 60) u124 124),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1325,Z6498,Z1325,Z1325⟩,⟨(R u107 Z2241 107),(R Z7379 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R (R Z5735 u60 60) u124 124),Z979,Z979⟩,⟨(R u96 (R u92 Z1663 92) 96),Z6851,(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u113 Z2520 113),Z7628,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4793,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1102,Z6124,Z1102,Z1102⟩,⟨Z1955,Z7032,Z1955,Z1955⟩,Z2770⟩,⟨⟨Z402,(R (R Z5050 u48 48) u63 63),Z402,Z402⟩,⟨Z1187,Z6336,Z1187,Z1187⟩,⟨Z2093,(R Z7298 u16 16),Z2093,Z2093⟩,Z3105⟩,⟨⟨(R u109 Z663 109),Z5391,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1349 92),Z6590,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2309 45),Z7412,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3522⟩⟩,⟨⟨⟨Z160,(R (R Z4244 u60 60) u124 124),Z160,Z160⟩,⟨Z1002,(R (R Z5840 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1771,Z6908,Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z7680,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z333,(R (R Z4856 u60 60) u124 124),Z333,Z333⟩,⟨Z1125,Z6178,Z1125,Z1125⟩,⟨Z1982,Z7140,Z1982,Z1982⟩,(R Z2836 u120 120)⟩,⟨⟨Z485,(R Z5108 u78 78),Z485,Z485⟩,⟨(R u56 Z1217 56),Z6382,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2177,(R (R Z7324 u16 16) u95 95),Z2177,Z2177⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z752,Z5473,Z752,Z752⟩,⟨(R u92 Z1441 92),Z6646,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2327 109),Z7440,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5565 u63 63),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1513 u95 95),(R Z6748 u16 16),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R Z2482 u128 128),Z7517,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4684 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1034,Z5986,Z1034,Z1034⟩,⟨Z1850,Z6943,Z1850,Z1850⟩,⟨Z2670,Z7788,Z2670,Z2670⟩⟩,⟨⟨Z363,Z4938,Z363,Z363⟩,⟨Z1148,(R Z6244 u16 16),Z1148,Z1148⟩,⟨Z2025,Z7197,Z2025,Z2025⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨(R u107 Z557 107),(R Z5207 u63 63),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1302,Z6438,Z1302,Z1302⟩,⟨(R u107 Z2228 107),(R Z7363 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z928,(R (R (R Z5651 u60 60) u63 63) u124 124),Z928,Z928⟩,⟨(R u62 Z1539 62),Z6794,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u113 Z2508 113),Z7574,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,(R Z4757 u78 78),Z263,Z263⟩,⟨Z1089,Z6056,Z1089,Z1089⟩,⟨Z1886,Z6980,Z1886,Z1886⟩,(R u113 Z2714 113)⟩,⟨⟨Z388,(R (R Z4999 u60 60) u124 124),Z388,Z388⟩,⟨Z1164,Z6302,Z1164,Z1164⟩,⟨(R u56 Z2061 56),Z7261,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2992⟩,⟨⟨(R u92 Z607 92),(R (R Z5324 u60 60) u124 124),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1330 u28 28),Z6510,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2251 43),(R Z7388 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z984,(R (R (R Z5751 u60 60) u63 63) u124 124),Z984,Z984⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6874,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7652 u95 95),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4810 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1106,(R Z6138 u95 95),Z1106,Z1106⟩,⟨Z1964,(R (R Z7060 u16 16) u95 95),Z1964,Z1964⟩,(R Z2783 u120 120)⟩,⟨⟨Z429,(R (R (R Z5070 u60 60) u78 78) u124 124),Z429,Z429⟩,⟨(R Z1196 u95 95),Z6344,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z2100 u120 120),(R Z7302 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z692 u16 16),(R Z5403 u48 48),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1353,(R Z6610 u95 95),Z1353,Z1353⟩,⟨(R u109 Z2314 109),Z7419,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3546⟩⟩,⟨⟨⟨Z165,(R Z4402 u48 48),Z165,Z165⟩,⟨(R u92 Z1017 92),(R (R (R Z5854 u48 48) u60 60) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1776,(R Z6919 u16 16),Z1776,Z1776⟩,⟨(R u113 Z2558 113),Z7699,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z4870,Z340,Z340⟩,⟨Z1129,Z6190,Z1129,Z1129⟩,⟨Z1986,(R Z7173 u16 16),Z1986,Z1986⟩,(R u56 Z2841 56)⟩,⟨⟨Z505,(R (R Z5122 u48 48) u78 78),Z505,Z505⟩,⟨Z1230,Z6390,Z1230,Z1230⟩,⟨Z2201,(R Z7329 u16 16),Z2201,Z2201⟩,Z3321⟩,⟨⟨(R Z773 u95 95),(R Z5483 u48 48),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u96 (R u92 Z1451 92) 96),Z6676,(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7456,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5578 u48 48) u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1517,(R Z6767 u16 16),Z1517,Z1517⟩,⟨(R Z2486 u128 128),Z7535,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4700 u48 48) u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1044,(R Z5998 u95 95),Z1044,Z1044⟩,⟨Z1859,Z6954,Z1859,Z1859⟩,⟨(R Z2678 u124 124),Z7819,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z372,Z4946,Z372,Z372⟩,⟨Z1152,(R Z6257 u16 16),Z1152,Z1152⟩,⟨Z2043,Z7215,Z2043,Z2043⟩,Z2893⟩,⟨⟨(R Z587 u16 16),(R Z5234 u63 63),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1307,Z6458,Z1307,Z1307⟩,⟨(R u107 Z2233 107),(R Z7368 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,(R (R Z5684 u60 60) u124 124),Z933,Z933⟩,⟨Z1550,Z6803,Z1550,Z1550⟩,⟨(R u113 Z2512 113),Z7599,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z272,(R (R Z4767 u63 63) u78 78),Z272,Z272⟩,⟨Z1094,Z6096,Z1094,Z1094⟩,⟨Z1890,Z7004,Z1890,Z1890⟩,(R u113 Z2725 113)⟩,⟨⟨Z392,Z5023,Z392,Z392⟩,⟨Z1172,Z6316,Z1172,Z1172⟩,⟨Z2077,Z7281,Z2077,Z2077⟩,(R Z2997 u126 126)⟩,⟨⟨(R u92 Z611 92),(R (R Z5349 u60 60) u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1337 92),Z6526,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2273 107),(R Z7393 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4160 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,(R (R Z5804 u60 60) u124 124),Z989,Z989⟩,⟨Z1731,(R Z6885 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z7656,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,(R (R Z4823 u60 60) u124 124),Z309,Z309⟩,⟨Z1110,Z6154,Z1110,Z1110⟩,⟨Z1968,Z7086,Z1968,Z1968⟩,Z2787⟩,⟨⟨(R u65 Z446 65),(R Z5082 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1201,Z6358,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7311 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 (R u62 Z3169 62) 64)⟩,⟨⟨Z696,(R (R Z5411 u48 48) u63 63),Z696,Z696⟩,⟨(R Z1383 u28 28),(R Z6618 u95 95),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2319 109),Z7425,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3555⟩⟩,⟨⟨⟨Z180,(R Z4450 u48 48),Z180,Z180⟩,⟨Z1021,Z5958,Z1021,Z1021⟩,⟨Z1780,(R (R Z6924 u16 16) u95 95),Z1780,Z1780⟩,⟨(R u49 Z2588 49),(R Z7708 u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z347,(R (R Z4880 u60 60) u124 124),Z347,Z347⟩,⟨Z1134,Z6206,Z1134,Z1134⟩,⟨Z1990,(R Z7177 u16 16),Z1990,Z1990⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨(R Z510 u78 78),(R Z5140 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 Z1241 96),Z6402,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,(R (R Z7335 u16 16) u95 95),Z2205,Z2205⟩,Z3326⟩,⟨⟨Z808,(R (R Z5496 u60 60) u124 124),Z808,Z808⟩,⟨Z1467,Z6690,Z1467,Z1467⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7475,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z821,(R (R Z5529 u60 60) u124 124),Z821,Z821⟩,⟨Z1490,(R Z6715 u16 16),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7484,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z189,(R (R Z4502 u60 60) u124 124),Z189,Z189⟩,⟨(R u92 Z1026 92),Z5970,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u107 Z1818 107),(R Z6930 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),Z7776,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z352,(R (R (R Z4918 u60 60) u78 78) u124 124),Z352,Z352⟩,⟨Z1141,Z6222,Z1141,Z1141⟩,⟨Z1995,(R Z7184 u16 16),Z1995,Z1995⟩,(R u56 Z2850 56)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1275,(R Z6418 u95 95),Z1275,Z1275⟩,⟨(R u43 Z2213 43),(R Z7340 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,(R (R Z5622 u60 60) u124 124),Z906,Z906⟩,⟨(R u62 Z1526 62),(R Z6777 u16 16),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u49 Z2496 49),Z7558,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4744,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1070,Z6016,Z1070,Z1070⟩,⟨Z1879,Z6968,Z1879,Z1879⟩,(R u49 Z2688 49)⟩,⟨⟨Z380,(R (R Z4963 u60 60) u124 124),Z380,Z380⟩,⟨Z1157,(R Z6276 u16 16),Z1157,Z1157⟩,⟨Z2049,Z7232,Z2049,Z2049⟩,(R u113 Z2930 113)⟩,⟨⟨(R u92 Z594 92),(R (R Z5282 u60 60) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1316,Z6480,Z1316,Z1316⟩,⟨(R u107 Z2238 107),(R (R Z7374 u16 16) u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3458⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨Z962,(R (R (R Z5706 u60 60) u63 63) u124 124),Z962,Z962⟩,⟨Z1586,Z6825,Z1586,Z1586⟩,⟨(R u113 Z2517 113),Z7619,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,(R Z4783 u63 63),Z286,Z286⟩,⟨Z1099,Z6116,Z1099,Z1099⟩,⟨Z1939,Z7023,Z1939,Z1939⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨Z397,(R Z5042 u48 48),Z397,Z397⟩,⟨Z1181,Z6330,Z1181,Z1181⟩,⟨Z2086,(R Z7294 u16 16),Z2086,Z2086⟩,(R u107 Z3044 107)⟩,⟨⟨(R u109 Z657 109),Z5384,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1346 92),Z6584,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2300 45),Z7408,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3517⟩⟩,⟨⟨⟨Z152,Z4202,Z152,Z152⟩,⟨Z996,(R (R Z5825 u60 60) u124 124),Z996,Z996⟩,⟨Z1768,Z6902,Z1768,Z1768⟩,⟨(R u113 Z2551 113),Z7669,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z330,(R Z4848 u63 63),Z330,Z330⟩,⟨Z1115,(R Z6170 u16 16),Z1115,Z1115⟩,⟨Z1976,(R Z7137 u95 95),Z1976,Z1976⟩,Z2833⟩,⟨⟨Z472,(R Z5096 u78 78),Z472,Z472⟩,⟨(R u56 Z1211 56),(R Z6372 u95 95),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2173,(R Z7320 u16 16),Z2173,Z2173⟩,Z3248⟩,⟨⟨(R Z748 u16 16),(R (R Z5451 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1395 92),Z6638,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2324 109),Z7432,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5551,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1501,Z6726,Z1501,Z1501⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7506,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z193,(R (R Z4612 u60 60) u124 124),Z193,Z193⟩,⟨(R u92 Z1030 92),Z5978,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1837,Z6940,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7784,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z357,Z4931,Z357,Z357⟩,⟨Z1145,(R Z6236 u16 16),Z1145,Z1145⟩,⟨Z2018,Z7190,Z2018,Z2018⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z5184 u48 48) u60 60) u78 78) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1281,Z6430,Z1281,Z1281⟩,⟨(R u43 Z2225 43),(R Z7349 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z923,(R (R Z5640 u60 60) u124 124),Z923,Z923⟩,⟨Z1536,Z6788,Z1536,Z1536⟩,⟨(R u49 Z2505 49),(R Z7570 u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,(R Z4750 u63 63),Z247,Z247⟩,⟨Z1077,(R Z6040 u16 16),Z1077,Z1077⟩,⟨Z1883,Z6976,Z1883,Z1883⟩,(R u113 Z2708 113)⟩,⟨⟨Z384,(R (R Z4976 u60 60) u124 124),Z384,Z384⟩,⟨Z1161,Z6296,Z1161,Z1161⟩,⟨(R u56 Z2055 56),Z7239,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2946⟩,⟨⟨Z602,(R Z5302 u63 63),Z602,Z602⟩,⟨Z1326,(R Z6502 u95 95),Z1326,Z1326⟩,⟨Z2242,(R Z7381 u16 16),Z2242,Z2242⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4004,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R (R Z5740 u60 60) u124 124),Z980,Z980⟩,⟨(R u96 Z1665 96),Z6852,(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u113 Z2521 113),Z7637,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4796 u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1103,Z6126,Z1103,Z1103⟩,⟨Z1956,Z7044,Z1956,Z1956⟩,Z2779⟩,⟨⟨Z404,(R (R (R Z5055 u60 60) u63 63) u124 124),Z404,Z404⟩,⟨Z1190,Z6338,Z1190,Z1190⟩,⟨(R Z2096 u120 120),(R (R Z7299 u16 16) u95 95),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u109 Z664 109),(R Z5392 u48 48),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1350,Z6592,Z1350,Z1350⟩,⟨(R u45 Z2310 45),Z7414,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3524⟩⟩,⟨⟨⟨Z161,Z4340,Z161,Z161⟩,⟨Z1005,(R Z5842 u63 63),Z1005,Z1005⟩,⟨Z1772,Z6913,Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z7682,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z334,(R Z4858 u63 63),Z334,Z334⟩,⟨Z1126,Z6180,Z1126,Z1126⟩,⟨Z1983,Z7141,Z1983,Z1983⟩,(R Z2837 u120 120)⟩,⟨⟨Z489,(R (R (R Z5112 u60 60) u78 78) u124 124),Z489,Z489⟩,⟨(R u56 Z1220 56),Z6384,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2178,(R Z7325 u16 16),Z2178,Z2178⟩,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨Z755,(R (R Z5478 u60 60) u124 124),Z755,Z755⟩,⟨(R u96 (R u92 Z1444 92) 96),Z6648,(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u109 Z2328 109),Z7442,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5569 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1514 u95 95),Z6755,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨Z2483,(R Z7531 u95 95),Z2483,Z2483⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4697 u48 48) u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1035 92),Z5988,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1853,Z6944,Z1853,Z1853⟩,⟨(R (R Z2675 u120 120) u124 124),Z7789,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z365,Z4940,Z365,Z365⟩,⟨Z1149,(R Z6248 u16 16),Z1149,Z1149⟩,⟨Z2032,Z7198,Z2032,Z2032⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨(R u107 Z558 107),Z5214,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1304,Z6440,Z1304,Z1304⟩,⟨(R u107 Z2229 107),(R Z7364 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,(R (R Z5660 u60 60) u124 124),Z930,Z930⟩,⟨(R Z1540 u32 32),Z6797,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u113 Z2509 113),Z7576,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,(R Z4760 u78 78),Z267,Z267⟩,⟨Z1090,Z6066,Z1090,Z1090⟩,⟨Z1887,(R Z7001 u95 95),Z1887,Z1887⟩,(R u113 Z2718 113)⟩,⟨⟨Z389,Z5003,Z389,Z389⟩,⟨Z1165,Z6304,Z1165,Z1165⟩,⟨(R u56 Z2065 56),Z7263,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u92 Z608 92),(R (R Z5337 u60 60) u124 124),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1334 92),Z6514,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2269 107),(R Z7389 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z5789,Z985,Z985⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6875,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),Z7653,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4815,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1107,(R Z6140 u95 95),Z1107,Z1107⟩,⟨Z1965,(R Z7063 u16 16),Z1965,Z1965⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u65 Z434 65),(R Z5074 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1198 u95 95),Z6350,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R Z2101 u120 120),(R Z7303 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z693 u16 16),(R (R Z5405 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1358,(R Z6612 u95 95),Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z7420,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3547⟩⟩,⟨⟨⟨Z172,(R (R Z4412 u60 60) u124 124),Z172,Z172⟩,⟨Z1018,(R (R (R Z5861 u60 60) u63 63) u124 124),Z1018,Z1018⟩,⟨Z1777,(R Z6920 u16 16),Z1777,Z1777⟩,⟨Z2574,Z7700,Z2574,Z2574⟩⟩,⟨⟨Z343,(R (R Z4873 u60 60) u124 124),Z343,Z343⟩,⟨Z1130,Z6198,Z1130,Z1130⟩,⟨Z1987,(R Z7174 u16 16),Z1987,Z1987⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5124 u60 60) u78 78) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 Z1232 96),Z6392,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2202,(R Z7330 u16 16),Z2202,Z2202⟩,Z3322⟩,⟨⟨(R Z774 u95 95),(R (R Z5485 u60 60) u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u96 (R u92 Z1456 92) 96),Z6678,(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u45 Z2336 45),Z7457,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R (R Z5580 u48 48) u63 63),Z883,Z883⟩,⟨(R Z1518 u95 95),(R Z6770 u16 16),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u49 Z2491 49),Z7536,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4728 u60 60) u63 63) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,Z6002,Z1063,Z1063⟩,⟨Z1862,Z6959,Z1862,Z1862⟩,⟨(R (R Z2679 u120 120) u124 124),Z7827,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4949 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1153,(R Z6259 u16 16),Z1153,Z1153⟩,⟨Z2044,Z7223,Z2044,Z2044⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5244 u60 60) u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1312,Z6460,Z1312,Z1312⟩,⟨(R u107 Z2234 107),(R (R Z7370 u16 16) u95 95),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,(R Z5686 u63 63),Z934,Z934⟩,⟨(R u96 Z1556 96),Z6814,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2513 113),Z7600,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z4770,Z276,Z276⟩,⟨Z1095,Z6102,Z1095,Z1095⟩,⟨(R u45 Z1892 45),Z7005,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2726 113)⟩,⟨⟨Z393,(R (R Z5026 u60 60) u124 124),Z393,Z393⟩,⟨Z1175,(R Z6318 u95 95),Z1175,Z1175⟩,⟨Z2079,Z7285,Z2079,Z2079⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z613,(R (R Z5360 u60 60) u124 124),Z613,Z613⟩,⟨Z1338,(R Z6570 u95 95),Z1338,Z1338⟩,⟨(R u107 Z2275 107),Z7399,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4168 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,(R Z5806 u63 63),Z990,Z990⟩,⟨Z1742,Z6886,Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z7657,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z310,(R Z4825 u63 63),Z310,Z310⟩,⟨Z1111,Z6156,Z1111,Z1111⟩,⟨Z1969,Z7092,Z1969,Z1969⟩,(R u56 Z2797 56)⟩,⟨⟨Z455,(R (R (R Z5085 u60 60) u78 78) u124 124),Z455,Z455⟩,⟨Z1202,Z6360,Z1202,Z1202⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7312 u16 16) u95 95),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 (R u62 Z3171 62) 64)⟩,⟨⟨(R Z697 u16 16),(R (R (R Z5416 u60 60) u63 63) u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1385 u28 28),(R Z6620 u95 95),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2320 109),(R Z7426 u95 95),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3557⟩⟩,⟨⟨⟨Z183,(R (R Z4458 u60 60) u124 124),Z183,Z183⟩,⟨Z1022,Z5960,Z1022,Z1022⟩,⟨Z1781,(R Z6925 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R Z7770 u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,(R (R Z4891 u60 60) u124 124),Z348,Z348⟩,⟨Z1137,Z6214,Z1137,Z1137⟩,⟨Z1991,(R Z7179 u16 16),Z1991,Z1991⟩,(R u56 Z2846 56)⟩,⟨⟨(R Z511 u78 78),(R Z5142 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u96 Z1244 96),Z6404,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2206,(R Z7336 u16 16),Z2206,Z2206⟩,Z3339⟩,⟨⟨(R u96 Z809 96),(R (R (R Z5500 u48 48) u60 60) u124 124),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1468,Z6692,Z1468,Z1468⟩,⟨(R u109 Z2356 109),Z7479,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24557 ok24557)
