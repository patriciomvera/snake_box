import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21186 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 8855193839290336739344) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128105521225897) (lf 950356287525617672) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162629) (lf 107764890763326) (lf 59928820162629) (lf 59928820162629)) (lf 16175177963)) (node (node (lf 1171595) (lf 102264782405656) (lf 1171595) (lf 1171595)) (node (lf 35737416605737) (lf 950363986791481392) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 1153018272770555942) (lf 132505178579089) (lf 132505178579089)) (lf 16577896691)) (node (node (lf 7748434236364146507923) (lf 7527172394363048755240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 6494019600652427411464) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 1062947375842558002) (lf 16711950553) (lf 16711950553)) (lf 17248821441)) (node (node (lf 999886538786652302) (lf 123159127523406) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441873584) (lf 792714902304587796) (lf 140750441873584) (lf 140750441873584)) (lf 15906676933) (lf 3359055))) (node (node (node (lf 11074084997) (lf 100065222246416) (lf 11074084997) (lf 11074084997)) (node (lf 128655344099466) (lf 14161362986) (lf 128655344099466) (lf 128655344099466)) (node (lf 100949364644900102929465358) (lf 17181769832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192090831)) (node (node (lf 13758734481) (lf 136349643374616) (lf 13758734481) (lf 13758734481)) (node (lf 132504104607913) (lf 17181696060) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762974726248130400632900) (lf 7010591503803715354666) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147447)) (node (node (lf 10671562903) (lf 7600959372857044434988) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399019) (lf 936823494652952584) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 936856480001851452) (lf 1663131) (lf 1663131)) (lf 3457297)) (node (node (lf 10847144912192706764806) (lf 123157516910646) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5302198343) (lf 104464745218086) (lf 5302198343) (lf 5302198343)) (lf 16577781927) (lf 3440993))) (node (node (node (lf 10134610055) (lf 9150512881256066826256) (lf 10134610055) (lf 10134610055)) (node (lf 15906218155) (lf 15570985064) (lf 15906218155) (lf 15906218155)) (node (lf 62127843434573) (lf 7010555471708161441828) (lf 62127843434573) (lf 62127843434573)) (lf 62129722695729)) (node (node (lf 113810124955787) (lf 136350046027806) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 7010402333927667777544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 8707746001783609655338) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141303956283625)) (node (node (lf 10330573028832560971784) (lf 112162400469046) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592315) (lf 97866064740366) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457348688) (lf 9003083069142965534782) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260709)) (node (node (lf 26940786663433) (lf 113262583201856) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 17181261866) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 128108608430249) (lf 3457393))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449600043) (lf 1044957720103157796) (lf 7449600043) (lf 7449600043)) (node (lf 62127843385361) (lf 8781505953182282924068) (lf 62127843385361) (lf 62127843385361)) (lf 132507057856721)) (node (node (lf 9731956873) (lf 94569274638376) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 17180983304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1044931877553012784) (lf 1777753) (lf 1777753)) (lf 16846315707)) (node (node (lf 1269907) (lf 123158187999296) (lf 1269907) (lf 1269907)) (node (lf 105565935550622) (lf 7674593210272011567118) (lf 105565935550622) (lf 105565935550622)) (lf 1876069) (lf 3522881)) (node (node (lf 101716168335525) (lf 8855446073854818779212) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 17181327410) (lf 128107668906121) (lf 128107668906121)) (lf 7449976939) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 8264916043329066860560) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 140751649439752) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124504285802504260) (lf 130854635290686) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 15906726061)) (node (node (lf 11476787339) (lf 109961363914776) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446957) (lf 1044951123838697520) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 882796790993616934) (lf 132506252353681) (lf 132506252353681)) (lf 16846315699)) (node (node (lf 117108257235091) (lf 8855355982071061905448) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288604825) (lf 7674611221371986198536) (lf 106115288604825) (lf 106115288604825)) (node (lf 16711884953) (lf 936849882932019256) (lf 16711884953) (lf 16711884953)) (lf 141303419248833)) (node (node (lf 8191210140077751713934) (lf 1736788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940561512800755716) (lf 101166076067876) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15369543845) (lf 3490127))) (node (node (node (lf 1613957) (lf 7527172381168909221904) (lf 1613957) (lf 1613957)) (node (lf 59926672416811) (lf 14161428530) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858267791) (lf 6494001601647080685604) (lf 114912858267791) (lf 114912858267791)) (lf 1080995317913796814)) (node (node (lf 1679533) (lf 7822176178857304195102) (lf 1679533) (lf 1679533)) (node (lf 1080969475564863656) (lf 1071979319612260414) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 119311307415701) (lf 882798990016872490) (lf 119311307415701) (lf 119311307415701)) (lf 16577880247)) (node (node (lf 12282159251) (lf 109962706092076) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 140746615652360) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 1062963868517138492) (lf 6510321741) (lf 6510321741)) (lf 3375385)) (node (node (lf 127005875298439) (lf 8855337977568157040698) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512007) (lf 130853024677926) (lf 13490512007) (lf 13490512007)) (lf 66527500755017) (lf 3539297))) (node (node (node (lf 13356032135) (lf 8855446040869469945872) (lf 13356032135) (lf 13356032135)) (node (lf 1062946280693907620) (lf 15973736558) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523123217) (lf 7010591500505180471332) (lf 44535523123217) (lf 44535523123217)) (lf 13577312605488242360368)) (node (node (lf 927828394321764490) (lf 100066161770526) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101717107957911) (lf 91268592222216) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 8707908131370195288106) (lf 2023641) (lf 2023641)) (lf 136905641107641)) (node (node (lf 119309428007061) (lf 136351656640566) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592287) (lf 127552879132686) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668568) (lf 8707908152260916215888) (lf 140752589668568) (lf 140752589668568)) (lf 3359023)) (node (node (lf 57727112241161) (lf 8265060189303468556360) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 104465416306736) (lf 110514274869385) (lf 110514274869385)) (lf 136904835899561) (lf 3277173))) (node (node (node (lf 92918464454789) (lf 100065759117336) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449403407) (lf 950356289538883622) (lf 7449403407) (lf 7449403407)) (node (lf 123709085573325) (lf 8560226089090658467876) (lf 123709085573325) (lf 123709085573325)) (lf 132507057660081)) (node (node (lf 114908697059465) (lf 105564391079976) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 6789140484234552836104) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 1153025970023153712) (lf 5973385241) (lf 5973385241)) (lf 16846332141)) (node (node (lf 10671579275) (lf 113263120072776) (lf 10671579275) (lf 10671579275)) (node (lf 35738356260913) (lf 7674638246268285353998) (lf 35738356260913) (lf 35738356260913)) (lf 7047258149) (lf 3227973)) (node (node (lf 97318121824393) (lf 9150539936938691559502) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 127555697705016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 8855121781696298680336)))) (node (node (node (node (lf 1409359877) (lf 102264245534736) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034107016) (lf 1004399483456716814) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323589) (lf 127557308317776) (lf 130306155323589) (lf 130306155323589)) (lf 16175177933)) (node (node (lf 11611021451) (lf 112160387203096) (lf 11611021451) (lf 11611021451)) (node (lf 62125695639569) (lf 1098994319367241776) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906933904) (lf 792726996932493354) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1675403390463279188)) (node (node (lf 117108257235077) (lf 9150593959243499175976) (lf 117108257235077) (lf 117108257235077)) (node (lf 864792845495894168) (lf 6789194527430081380360) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 614427) (lf 8707800052675719594040) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 1315106069458231300) (lf 1966192) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 117111478853765) (lf 127554355527716) (lf 117111478853765) (lf 117111478853765)) (lf 6912794663) (lf 3424597))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 1728572) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 6789167521225479897124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1974385)) (node (node (lf 43432789811215) (lf 92369580261406) (lf 43432789811215) (lf 43432789811215)) (node (lf 1378164162030886930) (lf 1071984268823871592) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 972894631594852500) (lf 1071950177185005610) (lf 972894631594852500) (lf 972894631594852500)) (lf 66528306077753)) (node (node (lf 1253401) (lf 113261241024556) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 8560172030501967134728) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778271) (lf 1071986461069115452) (lf 778271) (lf 778271)) (lf 3490073)) (node (node (lf 1035927981128999046) (lf 8855392020763685584954) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1035941177416278150) (lf 101166478721066) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 66527500509225) (lf 3211625))) (node (node (node (lf 40133852274697) (lf 6198817661073102192664) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449485351) (lf 950356289404665892) (lf 7449485351) (lf 7449485351)) (node (lf 53331750395977) (lf 1153022670682914852) (lf 53331750395977) (lf 53331750395977)) (lf 132507192107217)) (node (node (lf 26939175854089) (lf 105563719991326) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505339063) (lf 101164197019656) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 828759092486406192) (lf 1728663) (lf 1728663)) (lf 9445854497302812360888)) (node (node (lf 972878684850667668) (lf 113262180548666) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309023) (lf 17181032462) (lf 4228309023) (lf 4228309023)) (lf 1594336947366314084) (lf 3244349)) (node (node (lf 31338833158153) (lf 113263120072776) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013061) (lf 129754184122416) (lf 119311039013061) (lf 119311039013061)) (lf 132506789159081) (lf 3408249))) (node (node (node (lf 110511187435657) (lf 116558433779736) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288703017) (lf 1044957720237375526) (lf 3288703017) (lf 3288703017)) (node (lf 114912858284177) (lf 1153049058962374692) (lf 114912858284177) (lf 114912858284177)) (lf 141303419117745)) (node (node (lf 14027202705) (lf 123156577386536) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136297) (lf 8560027915313891016712) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901705) (lf 8781587024572645507120) (lf 8120901705) (lf 8120901705)) (lf 17181917420)) (node (node (lf 1269909) (lf 136352864600136) (lf 1269909) (lf 1269909)) (node (lf 1441187619047669808) (lf 1062927584633257998) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852564549) (lf 3408201)) (node (node (lf 128104447402121) (lf 136353267253326) (lf 128104447402121) (lf 128104447402121)) (node (lf 7181279307) (lf 12751192124) (lf 7181279307) (lf 7181279307)) (lf 16040943787) (lf 7379409277394614468624)))) (node (node (node (node (lf 4630683653) (lf 116557896908816) (lf 4630683653) (lf 4630683653)) (node (lf 102266125508746) (lf 1004407180440879124) (lf 102266125508746) (lf 102266125508746)) (node (lf 1062963875027697860) (lf 17181573200) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 15906480301)) (node (node (lf 1187973) (lf 9150539907251877609496) (lf 1187973) (lf 1187973)) (node (lf 106114751766673) (lf 122608297689148) (lf 106114751766673) (lf 106114751766673)) (node (lf 1990867) (lf 9002803834970951778346) (lf 1990867) (lf 1990867)) (lf 16712114405)) (node (node (lf 2080579607) (lf 112161729380396) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405433495704) (lf 1153018270757289992) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1728715) (lf 1153049060304551992) (lf 1728715) (lf 1728715)) (lf 3293449)) (node (node (lf 1026915284316102788) (lf 8265060179407863906358) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 954875284611965060) (lf 93469628776486) (lf 954875284611965060) (lf 954875284611965060)) (lf 15638257831) (lf 3490135))) (node (node (node (lf 9597689991) (lf 9150503874056812068880) (lf 9597689991) (lf 9597689991)) (node (lf 11879686315) (lf 14161576004) (lf 11879686315) (lf 11879686315)) (node (lf 8781650092016033906830) (lf 8560054952304818077732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856913489)) (node (node (lf 113809185431691) (lf 109961766567966) (lf 113809185431691) (lf 113809185431691)) (node (lf 133053390700723) (lf 140753462091886) (lf 133053390700723) (lf 133053390700723)) (node (lf 729111) (lf 8707718980185845383210) (lf 729111) (lf 729111)) (lf 136905775554745)) (node (node (lf 10330573011789929414664) (lf 9150666019036560490540) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 173726931304492) (lf 8707908112678497615880) (lf 173726931304492) (lf 173726931304492)) (node (lf 1843297) (lf 8781532989073698357310) (lf 1843297) (lf 1843297)) (lf 3440927)) (node (node (lf 31338833174565) (lf 9150666026733141884986) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 114360618450986) (lf 44535120437257) (lf 44535120437257)) (lf 132506789404873) (lf 3244397))) (node (node (node (lf 79791760605869319544422404) (lf 92369177608216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228210727) (lf 1004407181514620964) (lf 4228210727) (lf 4228210727)) (node (lf 53331750395921) (lf 1071946878650122276) (lf 53331750395921) (lf 53331750395921)) (lf 141303419363537)) (node (node (lf 1225023080250851336) (lf 113260301500446) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968418983) (lf 114358336749576) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023623) (lf 8707691961886615994416) (lf 2023623) (lf 2023623)) (lf 9445854496202495295672)) (node (node (lf 2080595987) (lf 136351925076026) (lf 2080595987) (lf 2080595987)) (node (lf 864796144299327646) (lf 7674584203072756809742) (lf 864796144299327646) (lf 864796144299327646)) (lf 1925351) (lf 3408193)) (node (node (lf 57728186064937) (lf 131954818023496) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 11945869362) (lf 128106595131529) (lf 128106595131529)) (lf 8855486620552901755048) (lf 3506553))) (node (node (node (lf 7379382255801213173892) (lf 1245208) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703081) (lf 1071979318270083114) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556937) (lf 765703200144965670) (lf 123709085556937) (lf 123709085556937)) (lf 9445818463007429755056)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 6789149491433807593480) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368585) (lf 8781713125362212110384) (lf 14564368585) (lf 14564368585)) (lf 17249018081)) (node (node (lf 10551960982613777399830) (lf 123158993305676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197695665) (lf 93468420816916) (lf 141300197695665) (lf 141300197695665)) (lf 16443580645) (lf 3391821)) (node (node (lf 101716168319113) (lf 14161084424) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893197963) (lf 15838576700) (lf 13893197963) (lf 13893197963)) (lf 1941613) (lf 92368640737296))))) (node (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (node (lf 128104984289417) (lf 1004399483054063624) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947140) (lf 114361960628286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057873101)) (node (node (lf 1269899) (lf 105563317338136) (lf 1269899) (lf 1269899)) (node (lf 26941055115281) (lf 1004407182319927344) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353737) (lf 8560118003799113007142) (lf 132506252353737) (lf 132506252353737)) (lf 16443662515)) (node (node (lf 1220629) (lf 8855337967672552390696) (lf 1220629) (lf 1220629)) (node (lf 101717107875993) (lf 765686707470549000) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272217) (lf 8707718984583891894322) (lf 15101272217) (lf 15101272217)) (lf 141303956250849)) (node (node (lf 999903581552459926) (lf 136353267253326) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 91270471270436) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3408207))) (node (node (node (lf 13221568645) (lf 102264245534736) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 14966669354) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 130857722298476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192058063)) (node (node (lf 1417349) (lf 92369580261406) (lf 1417349) (lf 1417349)) (node (lf 132503030800529) (lf 1044957721847988286) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762089264516544363790356) (lf 8560118005998136262698) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130803)) (node (node (lf 10268893319) (lf 8265042159511796252716) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 1044909887320457224) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 1044942872669356092) (lf 2056347) (lf 2056347)) (lf 3522833)) (node (node (lf 100616656707719) (lf 136351656640566) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736546106405347334) (lf 114360350015526) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15503777959) (lf 3473761))) (node (node (node (lf 11208351879) (lf 113259361976336) (lf 11208351879) (lf 11208351879)) (node (lf 11879686309) (lf 15839420524) (lf 11879686309) (lf 11879686309)) (node (lf 44535523155985) (lf 8560081973902582349860) (lf 44535523155985) (lf 44535523155985)) (lf 62129722499121)) (node (node (lf 113810124955783) (lf 1294366) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407757334) (lf 7674485120582419595272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 1153029268155433002) (lf 1777875) (lf 1777875)) (lf 141303956283609)) (node (node (lf 101715094462613) (lf 116560447045686) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244511) (lf 9529950222) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 8707800059272789360708) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309861)) (node (node (lf 57727649128487) (lf 116561118134336) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 97868346441776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905372803301) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 94568200896536) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449436175) (lf 1062965521542905892) (lf 7449436175) (lf 7449436175)) (node (lf 62128917192721) (lf 7674728330355460833316) (lf 62128917192721) (lf 62128917192721)) (lf 132507057856689)) (node (node (lf 11879456911) (lf 9150359772062875484200) (lf 11879456911) (lf 11879456911)) (node (lf 9076626847213796245654) (lf 6125057697579801018376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 1098975073886765104) (lf 6510288981) (lf 6510288981)) (lf 16846250171)) (node (node (lf 1269899) (lf 136352327729216) (lf 1269899) (lf 1269899)) (node (lf 105015844192414) (lf 765690006005432334) (lf 105015844192414) (lf 105015844192414)) (lf 7315726437) (lf 3547567)) (node (node (lf 92919941079177) (lf 123158993305676) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 12348522552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315742763) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 8855211853688846254096) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 140752454746120) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027432139) (lf 17181425726) (lf 14027432139) (lf 14027432139)) (lf 16175177957)) (node (node (lf 13624270987) (lf 8265060162915189489688) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 1044957720908464176) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906966728) (lf 8560145025396877279270) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 9224480056519836713138)) (node (node (lf 14295408787) (lf 112161460944936) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184553) (lf 8560054936911655288840) (lf 136902151184553) (lf 136902151184553)) (node (lf 761939) (lf 1044936275599523896) (lf 761939) (lf 761939)) (lf 1157561459784024256)) (node (node (lf 1315075283132653572) (lf 136354475212896) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 11953940565910847266820) (lf 11006345252) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1892455) (lf 3244369))) (node (node (node (lf 11074183301) (lf 8265042144118633463824) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898341) (lf 14966734898) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967695) (lf 6789149506826970382372) (lf 131405666967695) (lf 131405666967695)) (lf 131957436268750)) (node (node (lf 918828891648376964) (lf 8264898036627138740254) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 1080961228892078224) (lf 1071979320820219984) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 134704738771093) (lf 936842186350624810) (lf 134704738771093) (lf 134704738771093)) (lf 16577781943)) (node (node (lf 10671546503) (lf 8855355984270085161004) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610987) (lf 8560145008904202862600) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 140751447654460) (lf 6241820749) (lf 6241820749)) (lf 3408153)) (node (node (lf 100066833784966) (lf 109963645616186) (lf 100066833784966) (lf 100066833784966)) (node (lf 15503843527) (lf 17181229094) (lf 15503843527) (lf 15503843527)) (lf 66528037642313) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 9150666003643397701648) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288686631) (lf 2097363) (lf 3288686631) (lf 3288686631)) (node (lf 62128917192783) (lf 7674674287159932289060) (lf 62128917192783) (lf 62128917192783)) (lf 13577312604388730732592)) (node (node (lf 927828394321764486) (lf 7084387480700872769566) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802102669491) (lf 93467615510536) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777815) (lf 1153049059365027882) (lf 1777815) (lf 1777815)) (lf 141303956185273)) (node (node (lf 119309428007049) (lf 1490998) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341815) (lf 129751902421006) (lf 4228341815) (lf 4228341815)) (node (lf 140752589668560) (lf 8781695128555888640080) (lf 140752589668560) (lf 140752589668560)) (lf 3162419)) (node (node (lf 31339370061861) (lf 8855355999663247949896) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035271) (lf 107763951239216) (lf 128107132035271) (lf 128107132035271)) (lf 128108474212521) (lf 3309941))) (node (node (node (lf 110511187370117) (lf 102264782405656) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449600015) (lf 1004399485067329574) (lf 7449600015) (lf 7449600015)) (node (lf 132505178595533) (lf 8707800041680603316260) (lf 132505178595533) (lf 132505178595533)) (lf 141303419314385)) (node (node (lf 114910844559503) (lf 109962437656616) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737953558553) (lf 738665109706276872) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 7674728336952530599984) (lf 6510288969) (lf 6510288969)) (lf 17248985325)) (node (node (lf 12550660251) (lf 116561655005256) (lf 12550660251) (lf 12550660251)) (node (lf 35738356228145) (lf 855761998687207438) (lf 35738356228145) (lf 35738356228145)) (lf 7852630117) (lf 3293509)) (node (node (lf 128104984289447) (lf 116562057658446) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 129754720993336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059) (lf 9150269686876188377104)))) (node (node (node (node (lf 2483101701) (lf 105562780467216) (lf 2483101701) (lf 2483101701)) (node (lf 3959791659) (lf 950363984509779982) (lf 3959791659) (lf 3959791659)) (node (lf 14027432133) (lf 129756331606096) (lf 14027432133) (lf 14027432133)) (lf 16175177901)) (node (node (lf 1417355) (lf 9150512885654113337368) (lf 1417355) (lf 1417355)) (node (lf 62126769446929) (lf 140752455073840) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609772716176) (lf 7010555475006696325162) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1675405039932047444)) (node (node (lf 14295408773) (lf 131952670539816) (lf 14295408773) (lf 14295408773)) (node (lf 1116998273120780456) (lf 792708305234821128) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827019) (lf 9002947957855609290808) (lf 1827019) (lf 1827019)) (lf 3482023)) (node (node (lf 1315106069726666756) (lf 2031736) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125907571875973) (lf 129753378816036) (lf 125907571875973) (lf 125907571875973)) (lf 16040927463) (lf 3473749))) (node (node (node (lf 1006706695) (lf 7600977371862391160848) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 1826876) (lf 59926672416805) (lf 59926672416805)) (node (lf 8191291231262545068174) (lf 7010528450110397169700) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946281)) (node (node (lf 5301739535) (lf 100066161770526) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 140753059340392) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098997070630109332) (lf 1098971775351881770) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 13872496543863466033208)) (node (node (lf 13745439023113) (lf 8855392013067104190508) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998013082) (lf 8707745983091911983112) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843423) (lf 1099008059235991612) (lf 1843423) (lf 1843423)) (lf 3522841)) (node (node (lf 126456052375686) (lf 116560715481146) (lf 126456052375686) (lf 126456052375686)) (node (lf 1646665) (lf 11408998442) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744) (lf 3309929))) (node (node (node (lf 40134926016521) (lf 86871619387416) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228259855) (lf 1004399484933111844) (lf 4228259855) (lf 4228259855)) (node (lf 62127843418185) (lf 855774093315112996) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107185)) (node (node (lf 44531361898505) (lf 8855337962174994251806) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107859607) (lf 9127297032) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827015) (lf 7231952435987167510576) (lf 1827015) (lf 1827015)) (lf 9445854497302812229816)) (node (node (lf 7969822186296669536392) (lf 116560715481146) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691405495) (lf 6272631653468280750094) (lf 106115691405495) (lf 106115691405495)) (lf 1892581) (lf 3277117)) (node (node (lf 57728185999397) (lf 9150539933640156676168) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 130853695766576) (lf 128107132035269) (lf 128107132035269)) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 110512261177481) (lf 123155503644696) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362477613) (lf 140752454991910) (lf 4362477613) (lf 4362477613)) (node (lf 132506252353743) (lf 8781713118765142343716) (lf 132506252353743) (lf 132506252353743)) (lf 9445818464107210014896)) (node (node (lf 936845489248256136) (lf 131952670539816) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 66524279136281) (lf 8707601867903835865096) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973286937) (lf 8707908134668730171440) (lf 5973286937) (lf 5973286937)) (lf 16779215084)) (node (node (lf 1261716) (lf 1638472) (lf 1261716) (lf 1261716)) (node (lf 106115691389105) (lf 140747018305550) (lf 106115691389105) (lf 106115691389105)) (lf 7852564517) (lf 3424585)) (node (node (lf 101716705222821) (lf 131955623329876) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893214411) (lf 13153894460) (lf 13893214411) (lf 13893214411)) (lf 16846250155) (lf 7526983229984559317008)))) (node (node (node (node (lf 4630814725) (lf 123154966773776) (lf 4630814725) (lf 4630814725)) (node (lf 128655344107691) (lf 14161313828) (lf 128655344107691) (lf 128655344107691)) (node (lf 61028331806735) (lf 129757942218856) (lf 61028331806735) (lf 61028331806735)) (lf 8855504637150434525356)) (node (node (lf 11611021445) (lf 116558433779736) (lf 11611021445) (lf 11611021445)) (node (lf 132504104607917) (lf 122609505796156) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728659) (lf 1153018273038991402) (lf 1728659) (lf 1728659)) (lf 16712114389)) (node (node (lf 3691192343) (lf 131952938975276) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120665752) (lf 8560117987306438590472) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 2056403) (lf 8781713129760258621496) (lf 2056403) (lf 2056403)) (lf 3326217)) (node (node (lf 125355601207428) (lf 112162400469046) (lf 125355601207428) (lf 125355601207428)) (node (lf 1026932878649892996) (lf 96768163708966) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577847527) (lf 3318163))) (node (node (node (lf 10134560903) (lf 112159850332176) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577771) (lf 14966882372) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 1153014974101405732) (lf 1712209) (lf 1712209)) (lf 62129856913457)) (node (node (lf 87420906365063) (lf 112160789856286) (lf 87420906365063) (lf 87420906365063)) (node (lf 133053122240658) (lf 78074452492296) (lf 133053122240658) (lf 133053122240658)) (node (lf 974919) (lf 1153025969620500522) (lf 974919) (lf 974919)) (lf 141303956300009)) (node (node (lf 10330573028832560988180) (lf 102266795671606) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 173727132655660) (lf 1153049057083326472) (lf 173727132655660) (lf 173727132655660)) (node (lf 12986944728738600517712) (lf 8560226103384309628990) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473695)) (node (node (lf 22542605918217) (lf 136351925076026) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 127554758180906) (lf 57729259970569) (lf 57729259970569)) (lf 132506789404841) (lf 3260781))) (node (node (node (lf 84122371432583) (lf 7379454317788934766616) (lf 84122371432583) (lf 84122371432583)) (node (lf 2886000655) (lf 950367284521107492) (lf 2886000655) (lf 2886000655)) (node (lf 62127843418129) (lf 140748494700580) (lf 62127843418129) (lf 62127843418129)) (lf 141303419363505)) (node (node (lf 1225023082331250702) (lf 123155906297886) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 135802505322663) (lf 127552476479496) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 1153022671488221232) (lf 1630359) (lf 1630359)) (lf 2056435)) (node (node (lf 2080595979) (lf 1523770) (lf 2080595979) (lf 2080595979)) (node (lf 105565935583414) (lf 8560027918612425900046) (lf 105565935583414) (lf 105565935583414)) (lf 1990887) (lf 3440961)) (node (node (lf 57727649128457) (lf 136352864600136) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 104465550524466) (lf 128107668971721) (lf 128107668971721)) (lf 9150634525732254580904) (lf 3539321))) (node (node (node (lf 7379454313395251101828) (lf 100065759117336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362477585) (lf 140752455024682) (lf 4362477585) (lf 4362477585)) (node (lf 132505178579145) (lf 6789194543922755797030) (lf 132505178579145) (lf 132505178579145)) (lf 1990771)) (node (node (lf 12013707411) (lf 102265856147496) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 747672308961034248) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885013) (lf 9003074054247129382960) (lf 16711885013) (lf 16711885013)) (lf 17249018049)) (node (node (lf 10551960982613777399822) (lf 131955086458956) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624272048) (lf 96766955749396) (lf 106115624272048) (lf 106115624272048)) (lf 15638241477) (lf 3440973)) (node (node (lf 128105521160357) (lf 14966390792) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772246155) (lf 15972810812) (lf 15772246155) (lf 15772246155)) (lf 62129722466349) (lf 7084306408210998558736))))) (node (node (node (node (node (lf 1138821) (lf 7379472327789397770256) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 1004403881100640264) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052440094493458500) (lf 127556100358206) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 132507057873069)) (node (node (lf 1400971) (lf 8855337958876459368472) (lf 1400971) (lf 1400971)) (node (lf 62125695672361) (lf 950367285326413872) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085524113) (lf 1153022670817132582) (lf 123709085524113) (lf 123709085524113)) (lf 16846348531)) (node (node (lf 1243039678052057092) (lf 109962437656616) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136901614297257) (lf 7010528434717234380808) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885001) (lf 1153025970157371442) (lf 16711885001) (lf 16711885001)) (lf 141303956250817)) (node (node (lf 999903581552459918) (lf 1687630) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412161093) (lf 93469494558756) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3440975))) (node (node (node (lf 1220741) (lf 8855301925681393827856) (lf 1220741) (lf 1220741)) (node (lf 26941055131685) (lf 14161412144) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967755) (lf 17181802604) (lf 131405666967755) (lf 131405666967755)) (lf 1080995317913796814)) (node (node (lf 1679493) (lf 7379454321087469649950) (lf 1679493) (lf 1679493)) (node (lf 132504104607889) (lf 1062972120357503038) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726248130400632852) (lf 1153022671085568042) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130791)) (node (node (lf 12282175639) (lf 8855337969871575646252) (lf 12282175639) (lf 12282175639)) (node (lf 34638576115755) (lf 1062924286098374664) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021966727823514) (lf 140750642249788) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3178773)) (node (node (lf 127005875314855) (lf 8265006138411358617658) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893181639) (lf 127554489745446) (lf 13893181639) (lf 13893181639)) (lf 9076870068535266164902) (lf 3490145))) (node (node (node (lf 13355835527) (lf 8855391997673941401616) (lf 13355835527) (lf 13355835527)) (node (lf 15906250925) (lf 15839518828) (lf 15906250925) (lf 15906250925)) (node (lf 53331750412361) (lf 1153018272636338212) (lf 53331750412361) (lf 53331750412361)) (lf 62129454063665)) (node (node (lf 711647915559436422) (lf 7084369466302363254814) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091763) (lf 8781289765007005958152) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827033) (lf 8560226092389193351210) (lf 1827033) (lf 1827033)) (lf 141303956283577)) (node (node (lf 101715094462601) (lf 123157516910646) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592311) (lf 104463134605326) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564909264) (lf 8707908145663846449220) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3326245)) (node (node (lf 31338833174537) (lf 9150666030031676768320) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 101166881374256) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132506789388489) (lf 3506545))) (node (node (node (lf 110512261111943) (lf 8855211858086892765208) (lf 110512261111943) (lf 110512261111943)) (node (lf 4228177935) (lf 140751649669156) (lf 4228177935) (lf 4228177935)) (node (lf 101553901283135817486237712) (lf 8560172045895129923620) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141303419347153)) (node (node (lf 14026940559) (lf 100066832859176) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651826838) (lf 6272631650169745866760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 140749300006960) (lf 5973385289) (lf 5973385289)) (lf 17249034485)) (node (node (lf 1532059) (lf 1572928) (lf 1532059) (lf 1532059)) (node (lf 1581121) (lf 8707628892800135020558) (lf 1581121) (lf 1581121)) (lf 7852597349) (lf 3178821)) (node (node (lf 128104447402149) (lf 131955086458956) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 104465953177656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235) (lf 7526956208386795044880)))) (node (node (node (node (lf 1204363) (lf 94567664025616) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 14966439950) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758980293) (lf 114362363281476) (lf 13758980293) (lf 13758980293)) (lf 132507057823949)) (node (node (lf 13624500363) (lf 8855355973274968883224) (lf 13624500363) (lf 13624500363)) (node (lf 35737416572945) (lf 1062965522348212272) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855378520966094717072) (lf 1153049059096592422) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2007157)) (node (node (lf 10268876933) (lf 113260972589096) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184537) (lf 8707628889501600137224) (lf 136902151184537) (lf 136902151184537)) (node (lf 761931) (lf 1153025970560024632) (lf 761931) (lf 761931)) (lf 3162371)) (node (node (lf 1315106069726691365) (lf 1835104) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 117111747322053) (lf 104464611000356) (lf 117111747322053) (lf 117111747322053)) (lf 7449944167) (lf 3375445))) (node (node (node (lf 13221666949) (lf 8855337954478412857360) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 14161477688) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 8560036937906308562980) (lf 113813078204559) (lf 113813078204559)) (lf 131957436235982)) (node (node (lf 1171471) (lf 8855193846986918133790) (lf 1171471) (lf 1171471)) (node (lf 1080969475564863632) (lf 140752455336016) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 134704470204565) (lf 1044928579018129450) (lf 134704470204565) (lf 134704470204565)) (lf 1117028513516142774)) (node (node (lf 12282224791) (lf 112161729380396) (lf 12282224791) (lf 12282224791)) (node (lf 855786745484361882) (lf 8707718961494147710984) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794719) (lf 1062977062656868412) (lf 794719) (lf 794719)) (lf 3424537)) (node (node (lf 126456052383911) (lf 8265060181606887161914) (lf 126456052383911) (lf 126456052383911)) (node (lf 13893165191) (lf 96768432144426) (lf 13893165191) (lf 13893165191)) (lf 66528037642281) (lf 3309923))) (node (node (node (lf 1122313) (lf 131951059927056) (lf 1122313) (lf 1122313)) (node (lf 7449485355) (lf 2097375) (lf 7449485355) (lf 7449485355)) (node (lf 53331750412305) (lf 8560118002699601379364) (lf 53331750412305) (lf 53331750412305)) (lf 132507192107241)) (node (node (lf 927828394254614662) (lf 8264979101420431556638) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091751) (lf 96766150443016) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 8781713122063677227050) (lf 1728711) (lf 1728711)) (lf 136904835801273)) (node (node (lf 828746454143238280) (lf 109963645616186) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576148511) (lf 130851414065166) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214564909264) (lf 8781713142954398154832) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359031)) (node (node (lf 26940786647049) (lf 8265069196502723313736) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 114361021104176) (lf 114912455614601) (lf 114912455614601)) (lf 136905372803273) (lf 3342709))) (node (node (node (lf 110512261111941) (lf 105563317338136) (lf 110512261111941) (lf 110512261111941)) (node (lf 11142328850567661928462) (lf 1004403883113906214) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 123709085573321) (lf 8707908128071660404772) (lf 123709085573321) (lf 123709085573321)) (lf 141303419314353)) (node (node (lf 11879456905) (lf 112161460944936) (lf 11879456905) (lf 11879456905)) (node (lf 66524816023607) (lf 7010501413119470108680) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 8560226095687728234544) (lf 8120967257) (lf 8120967257)) (lf 140754267570412)) (node (node (lf 12550627475) (lf 123158724870216) (lf 12550627475) (lf 12550627475)) (node (lf 35738222010417) (lf 882783596854083598) (lf 35738222010417) (lf 35738222010417)) (lf 7315693637) (lf 3342661)) (node (node (lf 101716168335497) (lf 8855446074954330406990) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 130854232637496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987) (lf 83572547584016)))) (node (node (node (node (lf 4630585349) (lf 109960827043856) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431499) (lf 1004407180038225934) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906513101) (lf 130855843250256) (lf 15906513101) (lf 15906513101)) (lf 15906676941)) (node (node (lf 1679499) (lf 113259898847256) (lf 1679499) (lf 1679499)) (node (lf 106114751766697) (lf 1044957721445335096) (lf 106114751766697) (lf 106114751766697)) (node (lf 696403) (lf 7231916403891613597738) (lf 696403) (lf 696403)) (lf 16712114419)) (node (node (lf 954846693886673028) (lf 136350717116456) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1116998273120780440) (lf 8560081958509419560968) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2056415) (lf 1153035866164822072) (lf 2056415) (lf 2056415)) (lf 3514795)) (node (node (lf 94569275629700) (lf 7084387493895012302902) (lf 94569275629700) (lf 94569275629700)) (node (lf 117111747289221) (lf 130852890460196) (lf 117111747289221) (lf 117111747289221)) (lf 16577798375) (lf 3359063))) (node (node (node (lf 2617319431) (lf 8265060158517142978576) (lf 2617319431) (lf 2617319431)) (node (lf 59927477755949) (lf 14161526846) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092566125297806) (lf 7231889378995314442276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946257)) (node (node (lf 5301854223) (lf 102265185058846) (lf 5301854223) (lf 5301854223)) (node (lf 133603213631667) (lf 140753059438696) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098995421161226388) (lf 140748897353770) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13872496543862660726840)) (node (node (lf 31337759285257) (lf 116559775957036) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126002723126591642) (lf 1153029265873731592) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827023) (lf 140753326932028) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 1384489) (lf 9150593969139103825978) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 104465013653546) (lf 57729796874311) (lf 57729796874311)) (lf 108807751456828358694338600) (lf 3342697))) (node (node (node (lf 40134926082057) (lf 7379409281792660979736) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600049) (lf 1004403882979688484) (lf 7449600049) (lf 7449600049)) (node (lf 44535388905489) (lf 936838887815741476) (lf 44535388905489) (lf 44535388905489)) (lf 141303419363561)) (node (node (lf 44533509398543) (lf 9150485867354883948574) (lf 44533509398543) (lf 44533509398543)) (node (lf 135802102669479) (lf 104462731952136) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023647) (lf 7674674293757002055728) (lf 2023647) (lf 2023647)) (lf 9187586568371679461560)) (node (node (lf 972878684850667656) (lf 123157785346106) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115691405471) (lf 6789140487533087719438) (lf 106115691405471) (lf 106115691405471)) (lf 1925349) (lf 3350935)) (node (node (lf 57727112224777) (lf 116561655005256) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 134152230699056) (lf 114912455598217) (lf 114912455598217)) (lf 9150666052579048063176) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 131951596797976) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 1004407181917274154) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573265) (lf 1153051257985663012) (lf 123709085573265) (lf 123709085573265)) (lf 8892402629997261095088)) (node (node (lf 1204243) (lf 136350717116456) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 1153011673687425032) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 8781695110963702595632) (lf 8120901657) (lf 8120901657)) (lf 17181868268)) (node (node (lf 1302559) (lf 113263388508236) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 7674728318260832927758) (lf 141300197744825) (lf 141300197744825)) (lf 6778560549) (lf 3457353)) (node (node (lf 97318121808009) (lf 136354475212896) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980235) (lf 13959299132) (lf 13758980235) (lf 13758980235)) (lf 15772246187) (lf 9150296708473952649232)))) (node (node (node (node (lf 1122437) (lf 136349106503696) (lf 1122437) (lf 1122437)) (node (lf 128654404575370) (lf 14966620196) (lf 128654404575370) (lf 128654404575370)) (node (lf 100949364644900102929465414) (lf 130857453863016) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7584211023)) (node (node (lf 1417361) (lf 8855446045267516456984) (lf 1417361) (lf 1417361)) (node (lf 132503030833297) (lf 129756532932668) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 8707664936990316838954) (lf 1744981) (lf 1744981)) (lf 16443547861)) (node (node (lf 3691241495) (lf 1409068) (lf 3691241495) (lf 3691241495)) (node (lf 1531963) (lf 1153022668803866632) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 1062953972912341052) (lf 1728667) (lf 1728667)) (lf 3375377)) (node (node (lf 125355869642884) (lf 116560447045686) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026937276696404100) (lf 101166210285606) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040911047) (lf 3375457))) (node (node (node (lf 11208302727) (lf 8265069165716397735952) (lf 11208302727) (lf 11208302727)) (node (lf 11611234469) (lf 14161674320) (lf 11611234469) (lf 11611234469)) (node (lf 44535523156041) (lf 6789194542823244169252) (lf 44535523156041) (lf 44535523156041)) (lf 62129856716849)) (node (node (lf 113809185431687) (lf 116558836432926) (lf 113809185431687) (lf 113809185431687)) (node (lf 133053390676114) (lf 6272532570977943535624) (lf 133053390676114) (lf 133053390676114)) (node (lf 581655) (lf 7674728333653995716650) (lf 581655) (lf 581655)) (lf 141303956299961)) (node (node (lf 84628054252196339615170568) (lf 105565330604086) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564735) (lf 90169483231246) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 8707908142365311565886) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)) (node (node (lf 57727112241189) (lf 109964048269376) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 129753781469226) (lf 57729796874249) (lf 57729796874249)) (lf 136904835915977) (lf 3162479))) (node (node (node (lf 92918464454791) (lf 7527028270378879615000) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449436199) (lf 950373881590972452) (lf 7449436199) (lf 7449436199)) (node (lf 62128917192777) (lf 8560145024297365651492) (lf 62128917192777) (lf 62128917192777)) (lf 132507191877809)) (node (node (lf 10035389090457605750792) (lf 9150666011339979096094) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7010591510958326464662) (lf 129751499767816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 855780690384879664) (lf 2023575) (lf 2023575)) (lf 2056427)) (node (node (lf 3959676955) (lf 109964048269376) (lf 3959676955) (lf 3959676955)) (node (lf 864796144299327646) (lf 8707601871202370748430) (lf 864796144299327646) (lf 864796144299327646)) (lf 1990891) (lf 3473729)) (node (node (lf 57728185999369) (lf 8265069198701746569292) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013001) (lf 114361155321906) (lf 119311039013001) (lf 119311039013001)) (lf 9150666052579047833768) (lf 3187075))) (node (node (node (lf 7379454317793767399558) (lf 8855274908481676066840) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7583834161) (lf 1004403883784994864) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353741) (lf 792724797909237798) (lf 132506252353741) (lf 132506252353741)) (lf 7986913395)) (node (node (lf 10403111059) (lf 7822284270745919422504) (lf 10403111059) (lf 10403111059)) (node (lf 106115288719529) (lf 8560036922513145774088) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368537) (lf 1153051258790969392) (lf 14564368537) (lf 14564368537)) (lf 17248952545)) (node (node (lf 10551960982613777367054) (lf 136353133035596) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140750441922744) (lf 9932603412) (lf 140750441922744) (lf 140750441922744)) (lf 15638241445) (lf 3457357)) (node (node (lf 128104447385737) (lf 1004392885984198664) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053955576194228362) (lf 16375513148) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 13429734148749317144620) (lf 7527028265980833103888))))) (node (node (node (node (node (lf 1204357) (lf 7600833256674315042832) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 1044957718224109576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249124504285802504266) (lf 129755123646526) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 15906726093)) (node (node (lf 1663115) (lf 9150485864056349065240) (lf 1663115) (lf 1663115)) (node (lf 35737416605713) (lf 1004410480854859824) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178546321) (lf 855775192826740774) (lf 132505178546321) (lf 132505178546321)) (lf 16577880243)) (node (node (lf 10268876947) (lf 8265060171711282511912) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297241) (lf 7231889363602151653384) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564270233) (lf 855785088431390776) (lf 14564270233) (lf 14564270233)) (lf 141303956119745)) (node (node (lf 999903581552427150) (lf 123159530176596) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 55531042086981) (lf 96768029491236) (lf 55531042086981) (lf 55531042086981)) (lf 16443547813) (lf 3457359))) (node (node (node (lf 1351813) (lf 9150449830861283524624) (lf 1351813) (lf 1351813)) (node (lf 33538393350187) (lf 14966718512) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912858300559) (lf 17181868148) (lf 114912858300559) (lf 114912858300559)) (lf 131957436268774)) (node (node (lf 13758734469) (lf 7600815249972386922526) (lf 13758734469) (lf 13758734469)) (node (lf 864788446778294416) (lf 1071972722542493758) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 134704738771141) (lf 855777391849996330) (lf 134704738771141) (lf 134704738771141)) (lf 16712130743)) (node (node (lf 10671546515) (lf 9150485875051465343020) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 1071931485487333384) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 1044949469739221052) (lf 6510321749) (lf 6510321749)) (lf 3293461)) (node (node (lf 127004935774343) (lf 105565599039546) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503794375) (lf 129753513033766) (lf 15503794375) (lf 15503794375)) (lf 1908841) (lf 3514795))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (node (lf 15906218149) (lf 15973638254) (lf 15906218149) (lf 15906218149)) (node (lf 62127843434569) (lf 7010564478907416199204) (lf 62127843434569) (lf 62127843434569)) (lf 13577312605488510795824)) (node (node (lf 927820697673220230) (lf 8264961087021922041886) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101717107957927) (lf 90169080578056) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 8707800044979138199594) (lf 1777863) (lf 1777863)) (lf 136905641238713)) (node (node (lf 101715094446217) (lf 131953610063926) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356211743) (lf 114358739402766) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709958062288) (lf 1153049061109858372) (lf 123709958062288) (lf 123709958062288)) (lf 3162407)) (node (node (lf 57728185999399) (lf 7600977402648716738632) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 11811651632) (lf 114912455614661) (lf 114912455614661)) (lf 136904835899593) (lf 3228021))) (node (node (node (lf 84122371432581) (lf 94568200896536) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449600039) (lf 140752454975524) (lf 7449600039) (lf 7449600039)) (node (lf 114912858317001) (lf 8707745998485074772004) (lf 114912858317001) (lf 114912858317001)) (lf 141303419347121)) (node (node (lf 97316511015049) (lf 102265856147496) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653868811560468630) (lf 6493992579054663139336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 8707718983484380266544) (lf 8120901717) (lf 8120901717)) (lf 17249034477)) (node (node (lf 10671579283) (lf 112163608428616) (lf 10671579283) (lf 10671579283)) (node (lf 35738356260921) (lf 792711603769704462) (lf 35738356260921) (lf 35738356260921)) (lf 7047258181) (lf 3195205)) (node (node (lf 101716705222823) (lf 136353133035596) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560226109437932765320) (lf 114361557975096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603) (lf 8264825971336519286800)))) (node (node (node (node (lf 80273610948740) (lf 100065222246416) (lf 80273610948740) (lf 80273610948740)) (node (lf 8560118009301034123400) (lf 1004396184921784334) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906480331) (lf 17181474884) (lf 15906480331) (lf 15906480331)) (lf 132507057823917)) (node (node (lf 1187979) (lf 9150503878454858579992) (lf 1187979) (lf 1187979)) (node (lf 62126769446953) (lf 1071979318672736304) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855446076609906966672) (lf 6789194546121779052586) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1675405039932162148)) (node (node (lf 14295441557) (lf 116559507521576) (lf 14295441557) (lf 14295441557)) (node (lf 136901614182553) (lf 8781415865796572561416) (lf 136901614182553) (lf 136901614182553)) (node (lf 761883) (lf 8560226100085774745656) (lf 761883) (lf 761883)) (lf 3318163)) (node (node (lf 10773348923201055662084) (lf 136355548954736) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 125908377215173) (lf 114360215797796) (lf 125908377215173) (lf 125908377215173)) (lf 7047274535) (lf 3391829))) (node (node (node (lf 13221798021) (lf 9150485859658302554128) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723179) (lf 14966784056) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717199) (lf 1153012775078117412) (lf 131405532717199) (lf 131405532717199)) (lf 131407344877774)) (node (node (lf 2080514063) (lf 9150341752166807830558) (lf 2080514063) (lf 2080514063)) (node (lf 1080969475564830864) (lf 1062977069569114216) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1098997070630109380) (lf 1062942977796046890) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2039929)) (node (node (lf 12282159239) (lf 8265069181109560524844) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 8781505937789120135176) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778319) (lf 140753058463804) (lf 778319) (lf 778319)) (lf 3473689)) (node (node (lf 126455112851590) (lf 112162668904506) (lf 126455112851590) (lf 126455112851590)) (node (lf 15503777927) (lf 97867943788586) (lf 15503777927) (lf 15503777927)) (lf 62129453998121) (lf 3178857))) (node (node (node (lf 22541666230281) (lf 136349106503696) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288653839) (lf 1004393987374891044) (lf 3288653839) (lf 3288653839)) (node (lf 62127843434513) (lf 8781478931584518651940) (lf 62127843434513) (lf 62127843434513)) (lf 141303419363565)) (node (node (lf 1187857) (lf 102265185058846) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 97865662087176) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023635) (lf 1153051258388316202) (lf 2023635) (lf 2023635)) (lf 9445854497302812360920)) (node (node (lf 972861642219094152) (lf 112162668904506) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341791) (lf 134149948997646) (lf 4228341791) (lf 4228341791)) (node (lf 942183) (lf 8781713156148537688168) (lf 942183) (lf 942183)) (lf 3424567)) (node (node (lf 57727649128485) (lf 8855365006862502707272) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 127555160834096) (lf 128106595147913) (lf 128106595147913)) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 112160387203096) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 1004407181648838694) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 8781695104366632828964) (lf 132505178595529) (lf 132505178595529)) (lf 132506789224625)) (node (node (lf 14026940553) (lf 116559507521576) (lf 14026940553) (lf 14026940553)) (node (lf 31339772715033) (lf 7231862342004387381256) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 8707800048277673082928) (lf 6510288921) (lf 6510288921)) (lf 17181917428)) (node (node (lf 12550627467) (lf 131954818023496) (lf 12550627467) (lf 12550627467)) (node (lf 1441187619047702584) (lf 936826793187835918) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693605) (lf 3293511)) (node (node (lf 128105521160359) (lf 123159127523406) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302231115) (lf 17181376568) (lf 5302231115) (lf 5302231115)) (lf 16040943819) (lf 6198817656675055681552)))) (node (node (node (node (lf 2483200005) (lf 112159850332176) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 1071979316391034894) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906480325) (lf 134154378182736) (lf 15906480325) (lf 15906480325)) (lf 15906676909)) (node (node (lf 13758734475) (lf 8855392002071987912728) (lf 13758734475) (lf 13758734475)) (node (lf 132503030833321) (lf 140752455139384) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745107) (lf 8560081977201117233194) (lf 1745107) (lf 1745107)) (lf 16443662549)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 1116994424628641944) (lf 8707655911099364409352) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1826971) (lf 8707908139066776682552) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 125355869667493) (lf 102266795671606) (lf 125355869667493) (lf 125355869667493)) (node (lf 1026937276964864197) (lf 17181212708) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15638257863) (lf 3424599))) (node (node (node (lf 4765048839) (lf 8855355968876922372112) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 14966833214) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125265038) (lf 7674611236765148987428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856946225)) (node (node (lf 87420906365067) (lf 105563719991326) (lf 87420906365067) (lf 87420906365067)) (node (lf 102266796662930) (lf 1071986467847127148) (lf 102266796662930) (lf 102266796662930)) (node (lf 729159) (lf 8560145027595900534826) (lf 729159) (lf 729159)) (lf 13872496542763149099064)) (node (node (lf 10330428896601853558792) (lf 123156845821996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026797) (lf 8707800026287440527368) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826975) (lf 8707746012778725933118) (lf 1826975) (lf 1826975)) (lf 3408159)) (node (node (lf 26940786663461) (lf 123157785346106) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 107763548586026) (lf 57729796874309) (lf 57729796874309)) (lf 136905372803303) (lf 3178861))) (node (node (node (lf 79791760605864921497911300) (lf 86871619387416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485327) (lf 116009483075620) (lf 7449485327) (lf 7449485327)) (node (lf 62128917192781) (lf 1044925280483246116) (lf 62128917192781) (lf 62128917192781)) (lf 132507192074417)) (node (node (lf 44533509398537) (lf 112160789856286) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642841255) (lf 107761266884616) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 8560118009296671146032) (lf 1826967) (lf 1826967)) (lf 9445854497302006923448)) (node (node (lf 972878684850651272) (lf 131953878499386) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115691372703) (lf 738668408241160206) (lf 106115691372703) (lf 106115691372703)) (lf 1990885) (lf 3375425)) (node (node (lf 31339370061833) (lf 8855446071655795523656) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502109321) (lf 17181311024) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052579048063144) (lf 3473785))) (node (node (node (lf 6198790635083801870468) (lf 136349643374616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362477609) (lf 1004417077522071594) (lf 4362477609) (lf 4362477609)) (node (lf 132505178595473) (lf 6494019617145101828134) (lf 132505178595473) (lf 132505178595473)) (lf 9445818464106941382832)) (node (node (lf 3422724115) (lf 1376296) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 6494001586253917896712) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272277) (lf 1153049059767681072) (lf 15101272277) (lf 15101272277)) (lf 17249018097)) (node (node (lf 10551960965571011592206) (lf 116561923440716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744817) (lf 8560226076996030562318) (lf 141300197744817) (lf 141300197744817)) (lf 15906709733) (lf 3375437)) (node (node (lf 128104984289445) (lf 136355548954736) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 15570108476) (lf 15772278987) (lf 15772278987)) (lf 9224444023324234301610) (lf 86871082516496)))) (node (node (node (node (lf 10000343173) (lf 1179664) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578930204810) (lf 14966636582) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 100948774286038799349235726) (lf 134155988795496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13503521126143666995278)) (node (node (lf 1679505) (lf 123155503644696) (lf 1679505) (lf 1679505)) (node (lf 106114751733905) (lf 17181597756) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327135043605) (lf 1153019372550635562) (lf 64327135043605) (lf 64327135043605)) (lf 1117027414004498644)) (node (node (lf 10268893331) (lf 102266124582956) (lf 10268893331) (lf 10268893331)) (node (lf 34638710399027) (lf 882780298319200264) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 140750239547452) (lf 2056395) (lf 2056395)) (lf 3440913)) (node (node (lf 3691323431) (lf 9150593966940080570422) (lf 3691323431) (lf 3691323431)) (node (lf 1026937276964839556) (lf 11140562982) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040911015) (lf 3408225))) (node (node (node (lf 13355786375) (lf 8855364976076177129488) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 14966980688) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 792723698397610020) (lf 53331750412365) (lf 53331750412365)) (lf 62129722695761)) (node (node (lf 113810124972175) (lf 123155906297886) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 639585917903945736) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 8560172049193664806954) (lf 974871) (lf 974871)) (lf 136905775456441)) (node (node (lf 10330573028832560988168) (lf 109963377180726) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244535) (lf 96766553096206) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348696) (lf 8781695118660283990078) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227941)) (node (node (lf 31339370061863) (lf 112163071557696) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877828) (lf 134151828045866) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 8855193843688383250456) (lf 110510650499207) (lf 110510650499207)) (node (lf 4228210703) (lf 1004417077119418404) (lf 4228210703) (lf 4228210703)) (node (lf 53331750363153) (lf 8707718976887310499876) (lf 53331750363153) (lf 53331750363153)) (lf 141303419347177)) (node (node (lf 1225023082331250696) (lf 136350046027806) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 9076653869361651925158) (lf 134149546344456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002143725928598) (lf 882802288551755824) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2056379)) (node (node (lf 1302683) (lf 112163071557696) (lf 1302683) (lf 1302683)) (node (lf 105565935583390) (lf 747675607495917582) (lf 105565935583390) (lf 105565935583390)) (lf 133056612319460) (lf 3506497)) (node (node (lf 97318121824421) (lf 8855365009061525962828) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 127555295051826) (lf 128107132035209) (lf 128107132035209)) (lf 9150666052578913616040) (lf 3219847))) (node (node (node (lf 7379454317793767399556) (lf 9150422813661565763608) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703057) (lf 116010288382000) (lf 7583703057) (lf 7583703057)) (node (lf 123709085556881) (lf 8560081975002093977638) (lf 123709085556881) (lf 123709085556881)) (lf 7852679219)) (node (node (lf 12013723795) (lf 8855301938875533361192) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 1153012773199069192) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272265) (lf 1153052358302613552) (lf 15101272265) (lf 15101272265)) (lf 17248952513)) (node (node (lf 105014032031887) (lf 1671244) (lf 105014032031887) (lf 105014032031887)) (node (lf 140750441922736) (lf 17181081620) (lf 140750441922736) (lf 140750441922736)) (lf 16443613413) (lf 3490125)) (node (node (lf 101716705222793) (lf 1004393985495842824) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679437) (lf 2097212) (lf 1679437) (lf 1679437)) (lf 110016382146554406048989228) (lf 8264898028930557345808))))))
set_option maxRecDepth 524288 in
private def p21186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46409d4e81836e2f1272dc4971cb5202e027813e8f03077457a476389b6053a391c5dd18411c7e3b18722826f04dc396871e851b1f8c3c04141851e0a344054137828212e409b45458dfa1512259c497096538ce24b8e329be3125c6f847c18f861f0273fc6a50b6e1b3a73ec38f095d39ee37a8e7b0da512ce34d84b29aeb31fc0ee8d749cf7182c3008e3a9cf31bdc7094df98a6237e26fbc34302320dbc6fb8e0685bf13d416f47318212003a16fc13b0e621aca16ec2dd09ba0b7a73bc10f1ceb049427e81509ce705e4738cdf706e139be21580c89cdb01c46c24e6b8a661c2472b4e6980ce016c0074e678dfe0a941c040b78a6e057c0c080bb016e03a4706814e9b47125c6d14e658a0e0542731c01d01551d363f1874c9cc302040074e5f87421e563f187950981397670b83709cb713f425945458a66120c27f85448ec31d8c3b04e119c2204ea3c3c7c30f0d3966028813e9caf12242a54e558e021522729c4f10b561ad2728c35306f538660af8e188a7713ac22e853a9c9f12642924e4d9aae003a725c05b1c93023c7064e4788ee10da722c6a70da5390e30086dd0dd9359e29b8d669c4713ac22f853c9acf0d546b347a58eae1d7c3f187a70e6a1e94711817888ff11fc2a34e418a461bba3a7c7d50e9d38fe09d8e3d8f421cb63ea872c9c771a94351855e9bf337e40bc4e398dbe1bba3e7c7570ebe1f8c3d387350f4a05e4287853e8f8f1a3c3a887cf0f8d38de08d834d1c6d386e70d87349c6f13bc296815d1c4e05e2314c42b0c5138d624b84b29c670e342574e31823a381a717cbe506da2f22716c497095d38ae3d387a49c5303ec15b4e279ae204ea712c1191c0d01fe1d484de80fb01f4001807e9c4712e429f4e218b4e0ba436b4e1f84fa0dc270ec50902a1386e3f1879c9c3314dc1ab812d030538062848e00817704ac05d416982d202dc0c04e0589d212547024e178f4a1e9c3af4e158a0a173436b47078a6614043834e138c221bc2708c10302e5383e08781729c1b0434083800e9bfb14cc6fe4e0b8a661522704c3a507d5381e298834302ba05e2383c7070a910f161e2878f8f1e1dc63f087708f231f543c84d83892a138c2528d831ac53816252813b0e571e3c3f0872a9bfb14046fe4e0382420542700c12502a137fe34a86990abd37f637c85489bf71e943d387d89bf30dbc6fbc7350fc61d5a493c533124d37d600d818e9be713e42584df1871a12c22d1c5a30b42137a6f0c5f10c4d1f362d187cc8e97137c2d18de08e631f643d387308e7b1d2c39e4def8aee175a6f6c5770c35370e2f580850482087a386c5990e191cfe6e1873e9bd7141426f4de98bd6086a6f3c59903d636e23dfc04109bd1d4e3df87529bcb164c3134de38d4e14142e986d49bc301240d74ddf8d060aea6eec68905751dae3cd876a9bb71d1c39e4dd9881e14926ebc3a707d5375620685249ba708e46e8c0850431371e3198dc68f5718cc3d54dcf8752003a6e6c49f0715372e00582ba9b9315cc0c64dc78bc217f26c8c4f909bd1f3602481b08e2300b46c846d98e221f32368c6d109921b626e2c16f02da003a386c0430365000638680009b871f3c3a84dc18be614923e5c417073d1d2e3ee874a8e6704fc38bc7170e651c3e34881050e1e1f2a3d5c5e10b1a17f42a887b70fba1eaa6dfc57d033536f62c1819a9b77012426f47c98f7e1f226dcc043035d36de2c381969b4303ec6d047478fba1d1a6dac02f0b12066a6d9c5e70bd214926d8c55f001e06a42af800f0d5636be09782e49b5b17ac10e4dab800a06726d4c16506611c9e017858907350e76017858907391c3e38787269b4f15f40cb4da58d4e0b8c26586d49b4713e425947698f9e1da26d0c68305792c3e0f98194960b00bc2c481988f731ee4562c7cf0e7d2b062b7801703252af62f8821c924f13dc2a348e38e3a032e3f187348193032400480ca91ab0b1418a48d391c616bc49348ad811a14923ebc55f0c46186a3bac7750fae2b1412f8b0e8faf09ac1308abc8eeb2c145608263165d1c561b887d30faa1d6a389c8ad114a23542d688d2827b1f5c3ec87130e2a1dd439883c3097a04f246ec7c30ee922be29984ff090a151a05dc0bb1af522b646e88af0b5622b246ec5af0b6223722efc66b0bbb177c2a985dc9b3f19c41574d9d838606dc5784d9b8a66140438185489b3314cc23483f3086535ee0af8180950f14d46bd4a85950e2a1426f4d978be608726cacd950c8a190c68b4d9599ae18fc66c46259b1a18926c9c33507db1b8c370855e87cf0fb426383e69b2312b42c2839e9b1f16240ce4d8d8bde17b42924d8b87ee14942f684389b13141c0a94d8782c2058c0074d858a0e05526c1c79f1b031f843c74d7f87de10126bec3f908711e2638a87889af70e9421b4d798dbe1bca6bbc3f3083135d657b8b11038e2c52316c5f1044118ae31685590c5535ce09f8d718e6a1f8c3944d6f860e14240aa432f843208740abc1650be617d4292414d82ae132c0a6432d865e148c1964d6d824e059c0c44d6b8ab2154c04f809d0c3535a630486170abd359e0b581829acb13d417986b29ac714b427185270a7d35860af81829abf21dc4b182eb12913576296846309de150a6adc5290a5a11646acc4ef0a75355e04180870a4935562aa8d53805606726a8c0fb0575) (ReplayFast.packedGroup 6 0x3da437480f51c5206d41b98375067a3d845e08bd717c2309c5cb8227064619fc15885730e7a063275bc6f51d6e1a7c04f85530b0e15e42c280c70366082c20c84671de93da62c18f689d6f1bd434f85530b0e15e40d9824904163adc0554f678612045417e8f6306163d9a7b4c24703393d9e1ba86f10dde15fc34f800b0ab606cc7b2cdc306e60dd45e08bd704962eaa7b1c30902ca1b7c0128115001a03ec198833506ea3d4c3784f6197e20dd45ff4f5f870a128a4cec6a1133937ee6fd853c8d0f1a1c6a84f5d8d0635427adc3311b2e0cb27acc00504393d5e36f86f11ea60cd27aac4730a953d4e1208dac9ea3085c2af4f4f8306049c7a6c02502290b7e08d82de9e971a844a5447d88fa152a7a4c4ff1c153d1e23185409e8b01d418181251b0937ce1c881131be53d0e3088d768faf1bbc37a851f0db618443eb4f3586021a9c79a4f419c363cca3ebc7d7086135c67708d711df93cfe00280789c8b0c04722440389ca100a79ec5770de93cee13f80dc90170bec4054f39810a087279bc2bb001a001c0554f358e0a3852799c5270a793cc670d8d629e5f0d44057817c9e5b358c795c34d02ba1e740658ec49e5314941998f278bea023410e4f25869e05ea791c5831e43009c0ce45cb8b82172c2af4d83809e360a78fc76d0e893c762c0839a87630ec426f4f1b81623b7a3bec4a10efa10223ecc52b1afe1df4250476f8ede1f6278cce2b0a7d3c5e1d284309e2b0184091814e9e27184424086789e2300a41cc4f0f89ba054220ec3a108393b5e29384e308a20e1476b4f0d817a003a785cd8702e535de2358d769e1301bc0a64f07824205a405d8e0c9e0b0ad43454f038b120e7a780c4dd02a93bfe09081549dfb0d340ae8ec49df7048c75e40b7824202da77cc5e50c35362e1c68d8a9def147c3794ef58072029403c43c5870a14ac1e284a29de700a41cd47dd8e5a1f72778c0c31af53bbe04080aa9ddb13fc2a343c3874202c41e187dc9dd704b46bd43c38ee60f0a774c1a50d5616922e4c5d30b920e6a3c3c1650dbe3ba239dc7870e7501fe020807e9dd31bc437785250afe17a430d4ee79aae02aa2a6c4f70a993b9600f80788fbb1ce43c287dc9d3f1a3474f442f9b1a10bc1fe4e8f85e63a3a73fce7f1dc73a6c3774ee182360bcc09f4edf8742107a76ec02307311f7e09787de9db71404381854c9db3032c3ce853e9dab032c0bb4793894636043cf853e88070e1425184030efb1df43c940e58176039404780991da93b5e2518d810f3e14f23c7c52b070a1e3c25147898f121f1276acd7b1da7049c0074ed189de150a6e3c5050ba6371c1f44ecf8b0a0e6a766c3f308613b2e28085469d93144420f4eb582ca05ca758c127020136be2cf81b28aa32b140c543a387461542392c1a31b5d000600087249c8f1e842a14e2381961e742a14df58dbe0cc220ec3ef0839371e26c86d49b3b00b41cd4d8f8d4e1b526c5c3a507c5360e1778eb08fc7007c01184b08fc300fc26f47df8252003a3eec52f1d6912be24b84ae8faf17943eb47cf8a5a1f3a3d2c52d0f4904f6279813c8fab149c6c147d38a6a362a3e1c0271b1d050614081408f7b14d472347b58a5a388a3d6c5751be91e9e2b18dc68f3707046ce417b8a6205ea2a1c52d0a85107e297841e894b125425244a1892a12822a0c52d0a8105de298817682fb14c40be44238a5e108a20ec52f0839108629784208edf1e9c3b747678fbe1d9a3bec7c30ef91c863e1872089831f5426047998faa1f4a3bcc7e10ef11d263f187488eab1d543da476d8eaa1db21d1c79b07451c663cd871880031f7400047978fba1ef22a8c7ad0aa113063cb84c08edf1e6426043a38ede0e8a763c58f034114ee296853a9d8b04740bcc53102f114f6296853c9d87003415e40ff8d0603fc16482ba9c6713e47194ec182be04840c14d658d42359223fc53308fd3a462848e909caf1bf472b4e01860e38026f9c4971be539562998e549bc70c146f140bb8a6e02ea6bdc5371af535f629a8d7c8d1712643454101893604022a5c5330a95151e2998546896b125c25a44b1892e12c2219c53508651536299854c886b14d421a44318a6a10c221bc535086d10e629a84389adf04946b741878a6e061a0c0c5370301060e29b8182830b14dc0c2477f89fe1dfa6b6c5371ad93afe04c808f1d7b003c7068ebb823e053a0c4c5370311358629b8d609d730e9c26f4eb78a6e02ec04780e1001e049c6bd4eb582ee144420f4eb380160452758c11b1ab313bc296813f1c7a3562399c7330f513abe28286f70b9a1b3a756c01d00ed3aae2ad85d69cfb125c34e8e7c9d5305cc089810b1d4f023c0074ea58a6a0e9426f41698a6e05a21e7c3cf09bd1dfe29984790a8d1dc63d3877e87830e846bf83c10ee21de23c7c78f077d3a8e1f383e50af2165c2eb453f8a5a14fa750c531023205e274fc1031c693a7625c87349d371b7436d855e9d33148c37947738faa1dca74bc60b0c02157a2a4c5330dfa152274acdfb0d693a4e30886f49d231a9c18386d69caf14cc72b4e8f8d421ad2251c49509453a3629b85030a9112be2578e33071e186a739c5311ce51cd629883710eae1d6c3f187d50e6a1f4c0bc84bf0d693a2e2d685b112493a261c28d469d0f0a3438e44b389f612ca742c385077d39ee37b8e7a9d07)) (q (ReplayFast.packedGroup 6 0x13f42588e350b0a026404f808f073601c477d814e9dcb02141104e9f804615ec1ec839a9a23344466a86411a1d30766118bd30c823072745c10f0961391e152837e95ef16042c286f495c723cc2d588ea895312a40e781c303b62b8a254c4a903aa06f457b44a989522b9a719ce33195a315c1128ce09c6738cc1138231187138ce621822b192d24e656d8ba503762e42469c8e11d16234c49c4e11837a06326fdc0c9009537c607180f10865332e6978ccb045631c26c5c64d1bdd359620a848e9883324c620822b19b932ee65d8d6518be08d46294d65846208cc68e4cbb9882339c11b8cdc92f70c8c65d481d8e3e1ea240bc4e31e81205601381948fd300dc18b47e580020c5a3ebc21317811ca66fd86b48953072461443b589da16b474a853e86e707d40ca42df8b06354a0adc583032d04ee27b8e0a80d301a422c8463111901a63f484570fc90006184887905fa252c0348001118501a608d80371d3e2634277830b05d2057c034850b103a362c2a187a10e5a3842034c03702b60dcc08d8e9f131a13bc1748d650f4214fc16f85291e9e040c089813b076a12a40348816895337c404f881486e7057c254817285bf3a7c4c68f6302b613bc01b85431aba356c21d844d05be25bc4b386ff0c223d3c25686f485bf00dc0ad82e91be20e3c4bd89751e9e0a842e886ff074a12b433c86130fad056e74f898d000200dc18582fd05d21ca416f88c102b622ca16fc0371d3e2634394830b05d2057c71982df06e6132c6b08d671af60dd402181731eca12ac37a437382be00dc74f898d0e52033c277830b06120ba408d82df099613e46b0837506e605cc5eb81031dca04ec570872d01ae391a16fc11b09de12c471681030d1a04ec16f872d1b16391a754c5290a793a3e29484570a7901a605d80688e53207c01b80010a16230a296c09900d1142e0af80bb1d510ed6350811b09de14b4394872d0e2e1e843ed853f0a863a3c28583b48187030c060800e9ef703445a8415b9ec6056c45c4f6389de117c02885431c7a3b820adc11b09f237c46b288bb0f42356a0acc679085619ca082c02b096900ce015802f096100067bd800100663dec4bf8e9f131a3d8c71984ed006e0ba42a18df112e6117c04f881e80670c2443c8e9f131a14a47b184ed0a7e000674f898d006e38cc08e8f6309da1274174879d0f42032c3968f79027e0d440088ea102fa056c0ac803300020412719c2fd129535963cc872d1ac937c627c8e331be21a3408182de9ef70c2443c4d8b88761164231845f089a25f44c789711306174427c8d8a9ef313d409d4e9f806e398627b8e5482571dbc6b0815f022604ac73081849acb13d46b28e9f02750b7e35082de9eef35a43784f758b4606ca7b9c4db025610cc7b8c3f9001d3dbe27c8df09edb17a41fe4f6982063ad23cac4f907d50ed61da87949e6315642ea4f2f804a00a425840699b0e3aa202ec06900ba003a796c0271ed13bd604080c69da713bc29f4ec58aae0ae2759c07301e503d62d987550e8900de01b80f513193ac65e18bc706462eb2753c4cb09b60fa272fcf311d8903d64c482fd129603d472f40bd875a02f42194e5f9d6a3d3c4ad8f2d118535c62ae869e92a701cc759494f8dfe384a49fc0271de921ae04c8ea69023059c758477d824e359a3b7c1271ac11d3e2d980570e321eca39bc42b091d10861f784208e57184c3784591823a3cba297c11b023222ca260c12b1da512863b786b487e314bc72f43a39eda26421c3c7990d6900de07a830b06120ba47a7893f1ec61a844a984e7094200dc39542c3870a303a01bc52b092a1c040b9854b1e92148c21d86f10dde17e42bf868d0efa1a7c45c867b0a6204741a68efd0e6e1ce43bc874f0982102420382c3006e16441c383ef07e20e8a395c4a109ce3d3c3808f6f02e6152c7a485230de210544b3886f102e35c445d44a19d6a1c047b781730a963d2429186f10dde105434684e7102221ac4a6894f00a214ac1c28ee10e5612824a9c0f50616254c7b7ce6b0e0205cc291809d013e1bc4377857f0d3e3dae2ae861a92a703d47a788bd0e023d244b58e0b09c23d8c49f80f51d6a0c2440c895310e235c60288d709ec70c2c4c9494382c205ca49fc30b05fa252417e893f12853d3e0af8172927f03d417e8f4f02e6148c49f4f4f8e023d2249fc93f0e023d3c34686ee9e9f152c21d84e70de217e420a89410efb14ac1c2877c969f03445a74eb38ba2121c1f34e378ab61a7a6ccc0031d65309e01585618b0e067207ac3091ec60c2c1b281b501ea3d3c71b87011caa0dfc26384c909fe0a5414f82a1040207cc0f380250ac11cfe613894a8ac33d9c10c854b1e9e045400580c50156366420a862b0de2169474d85610e7e264a613c3510696233a39fcc271ed61cfc7b6c5ab12e51cfe697873f18e13dae4ab821312353d3e0af8f4e9ecf001400681149c6f263417e8f6302060c24174894b10f2256c71b88c29c4f04647138ea09ec300b41cf44a58a5612921e5c3db0796137a2cbc5970b2a137a79ec52709493bd67b486f10dea1b6c75bc5870d3d309e6678c3b196a08dc19d4be18af23cf207ac02501e91cfe115833a8e7b08ac1188c9a86770634158c73f067503d61848115001a058417e830b06ea0dcc0058f670a3e1b6c7b186dd04420d8c07c81811d6e) (q (ReplayFast.packedGroup 6 0x8e47865025898a14920bbc15d02ed408e1d483eaa043160c0ce4f0d810a02aa05cc0b91e19407e10a8332a03b154c0cd501b8b0e066a723c6ff1c8d12d66d184b4a03332d464d82311875405e396880aa02b14d41d28d9082ef0e840bb50138c0a157a808c823201f0d3c750500d86c60dfa7b0c5811ec1402e1d28808a01310d421c83a50925240e4008051120512d639384b49d53116475450079cda01c477d500588a220b27ebc4fd1fad400e1d48fe6a003017c1f544af89f212ba7ffc5291da53ff66a88ddf0aae157430d86f29ff738f47694ff98d1a1bca7fbc7e3029d3f3e7e788ce9e9b02bc22d827d06920dc474ec75d0e42036a323c61d08421e2432344218c3a1082738c003000a0312704c4ff08da3822681c0af06923406738817c995f05741a18e9d0ee12dc60a0828711c105de1f780b102ee1cec20f4b65851e0a2447047c5866e37da3b8c15d068639ca089c10b0226003a204c45b0bf6102432587710f892ade7a68172955f2a34557863b156d2d765b88b5d04562d9264ecc9d1972340c1918d1c993b3404657831f1939340619283211a013aee27e81091d753fd66f785771f593fce74584fd1d9e3f5a77dc4cb1df5176e2aa85590bb53fc608f81009fdf130c26881509e1f13247874fed8246012a7f5c65f1e5a08426a3c3850b62351a3b1c4c70ec53fa61d4804a9f9f0d0c7e74fe787d60f942bd839e9fcb00e400e807a907b116c22b844110793f8e21087890c910f1622985ab0789019e7458fd700ce3b3a7f0c12500de3f7e18181549fbb048c031814e9fb73a2c7eb869d1de53f6628180ef0a8d3f5e0878e349ae315546b84fd589fe11b42a34eb3890e3aca7e9c52103013f462958f5e90b716b42d5885a9f9f0cfc4644d958706352a4fec9fd1f4134466ca8d10901713d440543c589ca0f123c7c4e50f1d229e4538912939f271c4e74f7f88963dfa7c4c1d31f1138462b48e109dc313d47704d8b8b26362a1b9c02106e5359e0908d669f9b13dc2584fcb8a06395273ec4f91cf93dc621b8435075a3dc229dc53b08ba1e8c3e0864a9b23125c6c8442f811610ba0b5c16b03013f261f78f809c5f38bc1b3836917893f1e7e286f29a9713dc716492f9a9233b431b8d4a8f37148c37844a9895224bc3cd8c2d039a2bf2753cea71b090a6614c83809ab3013c6ac4fc58a4605ca194c3290a493f0e77282489f831b7c3784fbf82ca1b7c2924e8b89fa3a2a497c4a9162a310c0dd8c7e902f07dc6d34179902e05e2491ca070669248617c8f78901302e41fc8432900f1a6c71c48058a6a14cc4028807125e11244914807889a117c49048058a6a14cc4048807088a20127deca0714453eee001800901551f2e01485810f952a865338aa104622a4a7d3ca59153208c45414a45944e28cc11a8a449ea7297c53b822b1535359629a85331ac929ce0018005019929c61318aa894c3086410d80051f71293e5198a45046e2872503c0851ea527fe5138a33046228724fec9fd0cda29cc53381bb141527f64ff8a4f14c207244fe49ff94e227fc0de8a0694e306ec0ea8a7094db3e9c5364fb38a2e145429b8fb306612a5626a8533098a199c3758a949f7315540cc4a23943a289c1128a229f6f07440dc89fe9f6b28745228233144d3ece16683609f6316640d64fa986c20cc236cc6d90e893e7e2cc82cd03593a860ae8ea0952b1b543854a5583e23ea2502cf9f14aa28140ea8a9480af015c7d7c7190e853eb62ac861a9f4f3e9c50381cd14c13e9e0e78fa694fb197c6f74a5394fa3eb452981d114053eb60eb81cb13f929f653e8a55039a28127d5c3df00f529b65298a0303aa2a2a535ca6d14fa294c0dc8a6a94db3eac52781cb14d93eae0df81b714a93ea62cc8f97807a06c24d3cf970a6e23441a789a69f4f076c4fe4fa58b3e06b27d1c04303553e867d08a6b140606ec5294fa19f4206dc0e089fc9f4327fc0e68a4e9f3f3e7c0ee81d114c13e7e50381d313f93e3600f807a96572cac7d08f9f14fa06e40e88f8c9f432cac0da8a5314aa06fc0eb8a4f14de27f27cfc1b5036e072c0e68a6d14de28127c6c1b5165629ac5378a02951f00f40d74a79807a06aa537c03d142f16640d74a0f941e285c52781cf14e1285e0e181b714c1283e5298a8b037a29aa486c5150e55229e29a861d1219099e29a8537016602bc453426184c2283c1358a7884c3098412f8a1684ab14dc193835e84a7094c537825504cd29be5378a8284a7285c5548253151d28460d482e284cf09ac1338a111f1a29aa537c25704a228547c68a6e9f3b07a401e8f9b8b3e06ba7ccc53706bd3e5e29b83490682233a0d0c03503413e3e29a85371f1d3e5606780c89f2714d43154f918c7616342d94f8f81c20322799c4e31e653e3629a85370112010c0664b2b96562a5453e81cf14a93e2e2818e0a98bb142436b4b2b96562a2c0e98a529657072c0ec8a6095db2bb40e981d116552bb662e81dd15d93e260e781d516213e1e009818e9f0b1ee42ff46298bca167c32886289f070f54393447f8a0611fa7c0c3a1088a107a4e7c9cf139611144ef49c788ae271a7bfc441088e27224e3c44b08ba271a4e7c43f08a2273a7bec4fb0d3638b27b2c623075610c2275c4eb0a851eae2b187aa9ec712dc25e853d1c3605e2033c4fd00ce04440a74f41821e) (ReplayFast.packedGroup 6 0x117c06f414182822dc45b288009a0303245a84c0f8aea064a4d8cd5707f926ae02180c4883b10f420e493d871a3a2a480c4cd0a49216e42d89cb0b62242242dc5ad0b5624023c4c4690a8d1cbe6f9892502251926324878908450e1e25f83868a632f5c57081cd172d13d617682f910d112860b28eb5013a1b7c0838ffd1f51045e08b872f131a0ffc28184a11fb62622250c72f131a140c250810f1be6216c0b944a1822e2622202c343068e24ea0bbc0f1179d045e08b817712c9045e397898d0a06151c08b82f705da1284174850311ee252c4b98fe1024a207c0a88155020601341e2899108e610144c244a18e5e11d647b8f451295045e397898d0a06151c27a848908ea12144d584e7092a14c44c889730b5624f44a58985022e1a8425044f593621cbc4c68503103e152427a8990936326ac4c685451faa26444c2881f129602c41498347023a34024d5c72f131a140c2a38125135612244c8893d8a06151c24284e7087624f44b949ab903e3d344d544f589ce1cbc4c685030a8e10ec4b984f50fa23da44ad49ab93221cbc4c686fd1f1512861d084a0927b1f440818fd9029d107e1f7841e92531aac75c4921847a3c3246ec2231dcd2036092830302a51f6e0928075060636223c1c043041513d614985ab195d1016295844307de0e1427a87830ef21012397c1770e5e26323b8c4531d091cbe1df88788e2b1c9c49e839a8d671c5435947178bea0ff235bc27b01b5175613d82ed023a340a20fc443083d13d622a83ef1e350b2616484de897713dc71a43bf92ca26c41df88af103d0efe4b289b11a2e1dc436f896505f2059408c83bf103e02740b98ab7123a040c07d828912420cc4396833d181d0efe68b877112ca0be408c84f507fe26ac08189210e5e1c5c46e87db1ba6175404e88310b56114c72986b709761a346ca83be8bab1b7c357880d125217542d585f91ff21ada6e9c96502320ffc4d5810312421cb43ad82f904e5345e4b28d1713630be44d84d17903e395c4c84273869209cc1b84cc38dfa1caa49ec58104912356179893c8c8f116c13f86468fa314ac2d58f5f0f1e360425d87d11ca5175604c8eb502ca027431886df0a66125c493852501e240bc2aa85590bd217d42f785d5066a0ccc46a8d16935713dc79790508ee31dc44ad491b9d3626aa3b8c96505f204643b8827d12ca0be43e2891b103e26c608c89b09237395c04e891a981f1d6c1b84b3581261f7a4f5c22518b522b6456832e93ab1a8417686b2936715dc2ea49b184f6340a4d5c6f10dde1a5c6b449a980e60faa4d2c349069e2692499c027203524963ef904482ef05dc7e5898c921f168c0d8470d840e1c34108490386c60df243ec23d184d21962838fdd001d217e27e810f1c1e3f6c6f9885b9fba361a423c00301552116040840980720312109c2e505ba1aa415e4177a0aa26340bb82130e02395427f86310d5e2114204885b0e4510263808e5509fe00dc401906104de22242d587ed113614ac1c2840910cd21161ff87011caa13fc1cb86310d5e20b42ee9030905b00dc14f9060900700dc14a83808faf014c598421382ee1f5c72a870109fe084c01b807d105a211c401482d8d5e18c42ee880320d220c2109c6311caa13fc38084c30a661abc83082130bba40a4610421387fe0e5c31882950f0e374c5e0882d058626ac1098928905b26cc10989348fd300bc78147d7924a22bc0bb863107fe1abc38090611e2200dc2ee87e90fae25ca3f4c6af0c6217744ea85ab19ee09e448747d78b563a220bbc53307fe1abc3f481770fae395438084c309fe0e5c4168897110a0e144f5829510ca1e1c6e98b3510f920b61ff87010a960a6c33486f10a4605cc0128f6701551f5e1ff86af054a22bc14f8897110a217c2ee8701072e351a0bbc7e90a660ffc72a8701098613fc1cb87d7124a01f40bb882d108e240c570482d908a20b4835880082ef0ffc1cb854b0cd21bc436f8176924b1c04078854a8faf0ffc1cb82a1052a1e1c6e9893313521f5c4924933981e2f041c289b1042624ca59ac21319851fa63f490631caa1c0483084ff006e0ffc1cb807d10c21fb468d888900a62cd2831c3ff0d5e39ac4578897110a1c048308397006e27ae42f85dd1a8d1fa61ff86af20c200dc8328e550e021fa427f807d072e00dc0bbc54b0876418c7aa880302ee41ac4188847809e2b820bbc1191366211c4f5817713a9200e401890520db0144570506b870a015459a50698b62015459d506780fa2b82832d061006e0ffc73588af0e020e5c831c6af0bba244c4ec8d4713e50e5e57b8396a0c31c041c047e99d6a40ec3f4505f8aaa15642eb503b8dbe05941a9903b156d41761ef85dca0b70204062505981f60af282bc6ab0d5235a282ace611319414e0d581ad008e168a828c4f71c6a3b3c7e6504f87aa1f8c1cd504d82e21492825ce390de60dd41208332a0931b7c19a8331140e0dd43785047811a0882822c3a91b213dae2ab8f6aa08708c463a4db1856636c2820c9b7069a268281fc04f15b540f63189028a07703ec1985039815e09fc06d50378bd608827bdcae11ef62f5a81ac29b070140ce26484cb05c140c644d88611a8e2222817c53302e2355c29280ab08ea0ff2816c0b1083d40ae01c8076a05316b45714d1b91360e144444d1799b2345c31d8d1aa04f)))) (q (q (ReplayFast.packedGroup 6 0x3f722fac5f5208d32ce0938f72878310f41e04be78b7a1b3a39dc4fb0df61a6c72246218162261230fc2e906e1180e36f81650c050fb61f986df0c2211ac31083ed0de6161430f44b7816211345f385430a1e143425b817b0e7640b2657c10f0965300622f84ea97cf11342a0892d0f3926de71f8542934b0c1436a49958d4a1b5a4a7c5911c3615024a0c57d1aa5201e37d8806827338f409c4939984e0b7c37942b5856a36c249bc6df1cf124d636f894e9263126c24c82ba91ab1c742878ed4827f013c09f47978b9a0f9a177c4e30f2d04fe177813e8c431b8c31088d48b87170c368492d851a032c058817d02f612f47644901823205f246ac53507e611ac4808ecc90db235443649218a4e25da35bc0af0d6d2176238900a8b8b171442e4875804e2482433c34f1329218e2948ed90b5121762dc855e8f770bb41a383708f6f0eac74d47a588c6150a3cbc68d1e791d4e6998cb30452338a39ac2b31fe118361f984348c07125c6ea8e8a872b0e5425843ed8a6a0fcc2358f651aee183430183ec8b6716cc1c487670f610ed617d83b48b5305742d440dd80a2037230fc5351eca0fb62af83ed1c9d176e287853c8b5302bc792453b8b720f9a278c4d102463932250c3ab09bd11d62648f00870f16041cf406780ce25921b7c86d05f623a20bbc22d176501fe5cb81b71755019e033847502ee0bb403f8117013e25e44a085031fc101fe23a806702ee0ba4784810f02060dbc03f417780ce11d40ba838702ee027c3d285031fc212820bbc387022e019c23a81770d5e05d44bf847f0e1626945f78c0b06060d721c3c06708ea05dc03f86af02ea14e43858bef06060e1c7d444818346012a23ac17700fe11d417c8875013a16ac04f886310de0a242fd81170a5214ea23ac47500fe3ad4081809f10f213c4741872d0f4225fc7ff811688eb094443c895b0f8a2932140c0fb1ff905de033817705d20a0478481031cae01fc04f810f06d61e92140c17704a30be443c4177850205dc128807f070f3ad4081810f06df027c1b5c97f04e73b5c4c441779cae2634033825100fe05d4139835d080a01bc56a83b302ee11dc601809f01320ee47f98f11180105de0378ad505462f24605809d02ee0ef42758c030f5219943b08c0706de08d448e4177981613c460281770cd60da46018445126109ce1288067060605d41a48e4a84a3395c03f82511e360d242788eb5013a040c04f838710ce0dac13943879c4e3a0c2878ffa85ef0ce43a987ba84a3395c4c6825102ea0d24725807f0b52019c151863102ea0d7c6058bc905ee300c27584810cb219943ce87a91812301c065828d0ec217841b783690f4e1edc3cb861f04ae3f240be811911210bde1518bc9077a2b540f68ba1049e03845a242519cae263403f817504a22fbc5f4866b17ce11447258343013e26ba128c067054605d41288bcf05ee0d7c6024369866e256a17bc36917ed0946033817503de09441a48d0284a301fc27881750caa0d2439a835f04a105de1b78f1902ed09465d0825118110a3e2588ecf1c69019e03388f684ef045c4834177870e0dba033c07f07661abc03385dd0b622174610870b08fe140c2a38539013a045c147817680cf01fc03382f70d5e0c4c13b406780fe217403389368503395c78d40679cae3c6c23a812505ee16c427887350502019a23ac33d05ee16c41d986af04ee1b7c23a8eb502ca0274086808f06660cc40ca82c71272176c10e406787663ad404e80670206027c49a8ed7125924de72b82f700fe16c41a48df9126e32bc4db49379cae0a0404e89369bf30bdc2d884f11bf21cd639a8f1906e137e61408a4c870f37e41c3875a949b027448e49138056065242ec9131d66293429c8117013e2172526c6af00fe0ecc4898e570bba0bdc5264eb39d66244c1df809f12153ace17c807f07661abc4898e570bba29362d8831b17d1244e03f83b30d5e293438585dd184216ac2d88912949b292c5264e4b86be2f92526c07f0d5e0c6c47b827797de16c45f4866d04ee2f12525c2f705f2216248cce1b1d4101fe48c807f115e11fc29c8a4a8943395c23f84a09497045c4b349a995c22e5c0dd8baa8f4b045c4bc407f923201fc23a808f013e3ad4083810d021e027435789730a0e373c7f384870e16293452544759c963ad203fcf1b123225cc03f82ed05ee11d203fc95b06861abc283807102ea1e941ae8c0b17ca28dc51a870b0626121c75989a900fe3afa3d2c95b1e823d141a1815d1312149c3d288f704ee0dc27d4c35d080a302a78cc75f0a1e3c62033c4fd013e019a48cc919115e14e408b809f12cd3d7e2e8870a9233246478d4f4d8c7a2f9a78dc117013e25e2782c6971e09246648c887886d713b43af8e2b0a7e14a4448436786ce0dac5e34a4b94961e1a781c1131b453ace1518eb29d13068c7f44e079c5e2fc248cc4ed05f2246475a81031d061cb43d08ed30a1e0d24713491f95ee0e7a48cc2f90232247c3e28e0701961e7404f809d1ffe246248fc2f9023213b41a487cf04e6027448f4e858056406a05ac447074202d4324c61d0c9126a626c84c90ba226a26e9c48707d51efe02287be9b2b373c80047d188a61f42495c039001d0a3e140828f125536267088ddb1d8d345e0138085047a3ee410e4d0386be302a471c8e301b92dc613d80dc96cb) (ReplayFast.packedGroup 6 0x1f0c5db410582ee2e141b989d5020a06d40f981f71776158c0ef8b990b1e2b2c1dd8015006a2ec43cf8bbf0d6225c42da86d10f5e1ecc37d87470e32257476382eb00b104164ea8177170a088c0828817177504160bb8b850446244c1b98acb02ee2e141118b05176e0eec5bc81951b6e2efc24f810512d52dc62be8f2086e70dcc4eacbad046a2eca4e2c02103290dce0bb8b8504460dca435c03b028a01da425c0f105591e7e11187858b0e3c823a4c76d0e36016239acb85172608bc5c5472b8a661c2a394c0290736368c1cf470f8e1e05de11b81768e1f2ef41158bf88c93198c6f6464780463c7226cc4d90d9d128e25185cd8b9a27141138f188c3f28941128a1a8b9b128c5d68b850a1b08c45d944a39e5a11a623484a3177a089c5fc44a3846a08a45d94469975a2f441178bc681ef03dc33f870e817702ec43544459fe60e621c5c57507163c7c3d644238d3613ec73d4079803a01e220ec41d1aa50416017810487471bfc395436b80a2112406c42ef8982137a0a9c10f09fa054a136c50906d502de05b898d033f067c21182ef1e9e043c0908d7b015a3b0419e898912e6259422284e30a4e113429e827b0745067e21182ef1e9e043c083810d020611a40908d7b015a3b0419e8e19129626244b984451e0e138c2938507089a14f43ce879f0e923604251873507061a340cf89931e96020477a8dcf0072381c1f482e90e51067e1868d8500ea23dc0cf826d13221c142e686d0888b3d3c783881e884711a44c243a38f521d8438f8b71009a187c6c242ef88d20bbc4c2436b861e0552177c4451e9e043c1778f3313110bbe2228f4f021e040c0908d7b015a1e741468f810a1a0bbc78383a3103d0bbe056879d051a0e8422284230f3e36041b582ef13110dae30e896506d6264437f8e9288d304844258d7a874709ec75240b7a07a02dc4c2846908da41e205bcfcb12ca140c2a48991207a02dc40f829320f626246fe899309ce10ec0908d7b015a3b041d1877f12fe187432384211fc617e43c285ad0f3223dc7a2894b06b627543468d7887473f2c4b285030a92264481e80b7103e0a4c6fe8993087625cc1d183a10c9141ee0af8e0ea0f340f428180b70a9204846bd848d1097212c0608e0d1e9d2ac631b8641156141de02f886a883b1e34146841c9f1b174c7c650758e02152a839c5970bb13a96726854096cb01445b245ef8bde0ff2734c5051d493876284808f013241c402d8e691c1a047c70e50719df605527c6c50507d53bc6215862a9c4723ec1a788b0997b159c7114b7596ee2b0c1dd8b74961332f41dd8b0898c70eec63149c5975a2f1c48bc22b170d23fe30986f71f8110661c6841884f324c46a886890a4909b613c861d04d9212e0918ef0904f22e41c288bc904b04846bd47fb807a3e32324c0b30c910a2e14888e8850b209c13f89c4850709ec42541418282245c14188ff05161fea141c283050a2092045c08b018d41be09187e0a0d716bc4b849b193621492834c12502420d62278c11f09e1419e33882aca0cb1c0c7c54deb8bb2175c3538deaa0a313ec7174ea1a0a23ad26b9c04f09d235cc750506381f635441a982bca03f003c6edcdc5203d063e00981a11bb6063a81dd03b1d69415622b8540a0a31bec36f8fc11c721a546a88922a08f1a8c6a8503d8a06151a818c35b1d8140be7038e0c9c5f1bbc36886d30b2a3a6a703c12300c6361269acd3518b608b465a47e38fc60a3a053c5770da1025e04b80a7001d0d9e7038e2f06ce2f8a816c5991b7140a620083b90711402e111861a88cb0b1c0d6441b8c6a106c232466f8cde0f2c2ee5001946e28d426f43259ff22fc418f832517653ff611b8ac09ff30c7c1918bb49fef16643e681b1008e137a7f4c6631bdd3f963dc81929fc3002400280768297052c1f0807c87b71b341ed85dc832315cc00b81909fbb1bfc7e08e390dbe391c75a83531eba248a72cc4f31cb13f6e2838dcf001e018c1f24fd9819e01448334fd18e123d527e7c0391de9059e0b3818095af0ffc24e83851e222b5a7e4c6fd1ea93ee659483bb1a493ea61d383e89ee716147794f3d8a0a14042494f29801600340634f2584921bcc6bc86dd04411ca62d384ed0e513c6e22c8e1f1c9b207406d4e459c8a3932571c19f11e125be81e8ae30b6225ba3b7c4fd02223fda095cec102be3d3c3b7812a9e332e2c1128bb29e03022411045f38be6087a76cca3d147e1492491c16512453b5627685429cef0bfc73b4ec982be3bbc0c045c38d4a1a8c2af8dff0b8510c62188435075a0312759cabd001206ba748c5090da539e60108dbe9c9f30f462681c3185539365c38b8903b22e42725c15f0309391672281cf03962fa2722cbcf03a62f121d8c5a3076138fe1b284f51abd38f62f9821a9c3f14a422c85409a37346c44840dd88be03723f2c36500cd1df61a28e1e862b1f9418a435582be0d543be8eb5025704ac55b4e2789b60602711c3bb071131761868c5c9c2b0c3428481251ade38043538e911c8a36841018a6f05c537e62448eda9bab1b7c7944db182aa0dec01e81e9035d176e0b2809501523d6a25cc6f71c2905f60be817b0972176a25bc44d125a1e7425b4d779c463a82210c441084110162028fce885f1484217473589c63cf20b6c16d0e69354e2728fd09a6703847f24d038a0e)) (q (ReplayFast.packedGroup 6 0x147c7b28e9a819b033415286ff07020bf430d861317561bd2066c79b054a1bfc1c082fd1c8e0b3406683530446186c15282231ba223dc1388b0f122e2eb2066ce671c8e0a6411180cd054a1bfc17e80e10a6223da066c357054a1bfc30d80cd1e4215f42c18158819b29cc0ce90210afa056c339867901d2083c0d181a5019a36ac317415b82b6369c0cb867302b2154c2aa862e85331bfc3cd8aa70c260a6437a82fd1757026c80d4aa78f361bfc733861b85fa186a3cdce4706a60a9437f879b1cce0b3417e8baa8f370a9437f8613053224343cd86f504920c047e18d710bea1b7444e4a1394422a9c1318a12975723845eb8bab00fe070c6d38c2080ff01fc5eb45c38a1216dc6ff85c31d2113ce27e84f28427084c17280fb1e1d37760828bbd1bba2f425dec105177937761128b928f872be472a44f38f8613ca6d5c5551b5513ce2798e2c8c9b17943268de48db31b64349421f9d86087a201c3ef080535f60b2833282f70d3c0bd48a580a222925edc4631c9a35725ecc4630c9503060608d7c975f0594484c6df04720cca400c32d1bba0cca3fec9091002115c3fe490988c61164484432597b60c945ec8321175d05ee057815d02f6386c76a4e89852a23da741c2451f812aee55d81d103ae310a55dccd7039a3132465c79d1c3d231631a863d17a1219e10e8f27043605bc292434b880a219c1a583511195219e43388c481a7034c06a80d71575034e56680d3167d39fe2a98fac8d171a543454e7b81c63bd273cc4fb09bd0b3e16784de91670d2c1a788b297b30c945ec4e4f834a0b9249dc259175517fe1a08345127503de0218f748023004407b456f8ade3f942ff4ac18ade3e145604db987aa3b72558c5591b712abe5588aae8bbf0f7c2ef4d75841220fc4704c8383c62a3a63fc4d10986055263dc1fb1b7d30b6011838698530ecc03e47b3828e1eca5dbc2cd14f115e624c84970af21b1c34f4b3781d6367a598c4d1098603b40aa4afd8cca124a495c08112552be626190248837034c200841a94970bd447a49cb8aa6155431349c988be118c4e5489d892e1492415c2cf05a2368a3c5c78b08b6115c415478b9052118c4e4442d8a6a133421685248ed3002c00680c4831715e434f40598026062c7d780588adb004c0c5432b8d4e0d82194c32b0651106e2b683b90ed21e2c20d48458e161b04379447388e63b6a158c3bb166d064e15881928e6f197439b47af8dee1eba3a3c5290e8d0e2e00d838a8adb15b481446e181c221120a5c205029507be0f78f9e8d531b84354417d825e05f2217c519085d07e601081f88fa3090c40b4717848e056a046c08d0e2d139e27387d09117199c7f544038a56100a38ec4ef1d051aa63548f0486df292c1b7417d80ca3a2207ac71d0e42032c3d1817c802f15a400b80f503151e5601487cb082e1e5478e41c5838a222c6ba81d903ae2bf2445c1c515f231ec0ed8c82838b071444581c103862c6a445c1c51622072466b41c5837e071c0e28b14907f222c41f8e4f037e071c621488b91162cc40e581d318fd222e6158c2903b230b241fc1b7037a2eda0c1c5370a4a13440c147e7887e20fa034c0690fce227422d888a9cbf15bc7c34c1d983a397c31b863b1835397e5e88633179d39662ab8eaa99871b7c6614bbf89de2efc70b8e8e9b8f0c041a98dc69bdb07640e98ae6869b14141f44179869a04740bc4d73823235ca6ddc29306e10cfe19f8dba9b9b0bac72c4bf189fa12c25edcbf11ff22f6a6e3c6fb06f91f1617a87c49b77057472f4db782ca0d720fec1fd1cf11cd638787349b47146c28a84de8a7b393429e4d85903a03721e1c1190785183e30790129b071a9c38540198aca0eec00c41f983f2406a6c0c4cb1c1532f65658acf06462b4a423c081108e3bd23d7c4fb0f5d3246762819a97c73d6c10e855d05752efe175877c976f06e466b4bb18a4a102c7734b99815a3a924d4c9a911c11f7627d8e3488fb1bf423e40b1816211241d081190fba3962279c0330ac10f0e279805107850ec66dd83b08daf0b8c0f88a6e8b6f1a942db86d6857b156c35582bd05c12de61a9837c96e3005465e4b319906073c63d4b0f98fa2d9c12d8c9087830e141e049d59706073c5d24971839a2e0a4aec49b092e147455b490f859a3e923d9c01f02291ec60a3871107d104fe277811b027d1ebe7be869b15ee39fa3b6ceb51e9e0d8a3b3c15f1d9200940b94765870a2cc23a3c4591b05186e0ad8db70de905de2f286530c3504160bb81050bf21cd20d0c57b1de504160d08105045e088c3e18bf28e37137c16a890e8da3088c5b8456389fa38b20d0c56d020a08a411781770bf2088c39a8bc7004e158c0da81f303ea07dc0ef8be315a62fdc5cf8015077600d42c7825b1686020407180ab07fe32f43b2876b0eda1d1c3d9871b034216d417980588ac717e40bb87190e6904d61118194820b05dc1118b85020a2ec45d98027046a2c3c5d641058ac604140bb8b8504460ba43688195032e00ac010857d16f22b2c7538bbb03ba04d442c471984462052368c177170a1e7c0bb8b85176608d45d681f71776077c5cc858f0ac62edc0fa8acb002a04141f381b505d215b41d985f9177e371c35885b50dea1ec43388767131e17ec65e4019803237322b1c177170a0dce11187c2820b05dc5c28223020a) (q (ReplayFast.packedGroup 6 0x32c604a8e0d1e15285e50b8fb09393272461f8b1303aa338250bc599142e01246584d2d8b3e3aca5f8d01b005e3a145f840578446087201ace5f006a015a659ccb3178d348e1d984928fc300ec3f04197832e06542aa8f589963011c6f545ed8bda189a3c5c4610f1532b6154809d055d321e2c4802f03360a5c0ce4c5998b208b46584b6b808639ea58fcc871a460ef458f4b5f96be2daa643c3b707722c8a63cccad1a592d7e63c8b5f04b22d8a63cc26504be31e2581caeb164a08b45814b6b96d6321c12d8ca69a533eec040905b015600947a74c5598aa34a26eacca718a608b468e4cad98ae08b46564b5796ae08b45b14dd3892e39e262accab045a31526e0c82b06b9164e2c98de09b7f02743c24daf8446086a177c53705dd36ae2608d7a831313040c44cb399662d0a499c9330de935be3ef82e29adb366403b4bf19d6e2fc418d4d67898e10e2274c4e90a5601441e04d5b9f163d2403e4d2f80f601f4284906e99d7035c5fa4cc39202386c6ad4cb381a22b4a64ac2331a590f3601e801d01de0f324e4c9c915d6076c62b49c9839e0734591486b8766123235fc3b30735031606780c48297052c35f45f18be21c6e11c8f388d7f0f7c4e4905d00fa1afc83740e9807203a20f8c03d03e227220c8c3d30e4d00660c88f1f00310f7616a84de879b21ac03d83cd07ba1c6a4e4c01d01de3eaa414c829106f11644e447e78fce20da63ec1b51b7931de0fa8db493df088c81040e981d201ea414c82908ae4012414c83708ba20a24e6c5811de525160da902c8ddb1bb4460439586920e52488c87305d62512452c223015521567dc8d2e88a73dfc4e6845313b9187630e89ee90a3229442a805310a1229602788a484ef09dc488499f93c6045c4fa49999332045c4cf45f58bea37022f9c2231af21bcc2f98ddc98bb04145fc49c584460ab2445c2111bba222c4d9402b938a0654015814c96572cac3a5441987e610625fec6ab1c9d2eae3ef901496fb0d244614b678346082a562cac51c212c660388dd2961f184c6bc4225844608947918b8a96031ac46704ae385da11422e5c6091ad2172c7d446b38d420bb4359428580a2014c430428385060a120c7c1bb031d0d566b383548e6f0d9433c437f8dfe0dfa20dc015083503ae0758736905b3984416468b8d461a2a088c4fd022110be289842e95af03ac7374aa78d364142508c3b315ad248e1d98fd88f6305946ea414982921ec2278c4d709e1112636f8922877f04c41df43c388920f0a376c2f910a511ee6e783ea86d70fbc743836a82db04240b643f58c2211ec1fa8418894314d435584a087eb0fd47b7838d08f604247ed43ef87de28420adc69b09661bdc72186df02b61bb2508c43d1dbd0e561a288c8822304441ca48099e5235b220fc28d083d0176404805c92eb112c4ba416782ce0172413c217042a157c00786ab14211b3e26584dd0d9d18962ce862480b7048c02d81548f1f209c45d4209834a0822141c27d05050e861d0843d0f1d29ce2c083e6893f2df45f9849f17f929565cd8bcf03922b32525c40b0a4927ae14e8248879724cc12443b187960ec24d4c51d0301253e5718944826f330c48e40d9826e036248bc2ed0ef90fde1fb85f69017048c0aa47e38c8230423ded009091d1d3e28f86ee82b311ac7a18af702b11b5e5ff8377178d1b4e09282ff0a1235bc3538e010df631743698da10dad114627684508ca73cac3d2462388c6253a1bfc29b06fd13ae503873c876b202c25f83b488a31e9470b8dba885b0234292408b808a1334292842d0115071641f81c5004236f214ec0271b7d02f622884ea80bb02fc23b874f0c4602f400187bd00ba0a74329865b157a06bc013801d0e6a26a205ec47701791ef600e80f280bb0a8c02e80f28e9f02fc23b84350f7a148471340bd817e003c6598fd301790dbe1b78d5e8cf30dbc43b8a4b12c519de7de88e08c1713f40a387e28b1f3dcc745450d8d021ab226cc3091e110cd604c80710a0e3afc7a09002806f027401b415b8c1618447be8e3b005a3abc78e40378dfe00dc01380cda042158437a4037806e056c1528b86806f00dc26c815b170900de37f8037019a19e419a815b044e2e2a0adc03709b21bfc0668679066a056c112850c82b700dc15284d90dfe033433c83351c6637743058f1313d6295448b815b090e3bcc2c783bb1209163e66f822b1929056e15284d90dfe033401b8679066a295448b80131c6627ac2b48ddd0c163c4c31880cf0cee1d3c2c78fa502b51d3e1d983bd07763bcc675458f806a163c3a74a558dfe136415280ef01c20e041bf8677121e056c5d6822b04b62d9a4f5c2a5037a07540ad8a79122f2c4c1158b00866b0a94470891713d633dc0de81d519020cd458c49eb854a073c0e681b716760cd46464917854a31c462281db03862bd4617833581de00f46d7867683f71b7c19a40378dfe0a9401b81fb070100de73382a509b21bfc01b873da0321cf44f58ce48e7b1cf41138c44806f245c30086ff019a0a9401b88e100fe295429840378dfe2f8401b85bb04e2157a48bc4d9054a1e6e6ee891c8cf30a9437f8001070107ee0fd8da68c37370c2f986f08afb1b7c71e44d9813a1bfc7ee829885fb131c26c42999bd238f437842718db61a5c377415b82b631e41128c7c82b708c41158c7682b3) (ReplayFast.packedGroup 6 0x279c294862285e300044d484770a7241847e587011e92045c14a8e890152177442d82f11a3111de0ba847709fe02a446344ff903e13b400089a908ee251c23185430f521c7c00089a92072251a23bc001135211dc4c844bf8152279223bc81f08ee02a44cf447788c63b543ce80cb0b210ed641b83b488ab238c48044498a06018470643cf935e02bc66143b58f16275c22a89e08747028c59a42859122226c44084e310c503d6057846301ea0a121cbc5ad0e450dfe81787ec86a326b4707431780023a241c042fb990a2bfc0e88c2e85e30bec1788868844317d4110430b8b7e2652180c06520450186030880a856f0424080429b90420d443fb428588c63cea0e3c505076905ee5418a810e95059e6388d1903a22cea07fc9cb0871022e1e7907280a7071c5cd4001813a014c04980a300020c3437d895d01161bd430980010616014c70c86fb0126028c186895d01161bd4122847701fe185c37782b707ea24cc38380a902ce0a14478408b861a057c34d86c90d721a6455b8dab05de3ca43db808a82cf000407f80531c320adc1fa86fb0146024c05486f50c2e1824122829b02ce0c2c70c86fb08ee1bbc499830d12ba057c55b817b024e1ff471d8e9b1b563ca41d58da31e7a2f3413f88f28537000418580531c321bec37a824508ee185c37780ff056e0fd4499830d12ba028c05487f9050b05ec0b3c4fb02ce3df20bdc30b061a057c7a78537156e007c0938e9b09521b342cb40018002014c70c8317016e014a0bcc68109bd014e000805307461bfc30986f50dba0a6c07f897a80d314a4490405386fe014c180830b0e0e02a403488bf1192215c3a388b080d3014c18580a90df61c1c180837f01fe0ba403484fb0d363df425982710dea2bdc0168167873604fe3048d691c762f9a034c81f00d241044aa8873130e35cc478406982ce01a408c813f11f2235c4cd413f89de3bf439c80cb0e5a1e7409f8ea9121501a60ae8069113605e443d416791f626d44cb405380020dfc054805302ce398472a90750e0213fc1ed8d5b072e1c4c0bd8851167505ee3f787f50fe620646a387f082cf014c46d80530fee0dfc45882e911be264458f885680a702a41bf881f02ce398472a90750e0213fc1ed8d5b00a60a145704053872e34840bd8053009e27644f28a1113e5014e4468897110a014c2d8876482f716b481f8d1b0fae22220b3c37f103e03fc0548449133e02a4174817b0ffa2454174817b1daa1e8448588610e5a14a40b3417b82f622845f189e682f72644231817a88930ba446688e7089226e4648887e8893264422484bf0e6622021bfc0ff05fe0dfc7e582ff06120c3407f82e90152256c329880f933e22fa329c9931e96264432988e50892203a329c4ed1322230c329881e918f266446349b59102208c4d7811b11ad26b60878df3128523364da89ad1199324608c873389de013c3998d5c935b045c4d64b1f9aba11243d084bf202d250e6818d86856f38a44a182b688ef06ac7d18047030211dc3648e40934737ac648497b9dca0f2a1bfc36306fd12ae4bd8d04889313b42d68e950f4903fe04e80fe831739640c54375963e268c56381db1721094e21984350756378207fc6df02ca35641298333047203fa129c35306ea1db47e08f5d089103fe36f8d5902ca0cc409580ff0d060ccc10b83a31d6a03ec6a880a305fe40ec165901f12ba1a74255855f09420ebc064862b04a6137a6acc1650dbe412a690c05515c133c670b88a0885b14cc7ea842c88133f8420448ab835a06ac2ad8dca84ef09dc4554be38232235e29488d68e3b3fec38e48d788b235623a3c8d70e8e1fda524c1c3159127de00480051bb5268e58f81cf039a2b6a12bca0d144e095c524498f808e41124b7c96f11ea41ac4c7462393ee268c311884e96cb30445d181c3179904e6277811902723b4a590c5bd0da90f3e35d83ce93531bfc81a49339e5a24ca26dc63319e111de29b8fa31352414a1dac6a51d7105a614c873c82cf26444c983b511ed017623b816709b6049c02e4167817e05a40b3481d97c6200229ec4590a791dc640e8b64879b07b41e644e589ca1dc20acc1591c250cd604f833490db413c6dc44f589ea21b258cce3f1abd114e2298d208f17033c3c5448189362c82097c12f090127362838b188d17105c4e643f58db61a2a088c11107e9170e37b85c2924704c4491408b89a6022a0e2c1b503892f6613f8bd89c5b041460340119ef23b846b180108a7b14a429e4e2783b206fc5d24e218aa638da1e0c4e50781386e0de8afe878702c471083c29c0325fc4618117132502ae0558ee7010213446bd4079824a0c0c0a8403980f2380400180391b552cfe0578b3e9c2f215c08b88909abf21b46af4e118a063bfa417c82f12c535862608d60975715547984b1f959a2f3c0ea8b86827b11842d58051027a394a42ec85d17550b3e16882ce878314ac1e048b7959a2f2c1dd8bce910f04947ef482f916e045c4af405580aa013c029888680ab20bc02a87ea920b3514632822d197d0a161428904938f2c7c4e343dd85a60f72424c7e7109103860708fce9a43273c4eb89e1087a27b2590c1610a49271e6938b2107763482229c9c708a536de0af8db69c03002479f4deb800e0ada6f4c427011937960428e629adb0ee41c540a78afe029a00fc01f1ad9))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac0928bfd05ca06a42cc901f02930a9c4e682a8822339dc0bd83a7092e13f409289290d56156c2ac82ad0b8a04447eb829520b205247cc82e0852b0ad4156817b074e156c2ac85c5139a125c27e81251252025c3ed82950c260a9a15ac55b012e05ec24b84fd024a24a41d382ad0ab217147eb89cd0a6e19c432d866707c63ba464384ad054e0d7c4d3822315322aa45528a5914322a8c3d387b91ff90ab6156817b012e24f41228e7e855b125c27e812502f624a4147872b052b1454378428f82f61aac27e869b06a5095e59d81bb191905ee73b817b1e82025c1538317079d093e269890d0cb619b42d2421f904e07ea0bdc6ab0ab6049418181a517fa0b8c0bd90631ce905ee18b83cf012e3d0415685bb06061aac09281a517fa13f418b810f051e05ec26985150b4a196c709417b89fa380c301835e8213299c55a81d51415025e355855b0ab20c5c09284fd092e025c279810902f60b9417182571252165c26f8d75075e093c193821e849f13f424b824f1bb9095e3558125092e13f40bd82e305ca12842998a6b04ae23846ba82070b7e16ec2e0806f100a12445568e770e15095e7da8a23064e370a0bdc6ab0b46069459589ff11c1042604b84f30d56049427e849705fe0c0c08485a30b320b3416385150a2e0cc44d38a5902f63e9c55181cf11c10426181830705fe025c27984fd0212095c14a82b51f42283c0a383d909610ad604b84f305fe0c1c18181090cee095a14ac4f3056a2384550868b05290ad67d08a0f0c1618442ee42578a2e14542998fb50de2238438589fd04ab051c0b9410984aa025c1838303092e13f409289290b2e1aac26f8fd70b3a13cc08486df0dca0a643398ddd11a623846388cf7036e3232084c317092e13f409289290d56137c1d78fd71aae163c0078109096210342404255862e125c27e812512521aac26f83af049f3f5c374868b1aae1cc425840978d56154c09284fd092e0d5c1278e5b0ac61bcc08485151b4624a41d780971b39093e1ab800109fa125c09284a10d56156c2a983170d36102426985150de21cac12a830317e20ad4163824f1f1e3e8412b85a50cb20fac20c42578d36000439584fd092e0494250855b0ab2154c18b866b0b8a1062127c2b5058e0c0c1e580010e56134c27e8497024a1284355855b0ab2093c2d285c504ad093e04284d309fa125c09284a10d5618b40b6800f049e018c02542b586060f2c04280010e56145c269853709fa125c09284a10d560ad415b800f049e16e44e680631bf5093e000872b0aa6095c32a8659141e106450f8a27049e283220cc537044612747c784190191095e000872b09a614dc1118553093a169433582571f1e03247d0841981420e6c51f8a3b143a35b44fd42b5800215647d9897a84ab102429b835700021aac2ad8553062e049412a82e105c606941af83cb02da209a12ac4090a2a0d5c2ac8553062e09540d282d712f627dc15a425588121a6c00083570a2a1bc439586ab024a0b9412a85bb13d60c9c6d08e7484ab1aac09282e5081200041ab831704aa0f2c1078075079d102618b849709fa049449483cf81523fca1dac3b519da33cc31a8cf4876b0ed431f863919f10ed626d8cee872f24bc31e86431a9d0dfe31d86451a990d5e30c861300021aac18b812509fa125c120837f0ac60d5c38a437f8c32184c18b812509fa125c375837f12523fca1bfc241152629ec7c9824d15710d5e49485150dde1cac1a9c30716410c5e092876e85f708bc5a942f185e208c411b8bd085e32e1c11a8b9285bb37446ee4213824a084c16e42958dd6158a04ec16f042a07ea000c09d0001067e00380fb1add05761da88291035015683a8f490919013e74d8f76806713f46da80332036158a000c001009e01546fe86fb06fa05740cf8357117d067e00080550df60e046fe837d02ba067c14a83170eda091412186f50d36366400f81ab129e0bea0cfc055009e067c05b8dfd117d067e02a819f00021bec142c2f11206371c3694055800205741428353131614cc8308e5520ea1c047a482951d12130c26484cb0cde01f402a8b1d1676074c1218af486a73f2c4fa4285800226a44c8815d009e000414283530a66418472a90750e023d2414a8e8909861324265866f00fa16b4121816686a705744c64285816e3f2c46d415d82ba207c00089a9132202a4051809304fe0a145ed80ad1b550a1613f8463016e22446d585291731057602788c2822f119c20c404f800205d408b8dfd0df60e0418b837d052a057440f80a905e20d8c70a833d02ea0a1444f80af009e2d442048ae0850b01a414283cf12323b4a178cdc71d410576403873b06c5045e1788353022e057400089bb06fe27d48308fcb0e023d2414a88a11246276a1bfc4ff0b510576427811782ba045c00089a906fe0e5c25f437f8152278a0aec00113522644178835302ba13b43d2879d019616a44ad415d89da0bc41a98001135221340ae87ed2022032c3ce8e8f08ed057600082f106a6208c1a7815d135221340498131024a39dc1bf88191062149c6b1845d0b561e847b1877309ca11de054883a86ff0dfc732435380020d4c0b289091ca10e5e00089a90e0239847a4831710060e5a178c17500020bc4830870106fa3a0c1b142f188ee0bc44fa44ff8152032c46589e688ef0bc400089a90152) (ReplayFast.packedGroup 6 0x186a178c22305e115f6111857c8d9b088c42540ab844602aa12fc22304bd027604e891c8d932ebc48e42dd84460b721d1c3a312391ac648d891c8d0f3d4448e400180022472340c2231ddd19de111881c832f088c0cb467384463eea337c2231bc9194e1118d288b97172c48e4649961e247231dc827123918d61118dac8c4727ac48e43cb87962472066c22301990a6611182988c3f088c73f46198446219a30bc2231ba1050611181408c1f183c48e46138446244a305c223108d18261118bb08c0b088c324460384463be20bbc22302ed17d611187668bb323fc48e45c58446205a2dcc2231e4116c611190668b473c9448e459d84463c9a2c8c2231271158611185608b1f088c45642df84460b7a2b1c2231ed5156e1118f0c8a83415c48e44ff84463fd2279c2231b4d13961118a6089b7088c55e44d98446309a264c2231e6d131e1118b048987088c6cb44bf9ad22472257c609123912561118d54848f091c48e419d8446067211ec23d1239090e121891c848b091448e424184822472051c0a3123908fe11f891c847708ec48e42398472247210bc217123906661118198854f088c15342ab84460aaa21ec60512390a5e14b891c8783185c48e432f84460cba048c0911239026e04d891c842b085448e413f8a9a13dc259869b1efa09c41e086ef0dea00b436e84111e3a04fc25743f1825a24a2027c04f12390f0657b869d1a9502e605c8f708143028448e4133887a0e142958495078235fc3bb877b07e21e440998d52896313c40a8449185323f0471c8e7f1ed617ac2bf855e88ff0c1c70e4351814a32c20bdcfd71d16043c1a8817b1ee50cce0b28eb50dbe0ccc6fa8a071eba35e2070c825021a0204083800f0086030c070907b0242057c29b903d0a061be4708831308fe3efc26f840b1bd21a1c0fd447f926207ec5038d7910fa35c42bc871b041511de71d86d488eb187c51042d78be60214103421ba07a2474281853302e63d3c75a8fc50a3a058c23a8125029e0b5c00e8ee702f610542f982071ae2086a23ac35d08ea3d3c1a544759976370c6204467832a2f1c5c38dc304562eb2227c02502e237647734443845e324a21bc00110290ad615a8437045e1d4c5808cd0886f326464786b1192d1066000837d06f61bfc15542f1810a0cba0cac2f117f22e2c1198bc682d339ac000809f0a661c0472a84c30f0e20b483a891d013203c40ca8168856b33cc15a8cd8864f08ac19344099a16102462b440d881a31b41158cc8881b08dc1178c3888130744591416782ce10240e981d5163910263c08c50879f0f3c62b8c9519c10f3e1e78231046e33ca1e7cc6d046a310a1bfc3b30bb10d3e1a788d085c7168c17143578a121b52193c1d1161509ae04a80a51ac1099649d8c0a84c3098453a8a711429097e12f8c3104ca09ac6158d2d189d00d600981bb00690c5e000891d061b2ffc184cb9704562f02170c1eb142d0a1652e8a5f0a490a06142828105c2110c22689e085c32124142c83d050a112c2278834850b20f4419846313b90a064f687e708b2277a02ace0b1ace0152124c6a706b50876309891c815302a448e421995f2151a103c2490f35024e049891c80df02cc06d402b800202dc142802b05fe0264184819500de023c10c80b5040e40340788335062d081e01b82850056000448e80990612065405a83790dd63f5c04f87cb1fea38cc4b7850700e20fa41d48ebe816b000439a891c80df00dc0008eb502ca1b7c04f8281209100ae000891d011e0a1404c80b71e82401c193830d00560a7c26c806f06f63834838820718fe13140d181a7065e0d8c44587851af100ae0008099050a3d040479007064e0c340158dd1043a35c46bc402b8002247401582e501320a147a0808f200e0c9c18680370bba25bc04f8f11016e3774482826f06ee2cc407680f101c61e3c0a684751df641c40838e0d098a131c3d88fed06a60b847d28f71139e02d41a78d3a86a7368482c86890de50c9e000891d011e0e0414f83271f820a641564327800236b418bc001204200dc48e85dd12de332a186c30d011e026401b86e7062d02d64ab894d116a02d44a84317813e2cc407680f101c635ac0a6907102e213142638af91b660ff43138436861b000448e808f1b5a02648108285006e0e043738d6b09e239b44d98e3312de01bc4454285816e1bec186828485cb0b944c642f3816e22fa172cdfd08fe02dc70042d78a06151c7e2809901de13c40a742b7891240f2103c20f1282081a053c6f5014e1404717401182360bcc00842b58d6233ea156c93f02910aa611b8c44851f341c624822b1941093e0348540844b04145fc8bb3044a2f1a08bc611022d087e37d8af7154d06a66f98dcf1b2105ee49384131f9905b6137837f072d052669a814918ea08bc61d4149845608dc667411185a20b2c196404980920f7204bc317024a13f424b86ab012e05ec49485330a2a145c147811102da39dc10f830302920a5411d82151f82003c38581a9049d0a5619982c503f505261d3855b0ab2052210fce7702f60e9c04b855b0ab2087c2798149034a01d42e0820c82930aa42e28148843f044418b809702f6125c27e8125125214540b68e77052a0a3c28b83a70d56156c2a9821f05ae093c3958f93152e16942e08f93157200cc1578a6700e23edc4534295874e)) (q (ReplayFast.packedGroup 6 0x263405e84430a7903760088001017a259c4bc886f023209d4057856711aa0372008c01112c902f60088965006e207a034c93500bb184437a82990f3e0522008c05d0022207a033c1d514c90046034801100ba019c5be827b096e261405e861101523d0c2358373012a10c439a40bd815e3c6c4bf40699186004613d806905d202dc008806710f2094427789930d4e12e44b9845f0ee2150a034c067017a09ec03483710ebe38ac70f8c011ac625fc4b98117131101a605b806700d2129400880bd04f604b40af833d0682061c4ad80ad07da047629e897e80d3019c00880b7017a09ec09687af0dee110c0ac80690a7e1ea43b08371067a061c4bf80ad0a7902f64c2827b016e019c22680b310f213bc72685428023252c09c815b050e019c05e80111326230c276811c802304e40ad828706ca019c05e80b7163212944c988791e960d1408d83710d661d5c3ad875f0e9a1e643968e2b05821ad42b2801082b7017440f413980ba207c4a5827b06ca019c05e8345027202dc58c83710ebe38ac70f80a912fd04e64c985d5118504ce5ff8c25046e2e5a06cc08500ad02f637b8365017a17641ad85ff181502f637b80bd06ca0d6c2ff83691a3d02f637b805d02ca24dc7e08e390d2a132450381fa81630c1c28486f70b8616dc2aa855d0265019e4c6805d08fa0364700805d01b2230c40f90650a0211cc76d870310f22614241897301620f0c17586a712950176033805d1bf2263202ec0bd00ce0cfc08182730d1a1f5415b805d02b621c202ec0bd00ce017404f8423067e040c09c804d0e3a0bd417482730d1a1f5421f88ef0546173c6df8210887f02f40ad806680bb09cc346833f0206019c05e805d0faa10fa139c33f0206019c15b80bd00ba230c43c809f084625fc38e82e905d60bd44a588f70b9e378c6c7897309f609ca21fc15b1179108e0ad8068867f3ad405e4337811a3db41034067932601741b2806711850ade05e805d06ca0adc7a0809f067e1abc4078067117a22ec19b88b9090e0cd219fc99300ba02f423f836506c20cca19bcf691dad02f602e8337017a0a8c19f88c30fca264a19fc365061e01ea19bc05d066e2634244847d1db6380219bc43f10f201744618e2501961e741b280671da6264c3d78490817b02f443c8423087e0d947a0833700ce264c4c4833f08fe252a248c09f00d1108e05e8715056e21e219bc05d118502f6098843f00ba12f452683371cae230c7128df70f8a032c174873711e223ac3ce8423013e02f424844bd887e0174461809f1c4a032c3ce8365097a019c7ff8ed312fa1ebc03444bd915e263221fc36500ba22d4033895906920d7c37b8c0a80bb138402e84bd013e256c4c2897f087e293419b80e517e9138672b898c897b02dc4ae850b02be14dc5268eb50dbe2adc2c780fb03f5129627784ed10ed11d61758e5c85cb14e4172422988ea3cb4114441f940e021402b832f0aaa1ddc2dc8a50883b185c0b2834782e600942ad411d868e04743e787ba880714a482a42bd8ce63ab210fc6390579029e37c80a6833f087c7be400d801a067a14ac6df05290fbe329800087433b9410342098b7e08221c2c01b181d0dae02b800086cf1a0c2af42c3836a2caa0a5c0ef029505462f985a282673a5c74d86f080f70d7c1b340798a3a36dc0928079029e054400e807b05a241ba06cc6fd0bea13a47a781030276382c2a58f8b099610ec6bd80ad02660b0c40c836b1136014417c80d886d704ec161854512d50b0e23e8545058617d42748f4f004a382c2658d7b0d0204cc418847d12fe3e2c2a288890a8a3d544e8852b1c16132c6bd80ad09c23d3c08182f9043a1bd434684a51c0a1e3425e841e858711f47a780250a8a04ec1cc82c308fa25fa099c47d1e9e009470584cb1af61a0405685451f1600e42a5843b09c23d5409d81031b360dac3c383ef10721fac420838502660e84201841d0fb219f43d547878a8a366c4ed43ef87de41b444743ef9aa61e3414683ef11260144508436b903222644e9897706d627a22fac47d00021c246c085f489d313a437e813b138513a64098545137a11f437e8e8d1f92220c4e084e9137d08a65108229044e08bc546422994fe08a454e4785876e0ef4583822b15dd1e060de8d888ef71ddc5288a63046a295a3bbc777046208dc5464777953a08cc53f40d381a62f345a380d115b110c62ce84db08611dce13d8b3e88032f345e8840117951dbe3b987770ede2b9a3bbc233046a2baa3b9cb1715e608c4592476f846e2c4a2ddc5bb1dd11db65648acd036e2b1a3b3c0810086003a3b2ca03140214922f7ca89151614921abc6a706ad109621285ee84130c141044753934e28da1f8c53707e11d2e0e58b148e8f142408a4739858e22aa132c26517811cc655d873103aa30f2399c10d1c1a41bc838473183b62aea391cb6b04191c5617288728b6713bc6bb45679b0a1ed2080c101001d110e27184ef10e10ed636f8d7c872f0e5c1da8ce7044e32e21dac23508850e5e68e8ca7045233720c0c4c1030105b61da816d0c820e5a2b1ce3b1ba50af62b383b70b1a16ca109c12505fe041c15e8213005600041558db1034640cc1a9905906a2158a389c6a30d4a1b4e74d84bf0de5016e02d8e488923358c4bb413f8df204fa111c2230921086e111821a889f088c227461b8446) (q (ReplayFast.packedGroup 6 0x361a08ec51b0932125c2c3869f0d8a1bc2082c373092e02a43f440b58126003a058c44112f100de00080371e5a02d41bc8105023a0a9414f80f101c6187c058822302d2077c21a822708a6060c0bb8fe883070f9c3e58795075214b20bbc6050d8e179c377411d823a00dc05a837917fe00948138f2d061200020adcaf104562c2a08ec037016a0de40008eb51b863cb41864105806e02d400080ed03fe007433982bd1b0e095205aca07016903761638f96816b000402acf2d0b9900de7968037140e01a439e8000806f02d450380370002001c30f837701621bbc74d85830aee160402a80ed01e2038c0b481df07ce10d406e4055800202d4003803706ee39040b980250d02187c3778e9b0b0602c450381df00a902d61bd802b06f900de37583810afe0004082803702e6148428e8f4f016a1bac503857f000205dc3748601023a19cc46e905b004e015602a87bd04de089a08ec601006e05cc0b081630a42281c2bf800102ee0a7c07680f101c602640b48437086a03743008559023a13e428287cb20be0f9a08ecdcf08f63f9c0cf8fe8806f02d43758a070afe00040bb86e9004a05c426c8711006e17a43008db30f862be42668a9f144208ac08e80ed01e237c41f2845314b90476340826f0f7a297201bc00109b2009405a86eb140e1ba42bf900b006e237408e8a9e816b1ba42bf80010a2e05cc2c88711016a0416003900a816b14d42698533098a281c0008601016a03b407883e501bb114c11340b58a6a145c28985330502359454d8285045629da052c1dd1bd901a601584a3000100ae37d806902d20a7c01582a5020a0ddc1bc800101da03c407180a50b3a15f42f886170e36281c129905f013e35e41998eb502e240ec3888af9113a3a8c5028453114e2aaa052c377076a01a41bc8377020a0a9414f80ed016a0004052828f01ba13fc57688f681bb02941bb810500d20a9407880e3016a0984315815a814b0de41bb810500d20a9414f80ed01c6061405a8e23013e00040ef84ff0306029406e418580d2038c1bb8e4a83071dd40ea81dd1892097c5aa40a588120c9c61c8c6f04c62d6a034c18304b2029408283790002061411882a100d2020482d86e113560fbc1d6820d1d9a193439a40698a6a1cd413081df0dce01a421a426187e618342f2826084630964082800104620aaa0c2c3771c9609ac1f74183814a0ddc139829902be06140c1429984e6000412c80a50a6a1c0408282990ce219cc82d873503be1ef4034c5190a4201a214cc4150e6909ce0008259020a1b9c39a4261886610d41d5865b0c4d096600080a50a6a281c082829905e108c6333873482b72ed4604826316890296380810506ee0de400086fb0dfe0acc0ad80a5091e084e140822682b7056c1bb83790df60acc1da800104b2392c20c86ff0e02041428e85170a46361c46e87350c5610544c88227046205f439f82730c3a30220adc37706f21bec15983b50002096472586ff0c5604140b9821302b6098439f8a1282b7045c0ad80b30535084e0b9837706f21bec15983b50002096437f862b020a084c4ae873504c31b9c130844e85671064000859d010a185c38d8a070986107419981650bb635e405282b31ae2003c44e84d50e49096612c860a8547293c19782999486286c11b8a3084e7089c231844b1085096613580c8830b1484213818483bf272c301410586ee09cc21b825903be041200ac3bb16e200543a4428796722c8c1178b0a84b3009c4f78000820b00040828e2d174e09645de427380021c6c2aa85b884df10ec1408a8702b909463fe8991120e116c3ff42318462111c22e8980846325b42258968844f2ee45fa822b171d089663482371a91087e5c78c13046e2fd20e9c3df20ba1aec6974117822e37520adcb5d16ae08dc0ad419798aa065c1178237186d065e663822b18d5061e572822f15e5056e17d8b5c82b3006c0e9821e82930a0476c411d944208ac50d40dd9946342c1158717189902f66668d31045631ca059c62101662362058c5e90e9e15fc8054069889e05ca02ec40d18f100462f5836a800f017405880070022000423480690462089c7968b8480d32eb41158f2d170d01760348007017a0cb402e86891af901760348007017a0cb402e811c817b004415080010e3200441bb8007062d02c603480070162017400880bd019e037413782a10dae0cb44558b5f0ed2059440040dd800e0044112800080d300440008007017a09d40348f2d01b9045e08b822f0456317a08bcc33046e32e206ec0110002001c06e805d01621cfc1cb82a10e3202f413a806881bb02c402e8362800f004400081170542065c50380dd000d04e600e80250299001e00880850002045c30b805d017a033c09c800702ca19da09cc71b0aba000430b90270bb604766a88eb4822f00440008117023a06742aa80d8823b009c08bc011000202f413a8a071f6a107c00040dd86ee04ca058c01106aa000405e82750c2e01a421b82a108d20b7c7a740698e6a119c333830c80bb004470c805d1186004405e80af0e12033c7e88d0080bb004437f805d118600040348e7705fe2de449f829900221bfc18b4069817a02bc008800104ea01a44c684a5023901a600880010dfe01a202ec01100021c14058893700b902c646180bd00221c1c057800104ea3cd439d80b101ba) (ReplayFast.packedGroup 6 0x17340544213861a02a2100c3af09be011c2d241e78cb618aa0e2c33d065a0d2a0cece0d1fe10226044817f065208820ccc4f30479063e04f8f728307008412a81e30aa6066205cc4d30a6a2a6c7c68452806f12bc3038055006e18044e285eb094612ba02ac5eb095e016c078805480b717a42f3805b017205f60b882188173016c7a78ecb0a72181c700405b8c0e17a425785e50bd618042aa80b91e2e16e410984af0aaa16e42f585cd095e181c2f480b90aaa16e402d816120ee060c04c8d8702ca057c2f3808f031e0cd401b85eb01c606747c6820102fa2c6439f8359051d06763008607006e32b202dc601095e181c2f480b90aaa16e419a895d0132179c047818f006e17ac57c81731b66288c076818307ca1c44377805b195902e679686070c0217942f385e90aaa12bc2f5819d0902089c05c809902b902e622980b902b9067629985350916114c2dc8f52831f134c2408dce81b3009c0ce855501b2128a004c52d021600246ca418b89fa3cbc27840878e62021a0b5c4c102d505ee00e892a82f3102c212413b9f8208ec1da400b8276002a0bbc093022608c209dc001027616e40088133002200dc20a854a827704ec30a8036827715540008707002204ec7e08daf0559058e6318ad882b305b44c841558cde0ffc042801102aa0a9c26d81f503fe080c0b18a95082e10540bb8a47148228b451c8a1b02b228f20bbcdc3081e3efa0b1c0850022055415381f5054505565038a45140e0bc40b18a2480d31a5c34e855e802301a4042802b000200440ca802702aa0daa0b1ca43046a28c20aac5550339050e3f4877f073904e61a5835917922ed41258ba0823b0c146d240e989de26da070c10b0fb903265a48b4d0c662d2a043cb1b1f122ba203dc6a71efa13ec4d28db480f30c1c1ab4061818636aa02dc5d31ebd016613e804b800e2642022ccd319ae0eec588403182c60fec44e40158a020c2c0538695009d002e172800b00b2016c7c5903d026214cc0bd804b02e6043408387b3008a018416b82070ede1b941a3860907fe104c1a885790eee00c41e78a5114b6076c00a40618dce1054043404580b6012c0b98143021a002c02c8dfd0a06158424a82df0c2616440ce8d791b5e0c0c36d85530d5a368c022882506960d741cb404b82e2057c025816102c6002c02c805b0a0615244c88dfd0a720c4c78a8351001e009c10d8289105d012e005805900b6140c2a48dfd0606050438c81710435002e81e85030a92018408680a90126041c007800b00b6012c064824102e201e483c80e100f60d72070c29506bd01e603081710096091c81e85030a92043402c80a90126041c007800b1f161bac7eb8f6100b6050c3d986e7132237f42998fd507d23db42928499097e172c2c5859906260afc03c827d0516204a03cc4cf0eca2a145288a9114d215c40c740618192024c281853302e601e4051816110c9012e06485030a66028c0258173128601e2025c0611bfa016c02c80a30152032404985030a9226447c5903d1c1a002c0a886e5009601ec818835c80f73e2c0708360809740f4706800b0062050c0bd85030a660afc18182d1059a062c26f804b0a323bc4557817680c337f402d8059014605ec05480c90126140c2a4903d18f601843f481070f66050c706800b00f60fa46bc86f320f23702064c0a91d8237f404ac5391c0101ee2998eb7023a05e2030c50302e602a4796887500c20f2c74c4061814605c478a8d8680b30164030824480b33e2c81e80591b3d012e08681070f663834074804a80b3016c2818549060607fc03d8045012a2714738805901263c5475e4059a07a01ec02d830303fe011404a8ad702f608040f981e7036a140c2a489911bfa04c40648361138a3f543c482590d92024c78884051c1a00c41a9823900b22cb469e8c9d1a6e0eec4a6405980b234fc645825d196d01663198d39165e31841dd8058812b3e2c7a780e12061011681e804508523bd203dc05b03e607fc18185030a9240f403d8763021a02540498e0d01d302a400540958ec61334412810d1f1640f42998171022e1b94304407b80b6079c0ff85031fda018404980a31d79018628185491389016e0308139020e0434007807b0a06152402d89c501250186281807b0272016c7c5903d00c2367a03dc5030a9226446fe8f8b207a14cc0bd81390206043402d807b0dca05c42788155009a02540438093089240bc0c5901b0ff620fc1304095827201ec7c586eb02e21b94281805b0a9240f429980a9012a292c3bb879f0892050452840878ab608a4304407b8272041c0868f8b0a6601ec1a88d87001e024c0408087010a08a441285250dce0b5c36885030a9226446fe8539105e097c14485fb056a25f203dc5030a9237f4703813900c240f44c8817b0206043402d800920e241743fd80e9009a07146bc882500f625920e2c415038a098647a88eb11de0f1447641699af20d4a09cc5030a6605cc7f78f0f029a04e40b4425f97f22fac1b68bd08017002c1d68dcf0919096628187890a7220ba12ac1e31f2d094e24080c2846305cc7978d868447009c34041879606061c11b822b1619045e6bc86f306960d7436e8daf022d02f662c80bc83bf3f0430d41c988b2037c39087a31c3d067e6388c2f03922bd20c2c02b0b6105de28e85ef14d21e0452841698fc2)))) (q (q (ReplayFast.packedGroup 6 0x55411b8c6518de2bc420d8b5a82ab2ce41dc8d4482870ef41db8b33045e2c1a08bc11705f6256a08bc34112b5035e1a689728177149c3c94099853e1a6c6bc408b978e2b4c0ed8bf6800b022c00280990fa2035a04cc005013217c405d865718ba15dc08b40bb800a026404580bb01e2197412a4099800a022c04c80d7817602f607880b88133001404c814304a9026600280e3013207ac0aa80bd000a026450381eb01c6022c5fd80d716da09a4644409981322ffa06bcbf901c603c45fa841b168502f605e80d7000a05b412a808b017615dc06b801882db02f406b82ff000902f65c5800517f202f41168cb502da03c40c2416d97f208b4002808b030e32d405d8cab0cda05f40718254822f00ac30140d78116001433486630175022e04580d68173001c12a408b800e00a40458005017205e404f87e9073e16140448117115e2ffc14f8de302d905e604f83988173022c00280b912e6023c0c783730de6130c04f80f103420a2205cc497011600141c68bff115e0dcc078816d011e02e45c5832f0e1d035e00382550009022e20b8581000e0932002c285000a105c2c0824d0d161f2c27c84971e5a13ac32f808b0cca1b9c37587950602134c6ab8f0280230fa44b94005850a001400880190b0602fe50385cc8033027c0b54011800a0a1405f8973090e14ec3cb823312a602ec53e8010800b035c40f8285082a036413a8cdf03a60a141288ce1187e2c4c4e48415006e402c2bf8ce3000a22940128019170100161428a7f000a05e46724251882a15dc330824d806e402a0e9c66503a5035e40f8bf515a6035c5e340b981720ad2119c0bb12a613ca111cbab00ad074e40f8ce516520044068822316e505e620a8d650dce23720aacafb164e09a455f41438cda2ffa0a0c04b026b0a4409a413d95a62b2c65e8adb15be2b742f1864105ed04d614982a481cb239402582a511da21645df88f0811702640a1881f178e022c6598ad319d619940a082411766092c5cf8629049a2fea06ac0f904b1022e04c8143178e28cc518881f003a039432f808b168603540e98bf48117197c00e808b2055039609e8099026a25cc03e80e50016105457e413d813204d45f9871717162fdc2b48143178e04f41d981550152024c1c587ad0e8a1d547c88bfb02f21bac24f41798c9e28cc5188099046605e4373904c84672fd4776825082ab050c0aa8228826b00740a18bc7103e105c3458c2d07aa2fd406a8b4310be40aa04cc16d149a08a404c8a07032902665268099026908a611485cc8443132c3ef8ff682fb32a420d8b6282db023c52682df146628c4333832f18b905ae52680552015022e69985071f1e00742bb808b14fa1b9c2788596811734cc2838f8f0116047c0bd41438466091202dc581082e293402d900a827b2e2c0e78bf681cb2fd45f983b717ed02fe110827c81770f9c4e389728113023c04c8d611b5602ec07180bf01ca027c52680891e5a18d42e64089811216e436885530aaa18bc09bc16d0095022624d8537066e022410340ab924e050a046c207066e023201cc0391bfa002c18a82e50156033439f8be481570984095408d8dce149201cc00b0a66059436f80391faa02341a180931d6a05947ae8d791eda09e2046ceb5004a1b7c04640399d6a009436f8533007202360558044807300e4022c28f066500e609b80931d6a009436f853302d600e4246842704a500e6005803901263ad409b89730dbe05946fe881f02fa249c788813d05060b9417880451eda02346bc8f5d03f501160498eb5004a05ac0b280c3062a03ec022823903f50bc60498eb5004a05ac0b28bab0bba0ff4061831501f607ec11c88750e1904f675a897302060bc44c8897f09ce267409e889a868707ec4ae842c85c70e8c171849b0c750cfe36f8618866b0eec4b9432b9c72192414f4329800e0a7a193cfd512e50c6e72e8ed086330e944b94317821e13f478a8230862739a44b942f78ad60bdc2fe431180424074641430d81da081a000c0011f31071600081c48273000409c430b80021d4a08bc001022d0c26000836e8607000433c41418002050217fc0010d990926000824885f700041a742f1800213d2172c00116310b7e0008cac85af000459b42c180020caa15ec00110890ade0008d82856b000439542b3800241a2141c00105050abe00083be855b00047d942ab80020c4a154c001055d0a9e000895e854b000447442a3800223f2150c00106350a7e000870a853700041af429980020c62147c00106c10a2e00089648513061c0cb83bd00b90a1606c819480e301c44b9428187ce25ca03ac07512e509f642a8665138d09ce04980a317b60626056818884df11d4768426b868616ca130c00106b5097e1228bd684b3028c05a42558002271211dc00112c5046e08d8dcc8443197c3308220846b0d9c6c941b1858e372c0d842219a4a2ca41dc8d2a8313057c0c441019b0e040210dc00112c104ce0008310801313e400440cd80020d62008c4eb043500060088001019a04cc00080cd140e0c3210dc2350436088462d421b8436410a11acce5043633f2119c007055508a638b8468844308cc5fc40cd8022000401380cc843708d415442199a4e33141158c688427084c660822b18cd084e11b822f186900ae01580a9000e027c4e282188057086401582128433) (q (ReplayFast.packedGroup 6 0x7c39384f9020a002418a80310d5200cc08882950a2e05bc4928dc48067001411f8687042a3f041d38dd71dd21f7c32c8f93125100c600282470046001400f83150fd200bc6da8c7b0e4e13e4019803900620c040bb40398fd21c9c27c8589020a001435883a3125100c6018829f0e4e0f1c0118005003e0c543f485891b6a19642dd8e9b0de61c44034823d0bee14840b940338a2a145c379871102e500c600487e90e4e00bc00f802318f636d40f98031000a091c70485450a660c5427c81050746024c0d484df02c20f1c31281588063001411e831505960b4409583250a7225fc67888cf055e26ea011c023032200bc2c487270fd200146da85c90ba2170435880ab053d008e39385890fd2001401886b1074e00bc27c80330046007c08280091b6a083c0d285a105ca091c13880051f820ae41308093047a0bbc0e28d0c80631fa4017872709f2008c0828009007236d437580311bae01a427c83eb09a60c0409b8d871b1900c60048023007236d410786e50dd61fa43888589005e1c9c27c8033003e041400283c7007e015c02a82e5034a01a401884df0a2608f42fb403189ae00c43ef40578b3e196403482b51b1a364404180fd008e003a02ac4f9046228bc4c7403f841e13e42d0806909aa13743728033006214340d182d9020100e62c4802f0046002401c8f2d0de63a6c2d0820f033500e600487e90e4e16240828f2d096a13e401980050de6145474d83a71bae364407c8039053e19641008258807312d4002848501261cbc01c4033800a1a6c38986d480470014121401f801200bc3f48727003e13e4019880d096a00146818ebb029e05346ef800f03c2027411e818b0dca0acc132401f821e1fa2004c009004600142228063003e041c05a401f8012008c22280631e1500260048023007e0e7c2c2839907920f5c2aa85531b72247c02b8e9f00aa1bcc0328f67022a03e400f8da30a8e35e40398007056e012c066873f180e300c31f8c0480e71bcc28f8d79000a01cc14f862704923c5c4044073852e19d4316820680cb0024011803f073e16147e3405b800e0ada01fc0091d3e008c01f85851d9e1a6c253886d00b60a84181800713220b7c688405b800a01940bb403f80121bd401f84b309760ca201fc0090de61b7428a86f5000a024c02a8113007600fc02d807d07aa39f449385630651016e00480050126044c01f803d0046042c0bd8dab02d235e437a80551d3e01941cd805b0dee04fc08e815d09260334126405b8dea0ca4379851f0dea249c37e80ff091901560028a4c802f0b2c16440098c8e0f241ea8023185a015c74f80090dd61c4434d801700aa0b945f740558a9a13e4002821d0a820154039885d060602c468a4055892e023c02a40178dd6001425780690b161a6c1d982a1036a07fc5cb8b7f014a005c610400980b6027c27c80091c69027e002809f0a8208740478d9101261f7a04fc4f91c6a001410e83c1095e0c54099807300ca023c06a856280b7016c05c881f009600141e084f9095e027c17280bd052602fc1228cd4817f116c4bf40bd800a08ec153845b1a1e312c6848d130aca16b419d40b980be14b202dc005078213e4257809f092e150402d807310ba0c0c45780b90d6234541f88237101d02e600288af043a0a7a02dc0050a8213e424b821d011e1f8402d4057800a091c02b409f8d3611da047c5330a26145428b85350291016e002817680af1c9c02b8db500ca1c443f484f90461015e63b87270b123e0c3f481051d3e001437a86f30a2a3a6c05580570d4a166c33a829e80af13e402ac7e102ed001602a8005017e015c02a80050ef6081c7da815700aa00141038fb50ef60cfc02bc055000a0b7402a80051b86173202ac00501b100662088386800b001404f80b8800b00140788055010a130c02b86f30f3e006410f400580aa021402b81df00b6001400c88a510ea00a4047817d0cda0952047c055010a015c0c281de80b703b4337405780aa021431a4055803202f405c800701da027c02a80370c0a05ac02d858301c5015605c809f01da02f400c819700aa023c02b40e3800a08641f38973161208ac0b1408f84f225cc393817900090176209839e80af33146a4822f1a4d01563e881968033001c12a805d003217ac04780568033038c02e805512e600642bb858101da00140a18155077231941158cbe82ab056c00241438f0a001200cc00700320172071cf2d00bb027c02a897301c6017439385c501da050a02ec973061a00140c383b9077a01740d08212828700140a1828702aa0ee41178cbe81c7038c04784c30f3e1bca071c09f00aa25cc07680e3010a17c400284c30de63dcc0b6800709861bc4360822280ab02e404f843b04d2207c00380ed04fa015413a427d887609a440f80ed04f2038c04788af01622a1c26d873484f31f441b983e684eb402c3028a72816309d40258237016109d611b898084d3033c05c425387ce0cd2128c46d12e5093639f8c02846f012c22b8974844b03ec11286d51b1e411a119cb87158e034459e422d95be2d3c5ea422589f61d1a0f6ca07045107ae283897283a707b45db40a597ae30643228c20810f021c0528abb0e962bc20c7cc13182a18dc5e64179961208bc0bc417d87ce25cc1128179046e058a0bcc2b11a8505b60b683bd076e2bbc11b8b3282db) (ReplayFast.packedGroup 6 0x1c5c01e807b003a000c2bb8057004e08a45138a25178a01545e6809101062f5c36585d70b2a165c01c87e1028a01da01cc07100be020c047859700720a62048c04b036a009c114846102b901fe03f81bf175218f45d1407f9e9a2fb203dcacd00960a4403f4057836a0084001807b053a015a03dc1b5004e08a4001807b0cbe188a03fc027036a08a40ae407b804201fc0fe8002804f008400181b5004e066402bc76d009301240dd81c1170d012601089711735009e0138005000606d4024805701161b2c2ef8091170e026c07e807b1796006c2ba83850e861dac1c482410801026e0da80030d962e1c2ef86310cbe19545e88bd30bc2026c1ff8e9f0801026e00181b50ade2b0400d8b7b1796051c74f807b02d20282048c1b50006015c013804901161b2c2ef81b7171e012c31e8643172a362c5c9408b807a3a045c44057804e014e010807e8093009c010807f004e00f40108b9d000606d436580490bbe2e8a024c003004e00f40108b9d0d962e6c0da80491b16012c31e8ba8809300845cd8ba70c86012a01ec021007a2e6c0e58b82807b06fc0dc8b86804f000c0da8198804306d4001829d000616640da8021170e009c5e281d1151e2b3201cc01d024a1f7c03b8090804f00845128a27000616640da902d1f622a3c0d78027009200e41ed4021800616640da8021007a2a3c013403d928a000a010c0030042081c2bb81b5045216640f88661009637bc1bf8291016a015c048809b0a621aec3658a53007a08841d8403d93f2075c516402781a603ca010c1b5004207b40ca4021804206d4001902d0b3205745478233039a072c5684021836a000c2cc8465000607bc01081651be90086010800303de06d48168dc3032a05741198cb3039a009c56a4021836a29bc001c1b500a6000c01083750116275406881d30346050c00e803d040e0214007849b03423e6c09b40d1940e00841ba80030116275402981d30042000c04589d502860552045c1c3036e2e42013c95b063e0342010c1b50e2e008406e8053036a056c0138c1d121e08f40aa402782b6008406e8053004e08f40e98154804f056c06e8003011606d4013823d203604f40ed8c1b183e2f7c0cd8bba82b706d438c4021800600840c181b502b5066e19185e305ed00860c1802118f903760018053036a1ce40c180211b7a06d40298003004e066c2a980dd034a060e0c181db149106962ab85530361060e5d281c115b503760018053036a03740adc141009603bc5b286430c8a306a001c053179e000c52a8b9b037a2e1c01081b51b7a06d40de8b871a2e2eb411481f917aa15945e38bd10bc6056c5e18eb10cfe0bdc19c85ad0f8d056e0da8d1703f22eb46bc8bc712b6268c19082c51791000e5128a2700a606d40a18003059a055468b8375007a3e6c5038137879a04da001c143178e014c0da8a7903563e941ba800317a6056c38b8d1720362f4460e8eb117aa178417b414380a606d4163814314f20dd20adc7cd0306131c45b801100ae07ac14c405380a606945e78bc503ba056c56641a59c8a06d438b81a480a7014c7138be903862e72029cbcf00a62f120adc15b1c8906960da81a50352190402541a997d2075c0df8adb174a00f40d7859f183a012a0d2cbeb03b2306a0aac325027f0cb44ad40d181a22ac478040d181a200f400e813f1b860214007819502aa01dc0ae40d196822f0c56780d1027e370c0ca815c834730145c681cf1791067e16a82c7059a0b4c6d1900103420f7428e8a3114520cc40cf41a1855a28cc515819f863e256a0cec457009503b604480a301260624752400981da0024078419785f202240af812b009602a404980a3067a0a4c4bf81811b76116c0568e9c832319c40b1418b800a05720c3cae30095061605486be82fb043c27e83171c1e3cbc1558523096105ee319804a81bf1d7439080de82f3012c2318293068a09ba0b7c00504e5033e067886a82db033c6914077819e01da0b5c0cf091d031e06780c682d3033c6144163819e0aa2079c0f3103d02d605a881e80bf017c40f407180e2207a050c0a1103d0576526881e81df03bc40f40918122207a04dc09b103d039e073881e8113022440f4015800a005204ec09d1ead056e0f1831082b30014195415796ea0a020aac161033902ee27180ba8277001409d414b800a1b220a4c0050d610176014805c8287078439c413f89ca08f2000c001061504e600280a8823b1ebc09f4115800a12fa088c00501250276002809c820b00141e0410187660e6207ec3b30bb903c61f5897281db0f8c4b940e3872225ca06cc46f12e503561e98972817b0f544b940b9871a25ca05ac47112e502c61e3897280db01b44b940ab8b8225ca052c38f12e5027e1c98972811f16f44b9408387c225ca03ec5c712e501ee1ec897280e70f444b9405f80be25ca031c06312e501ae035897280d313e44b94065874e25ca02bc50512e50156102814a809f0014027403f833e095c0ea8e1a807314c433583748067174c4b9403192e6121440f402f890625ca011c47912e5007e002802f0b1204143f48727004636d463d801f0d3612cc03d80311c520fd401c823d03c231ec34d807b03e6001401981c70126130409c4039800a1b4a019c0050a2a091c3794031800a1fa400f869b048e35e200fc02f00461fa42c48c7b1b6a))) (q (ReplayFast.packedGroup 6 0xae049802b02d6031c14b87828057024c01a8305092e14d421385250086082c11c8dd30ac61af435c86a30dc62ffc71a80e10056098401b4035898200d2021c0430ece03dc09380c48083024c014802d0172038c24b801902ba035405880bd00e6007c106821104720a5c0b585350082017402f85590fa63634021876707ee03140d9812700a6368a02fc029005a029406a807308ee12b40b9405d82e212ca020c02d005202e40ae80bd003e0354108829702d614d410680e3014a125c0588073008205840b88d870ece1ca4023812f034e143426f4041805a00a405c815d017a007c06a8211052e05ac29a820d0126038c24b80b100e6010421380430ece149408980c5024e20446d182d901ed01060168029017a007c06a8211052e01cc058801d02ee04bc172829f17dd0076020801d02a50106087880d061e05f2014c06900c600a4034801d0152010401f815d005a02f4039843b070609dc12787a90e3e053c08180bb05461adc454402980ba01a400e85570aa6024c014806102ba00b406a80b1017a01cc03c806b035a053c75e8d511fda017c03382d702822f3a035c06900c7001c031406980ba154c04980a900c2010400c815d005a02c400f80670de63a6477b817302a219c40b585ed08723664062406795ee0172031c05d0aae024c0148061005a035405e80731df6053c13688871aa20a7c02f8c2080c3161402e405f8082006402f8d790535017e02f80410032007c3798d790dba256c08b83a118a6311c19182391865017e0038041003200fc01685690dea1bcc6bc829f0d5e045c14d818d0e821d143e487550b6a162c2a7858d0bda1a3c6a04041800e057402080a902d5010602e804115ed014e029820d05b604aa029c2d10255010601685370032057406a80b1017a01cc00f805d0b0a027c14f804100a6017c17784c10d7a272c77b81510872058c07b820c80bf272c06040538936146406180fe80830adc0968da30de5006601680190082014c3e5815f01b214d42c080b100e6125c0718db30dce22741fc82ef1c760a7a029c041005a006429a84110b0200fc0ae80d5017a01cc21d801f00ba091424e849700a6040c388810f02ee1b9c8268427046632cc11685731b920cec3a087730f9222fc45188530d262d9c17c852f01d1014e020858108221bac39440418f96091401680e30032012c29a841102ba035405e8073003e09047bd842700a601043b38161021622743748e348083082c09a8c9b1902097467f40198052006424b815d003e00b403980bd016203542c0841102d619a4332802900323dec7ca8537087a0904040815f20f6031c4d8804300821efc10585630d0a183c355829906123214652824b19b5015e3e5820680a7014c0758651040d00fe0ae802d01aa02f400f81b5007e057401680d5016202f4039801f00ae007c01680bd01aa29b404381b502ba02c4039804b052201545448a5103aa280201fc4a9032200fa02bc1b502c619c40b3810900aa2acc0338a0880ab0f74829402d82ba001c01680a902d900b60ae802d0b0a00a40c2402d805a00a40548100805b04e408e802c805700ac112402d89ee38d40168007019e042c04980610129014e215816a803f04e400f403d83ee058a01bc037027d00e6488821a806f12ac190831f193d00d602080c48057005c15d402180d60082013c2510096116c001402180c6003a00ec123023e096200dc20302c5000e0108bb917ea000c19e832100130ed44ad400380122f3400380210072089c5dc8a3d17ea28fc601801b182a272c01580031746096c5a3842f1f7e0a6c4ad817f003a09141a981728007001c0018a3d147e3e74170803c8037000c0108007177209741318ba3168e379c01e81e902c6039a004c009007200845c78003181a15d400d822703262fd2004c0390042089c025829302b9000e010803900a600242bd80210072089c5c78a3d147e3a7c56c8003040e304c01486bf183219b40138a1702c600d2013c0390042000c10380090af600a41cf8927183219b42e4829e8007008401c8227048a002474f8ad90af6008401c8227171e000c5e6856d004e00a43e587410d7e12743e480ab18321bac60b85730d2219ec08a4009804200e41138b8f182215a402a8003040e1f2c2c0841700521afc0c687410f923064034849d00722e3c6088569006e1bac0048c1700ca1a4433d855e80ab008401c802b000e008401c8227048a304c0258c110c66305460c89cb005201541cf806903ce0c64004405580722e3c2b48021044e16bc2d5802900aa1afc0808585093a305c36c8dc880ab008401c8053844e02a201cc005048600e201ecc1115b2094c6064039979a00e41238c13004e00845dc803d03ca014a01ecbcd007a012a029c24b174500d601a8ba28043012c0298bcd0072090460986310042164c01e40538be2305411c8a071826087c3e8817b182101260038162807b190c3f140398072281c251403988d2021402584db0041009e0258135031500765dc832317b9000e00181b5004e08a4311801d009206d438b4021831e23145e98643184500760018027003a081c0fe807a803b015c00181b50e2e00f400e80fd0d96014a00ec1b50e2e00f400e807b0042000c02986cb007100f601e802101162e7201cc04b052201c407781b51b160a8403f401d836a) (q (ReplayFast.packedGroup 6 0x27c006801900e50036001800b00720014005800900c600640c5809f007e1d74390806f0012002c031800e801300140c5809f00d200340158009006200dc008801b003a00fc06f804d0025007600580551341006e00080110316027c034800b01560cf403980a0801317e40048011000a062c04f8069001a00fc3ae80df0f82013403b85a70027015c0194009800a0cf412080088023000400580791295003e0008043007e1d5c065900f11b50036006818b0016025401389a0801b0004002818b001a027c034800b0106011c054800f00fa021c01e88c8801f062c023800b1291003604f8329001d002e005898d025a35ec0008089013e02b4042400b83160014001809f00e2001c005800f06523df4006400f800a097c018400b800a04440388061013e008c02e8c0b179228d4194805b00920074017803b025201b400740038262000643c801100160bcc041818b00f61ea438f809f004a000c00080448007062c000800300a6142418380128007002c02540018106062c03d87a90ec2027c035800b0222000c000806103d6006c26884dd024a048401a88b3179200fc02482e900ea1ccc0a6401b8316002c035800300c207ac04f801b029e0134033401b8316002c035800300c207ac088808300f61ea43b0809f020e0434010907100ca0ba401f4013800a027c051809300ce013483840118036024443c802d0f3a032c008818b0b52004a008c005005a01643d187c10f3a032c0198007002214240c5809900c216a4026802b00ae013c2d380370bf20232008c005006600b402c87a30f821e74065801f016a07ac18c80990b52013400885a7011a17e4014401f800a01840ae401b81222632009c175031602bc02f8f950026007c00d40919bfa14e40058175012102de02180af00b21152013c0270515011e023828a80c7018c14540678392019a058c179051502ae18d828a815309ac14540a58dda0a2a050c395051502765be828a810f021c1454097855e019a040c08100cd023e739828a8117101c03340838a52019a03fc2f5051501f617c828a80f30bac145406b833a019a032c341051501661a4828a80ab0d14145404380b20a2a01fc371051500f619e80ec806701c40c5401b80ce0a2c13d807916d200f403281568027019c145827b00f22da41348067051609ec03c8b6900922d645b780130672006c0f4875116ee2b145b040138516019c03c827b16de2da45ac8ac3067201240098751036a1542017c0610066015a016c09d00cd00a61948030803b0184189805e802303c40038010802f0134028804e801b0014051815d005a00ac014811112ba2adc07d80f907ea010c01f82c1002e08e411e8241051e00bc0a886c30d321b146ff800d00aa082425082c30039015e030805680cb07d4024404f809e01ac03e808f1dc5013e00882fd00ca1a6434a804e80af017c003831901ad00960af8069022205cc012805701b501be03480a30126062406d4057815a0602013c04700ce015c01382eb016e21da013c057004e002c4fa402781061d74390875b0e5a015c13d806913ea228408d802700de27c202bc00504f60bb4350808b0eb61d743cc872100fe02dc0cb8069113e009c0378894808f019c13d80690a52011c02b833d000a03b202bc09d0f521d8415f827b06e202dc172404780ce02743ce80cb0a720afc13d8329012e061c02b828f008d025e15f839480af38c44604047808e33a2029c0290a7200141948057006238846b881050482014a025ccaf1fae025c34e8329029100f601e804a813f09fc025406182720184025405f809604e402f401b8036012a04ec4030095026e09c8e00813303d402540958272203a048c13919e102365ec804a8117245c025408788a2012a042cbdb009500de01b804a81071df402540818842012a03fce53009501ee7a3804a80f3116c02540778c96012a039c16f009501c6034800280d72f8434a808f009d01a60258139017d019e09c897e807b18c401e4063863a17fa030c63102d9017e318816a803718c400d405d863a045a022c04512b5015e0ac895a80ab0b8c4ad4053846a256a000c31d0001011e09d895a808736a44ad40418296256a01fc1fb12b500de31882bc806b0c7415940319f82256a017c09d12b500b675a895a80571b7c4ad402982ca256a011c31d0535006618e8260802f085c4ad4007805a01cc0038e0b012609440118533003e005c7b68029048a0062014c7cb092e3efa00cd03700ae125c04681710dd638d200bc02d000e00bc025825101aa005c3158c1c802f00b4003802f0062058c039804b04a2008c06a80b1017a007c00b862b01663e5406440179e9e04ac3888d790de6098441587231dd5001e014802d0172217c00c8029005a02e424b803f02ba02c40398007009605ac0b181350a6a005c07283a309be0adc353830319b5005e09982a100aa005c16786a707460b9a00ec53704ce3e5450640198032010400f802d00e602f405880d502ba00a405c801d092e0c540cf8007041605ac11c8535002e0b3c0aa4019808200b401480b9014a0c1400c816502e2057c066873f0e521b146054019805201041828093003e00b403980bd016203540ae8019014a038c05c8497005600d429a80d90fa6158c260817702e6011c388820b0d9e08e414780991c52055201ac00702d5) (ReplayFast.packedGroup 3 0x24000800302560cf4044809f1bfa0094390875d001a00fa001c00502ba000c007800b05d2001c052400b80120004034809f00160cf401f80df00a20c9c3ab828d001e23640598080801f0024000800f00160cf404f8069012e004c01f80110eae037c2fc892d00a200c419386f91305004e1748007132500460008119013e01a401f808f0eb2143c28887790115003e011800b8016302c02e800e8017002400586f90135003e020809d013e2f22006c07d1325001e0028009000201fc0348ecb0a021be405380070d32005c00a80b71145002e29c80098002002c0c580690012003405880a9119200040c5800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21186 : (runProg 6 (evenMask 217) (s21186,get4 s21186 0) p21186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h63 h64 h70 h78 h80 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4465 u26 26) u63 63) u90 90) u127 127)
  have u81 := (R (R (R (R Z4466 u26 26) u63 63) u90 90) u127 127)
  have u33 := (R (R (R (R Z4467 u26 26) u63 63) u90 90) u127 127)
  have u97 := (R (R (R (R Z4468 u26 26) u63 63) u90 90) u127 127)
  have u23 := (R (R (R (R (R Z5520 u26 26) u63 63) u87 87) u90 90) u127 127)
  have good : Claims4 f s21186 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4795,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1033,Z5982,Z1033,Z1033⟩,⟨Z1955,(R (R Z7370 u16 16) u80 80),Z1955,Z1955⟩,(R u126 Z2762 126)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5011 u63 63) u127 127),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1212,Z6462,Z1212,Z1212⟩,⟨Z2091,(R Z7511 u64 64),Z2091,Z2091⟩,(R u113 Z2921 113)⟩,⟨⟨Z455,Z5382,Z455,Z455⟩,⟨Z1446,Z6806,Z1446,Z1446⟩,⟨(R u107 Z2274 107),(R Z7701 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z772 u80 80),(R (R Z5633 u26 26) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z7229 u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u113 Z2554 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4848 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z6242 u16 16) u80 80),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z2020,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2020,Z2020⟩,Z2816⟩,⟨⟨(R u70 Z289 70),(R (R Z5055 u63 63) u127 127),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1245,(R (R Z6600 u64 64) u94 94),Z1245,Z1245⟩,⟨Z2176,Z7589,Z2176,Z2176⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z545 107),Z5474,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1468,(R Z6850 u94 94),Z1468,Z1468⟩,⟨(R u109 Z2326 109),(R Z7776 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3395⟩,⟨⟨(R Z960 u17 17),(R (R Z5701 u63 63) u127 127),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u43 Z1789 43),(R (R Z7312 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2616 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1131 70),(R (R Z6274 u16 16) u80 80),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2052,Z7426,Z2052,Z2052⟩,Z2853⟩,⟨⟨Z341,(R (R Z5244 u26 26) u90 90),Z341,Z341⟩,⟨Z1383,Z6740,Z1383,Z1383⟩,⟨(R u43 Z2225 43),Z7614,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3089⟩,⟨⟨(R Z591 u16 16),(R (R Z5590 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u23 Z1574 23),(R (R Z7057 u16 16) u80 80),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7815,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3493⟩,⟨⟨Z995,(R (R Z5773 u63 63) u127 127),Z995,Z995⟩,⟨Z1859,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1859,Z1859⟩,Z2664,Z3829⟩⟩,⟨⟨⟨Z175,(R (R Z4951 u63 63) u127 127),Z175,Z175⟩,⟨(R u23 Z1163 23),Z6332,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2068,Z7465,Z2068,Z2068⟩,Z2878⟩,⟨⟨(R u70 Z380 70),(R (R Z5314 u26 26) u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1409,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1409,Z1409⟩,⟨Z2242,(R Z7655 u94 94),Z2242,Z2242⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5612 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1623 u87 87) u127 127),Z7089,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,Z2522,Z3619⟩,⟨⟨Z1017,Z5828,Z1017,Z1017⟩,⟨Z1883,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1883,Z1883⟩,(R u49 Z2682 49),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4808,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,(R Z6026 u64 64),Z1037,Z1037⟩,⟨(R Z1969 u6 6),(R (R Z7374 u16 16) u80 80),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u126 Z2769 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z5028 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1216,Z6474,Z1216,Z1216⟩,⟨Z2095,(R Z7532 u94 94),Z2095,Z2095⟩,(R u113 Z2937 113)⟩,⟨⟨Z489,Z5393,Z489,Z489⟩,⟨Z1456,Z6812,Z1456,Z1456⟩,⟨(R u107 Z2278 107),(R Z7735 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3310⟩,⟨⟨Z776,(R (R (R (R Z5642 u26 26) u63 63) u90 90) u127 127),Z776,Z776⟩,⟨(R Z1754 u33 33),(R (R Z7297 u16 16) u80 80),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2558 113),Z3686⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4868,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1099,(R (R Z6250 u16 16) u80 80),Z1099,Z1099⟩,⟨Z2029,Z7399,Z2029,Z2029⟩,(R Z2836 u87 87)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z5202,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1249 u87 87),Z6620,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2196,(R Z7598 u94 94),Z2196,Z2196⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z554 107),(R (R Z5480 u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1506,(R (R Z6855 u64 64) u94 94),Z1506,Z1506⟩,⟨(R u45 Z2331 45),(R Z7783 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3432⟩,⟨⟨Z982,Z5721,Z982,Z982⟩,⟨(R u107 Z1819 107),(R (R Z7317 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2636,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4894,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1143 u94 94),(R (R Z6284 u16 16) u80 80),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2056,Z7445,Z2056,Z2056⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z350 u87 87),(R (R Z5257 u63 63) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1389,(R (R Z6765 u16 16) u80 80),Z1389,Z1389⟩,⟨(R u107 Z2229 107),Z7623,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3094⟩,⟨⟨Z607,(R (R Z5595 u26 26) u90 90),Z607,Z607⟩,⟨(R u23 Z1580 23),(R (R Z7063 u16 16) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7833,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3536⟩,⟨⟨Z999,Z5791,Z999,Z999⟩,⟨Z1867,(R (R Z7335 u16 16) u80 80),Z1867,Z1867⟩,Z2669,Z3847⟩⟩,⟨⟨⟨Z179,(R (R Z4979 u26 26) u90 90),Z179,Z179⟩,⟨(R u23 Z1167 23),Z6354,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2077,Z7474,Z2077,Z2077⟩,Z2882⟩,⟨⟨Z386,(R (R Z5342 u26 26) u90 90),Z386,Z386⟩,⟨Z1413,Z6783,Z1413,Z1413⟩,⟨(R u43 Z2246 43),(R Z7666 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u109 Z659 109),(R (R Z5618 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1627,Z7112,Z1627,Z1627⟩,(R u49 Z2526 49),Z3635⟩,⟨⟨Z1021,Z5840,Z1021,Z1021⟩,⟨Z1887,(R (R Z7357 u16 16) u80 80),Z1887,Z1887⟩,(R u113 Z2713 113),Z4747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4827 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,Z6124,Z1041,Z1041⟩,⟨Z1981,(R (R Z7383 u16 16) u80 80),Z1981,Z1981⟩,(R u126 Z2774 126)⟩,⟨⟨(R u70 Z276 70),(R (R Z5035 u63 63) u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1220,Z6486,Z1220,Z1220⟩,⟨Z2100,(R Z7569 u94 94),Z2100,Z2100⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z500,Z5409,Z500,Z500⟩,⟨(R Z1460 u90 90),Z6819,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2310 45),Z7755,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3328⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R (R (R Z5649 u26 26) u63 63) u90 90) u127 127),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨Z1772,(R (R Z7302 u16 16) u80 80),Z1772,Z1772⟩,(R u49 Z2591 49),Z3710⟩⟩,⟨⟨⟨Z88,(R (R Z4875 u63 63) u127 127),Z88,Z88⟩,⟨Z1106,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1106,Z1106⟩,⟨Z2043,Z7413,Z2043,Z2043⟩,Z2840⟩,⟨⟨Z309,(R (R Z5207 u63 63) u127 127),Z309,Z309⟩,⟨(R (R Z1279 u17 17) u26 26),Z6678,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨(R Z2203 u110 110),(R Z7602 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3067⟩,⟨⟨Z565,(R (R Z5493 u63 63) u127 127),Z565,Z565⟩,⟨(R Z1515 u94 94),Z6864,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7791 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3437⟩,⟨⟨(R Z986 u81 81),Z5739,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1833 u97 97),(R (R Z7322 u16 16) u80 80),(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2648,Z3794⟩⟩,⟨⟨⟨Z159,Z4921,Z159,Z159⟩,⟨(R u23 Z1155 23),Z6302,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2060,(R Z7452 u64 64),Z2060,Z2060⟩,Z2869⟩,⟨⟨Z359,(R (R Z5276 u63 63) u127 127),Z359,Z359⟩,⟨Z1393,(R (R Z6769 u16 16) u80 80),Z1393,Z1393⟩,⟨(R u107 Z2234 107),(R Z7643 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3100⟩,⟨⟨(R Z614 u80 80),(R (R Z5601 u26 26) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u23 Z1589 23),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3601⟩,⟨⟨Z1003,(R (R Z5801 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1874,(R (R Z7339 u16 16) u80 80),Z1874,Z1874⟩,Z2673,Z3859⟩⟩,⟨⟨⟨Z185,(R (R Z4985 u26 26) u90 90),Z185,Z185⟩,⟨(R u23 Z1202 23),Z6384,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2082,(R Z7482 u64 64),Z2082,Z2082⟩,Z2886⟩,⟨⟨(R u70 Z395 70),(R (R Z5347 u26 26) u90 90),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1422,Z6788,Z1422,Z1422⟩,⟨(R u43 Z2250 43),Z7675,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z5622 u26 26) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7141 u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2530 49),Z3653⟩,⟨⟨Z1025,(R (R Z5851 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u45 Z1898 45),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2720 113),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4832 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1089 u81 81) u87 87),Z6204,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R Z1990 u110 110),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u126 Z2780 126)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z5044,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1241,(R Z6572 u94 94),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7576,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 Z2983 126)⟩,⟨⟨(R u43 Z519 43),(R (R Z5435 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1464,(R Z6828 u64 64),Z1464,Z1464⟩,⟨(R u109 Z2322 109),(R Z7762 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3357⟩,⟨⟨(R Z932 u81 81),Z5682,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1779 u97 97),(R (R Z7307 u16 16) u80 80),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2605 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u70 Z1124 70),(R (R Z6266 u16 16) u80 80),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2048,Z7418,Z2048,Z2048⟩,Z2846⟩,⟨⟨Z330,(R (R Z5238 u26 26) u90 90),Z330,Z330⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z6708 u64 64),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u43 Z2214 43),Z7608,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3082⟩,⟨⟨(R Z587 u16 16),Z5503,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z6874,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨Z2435,Z7800,Z2435,Z2435⟩,Z3463⟩,⟨⟨Z991,Z5747,Z991,Z991⟩,⟨Z1850,(R (R Z7326 u16 16) u80 80),Z1850,Z1850⟩,Z2660,Z3813⟩⟩,⟨⟨⟨Z165,(R (R Z4939 u26 26) u90 90),Z165,Z165⟩,⟨(R u23 Z1159 23),Z6320,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2064,(R Z7458 u94 94),Z2064,Z2064⟩,Z2874⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R Z5297 u63 63) u127 127),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1401,(R (R Z6773 u16 16) u80 80),Z1401,Z1401⟩,⟨(R u107 Z2238 107),Z7648,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3104⟩,⟨⟨(R u45 Z631 45),(R (R Z5605 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1619 u87 87),Z7076,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2511 113),Z3615⟩,⟨⟨Z1007,(R (R Z5813 u63 63) u127 127),Z1007,Z1007⟩,⟨Z1879,(R (R (R Z7344 u16 16) u80 80) u94 94),Z1879,Z1879⟩,Z2677,Z3863⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z4990 u26 26) u63 63) u90 90) u127 127),Z189,Z189⟩,⟨(R u23 Z1208 23),Z6440,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2086,(R Z7492 u94 94),Z2086,Z2086⟩,Z2892⟩,⟨⟨(R u65 Z434 65),(R (R Z5362 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1432,Z6796,Z1432,Z1432⟩,⟨(R u107 Z2270 107),Z7682,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z747 u16 16),(R (R Z5627 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1669,(R (R Z7175 u16 16) u80 80),Z1669,Z1669⟩,(R u113 Z2550 113),Z3672⟩,⟨⟨Z1029,(R (R Z5966 u16 16) u80 80),Z1029,Z1029⟩,⟨(R u109 Z1931 109),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734,(R (R Z4786 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4798 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1034,Z5984,Z1034,Z1034⟩,⟨Z1964,(R (R Z7371 u16 16) u80 80),Z1964,Z1964⟩,Z2763⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5020 u63 63) u127 127),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1213,Z6464,Z1213,Z1213⟩,⟨Z2092,Z7526,Z2092,Z2092⟩,(R u113 Z2928 113)⟩,⟨⟨Z459,Z5386,Z459,Z459⟩,⟨Z1447,(R Z6809 u94 94),Z1447,Z1447⟩,⟨(R u107 Z2275 107),Z7708,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3307⟩,⟨⟨(R Z773 u80 80),(R (R Z5635 u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1731,(R (R Z7293 u16 16) u80 80),Z1731,Z1731⟩,(R u113 Z2555 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4858 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R (R Z6244 u16 16) u80 80),Z1095,Z1095⟩,⟨Z2021,(R (R Z7392 u16 16) u80 80),Z2021,Z2021⟩,Z2819⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z5195 u26 26) u90 90),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1246,Z6612,Z1246,Z1246⟩,⟨Z2177,Z7592,Z2177,Z2177⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 Z547 107),Z5476,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1471,(R Z6851 u94 94),Z1471,Z1471⟩,⟨(R u109 Z2327 109),(R Z7777 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3399⟩,⟨⟨Z970,(R (R Z5706 u63 63) u127 127),Z970,Z970⟩,⟨(R Z1807 u33 33),(R (R Z7314 u16 16) u80 80),(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u113 Z2617 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4888 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1133 70),(R (R Z6278 u16 16) u80 80),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2053,Z7429,Z2053,Z2053⟩,Z2856⟩,⟨⟨Z344,(R (R (R (R Z5246 u26 26) u63 63) u90 90) u127 127),Z344,Z344⟩,⟨Z1385,Z6742,Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R Z7617 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3090⟩,⟨⟨Z594,(R (R Z5592 u26 26) u90 90),Z594,Z594⟩,⟨Z1575,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1575,Z1575⟩,⟨(R (R Z2460 u16 16) u64 64),Z7819,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3495⟩,⟨⟨Z996,(R (R Z5778 u63 63) u127 127),Z996,Z996⟩,⟨Z1862,(R (R Z7332 u16 16) u80 80),Z1862,Z1862⟩,Z2665,Z3830⟩⟩,⟨⟨⟨Z176,(R (R Z4953 u26 26) u90 90),Z176,Z176⟩,⟨(R u23 Z1164 23),Z6334,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2069,Z7468,Z2069,Z2069⟩,Z2879⟩,⟨⟨(R u70 Z382 70),Z5324,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1410,Z6779,Z1410,Z1410⟩,⟨(R u43 Z2243 43),(R Z7658 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5614 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z7098 u94 94),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u49 Z2523 49),Z3620⟩,⟨⟨Z1018,(R (R Z5831 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1884,(R (R (R Z7353 u16 16) u80 80) u94 94),Z1884,Z1884⟩,(R u49 Z2688 49),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R Z6028 u64 64),Z1038,Z1038⟩,⟨(R u70 Z1973 70),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R u126 Z2771 126)⟩,⟨⟨(R u65 Z233 65),Z5031,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1217,Z6476,Z1217,Z1217⟩,⟨Z2096,Z7541,Z2096,Z2096⟩,Z2942⟩,⟨⟨(R u78 Z492 78),(R (R Z5396 u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1457,Z6813,Z1457,Z1457⟩,⟨(R u45 Z2298 45),(R Z7736 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3315 u127 127)⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R (R Z5644 u26 26) u90 90),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨(R Z1755 u33 33),(R (R (R Z7298 u16 16) u80 80) u94 94),(R Z1755 u33 33),(R Z1755 u33 33)⟩,Z2575,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4871,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1100,(R (R Z6252 u16 16) u80 80),Z1100,Z1100⟩,⟨Z2032,Z7401,Z2032,Z2032⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨(R u70 Z296 70),Z5203,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R Z1250 u87 87),Z6664,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2197,(R Z7599 u94 94),Z2197,Z2197⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z556 107),Z5484,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1507,Z6858,Z1507,Z1507⟩,⟨(R u45 Z2334 45),(R (R Z7786 u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3433⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5724 u63 63) u127 127),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u107 Z1827 107),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2645,Z3765⟩⟩,⟨⟨⟨Z139,Z4898,Z139,Z139⟩,⟨(R u23 Z1149 23),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2057,Z7447,Z2057,Z2057⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z351 u87 87),Z5258,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1390,(R (R Z6766 u16 16) u80 80),Z1390,Z1390⟩,⟨(R u107 Z2230 107),(R Z7626 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3096⟩,⟨⟨Z611,(R (R (R (R Z5597 u26 26) u63 63) u90 90) u127 127),Z611,Z611⟩,⟨(R u23 Z1583 23),(R (R Z7064 u16 16) u80 80),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R Z2485 u80 80) u110 110),Z7834,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3553⟩,⟨⟨Z1000,Z5792,Z1000,Z1000⟩,⟨Z1869,(R (R Z7336 u16 16) u80 80),Z1869,Z1869⟩,Z2670,Z3848⟩⟩,⟨⟨⟨Z182,(R (R Z4980 u26 26) u90 90),Z182,Z182⟩,⟨(R u23 Z1168 23),Z6356,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2078,Z7475,Z2078,Z2078⟩,Z2883⟩,⟨⟨Z389,(R (R Z5343 u26 26) u90 90),Z389,Z389⟩,⟨Z1419,(R Z6784 u94 94),Z1419,Z1419⟩,⟨(R u43 Z2247 43),Z7667,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u109 Z660 109),(R (R Z5619 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1630,(R Z7137 u94 94),Z1630,Z1630⟩,(R u49 Z2527 49),Z3639⟩,⟨⟨Z1022,(R (R Z5842 u63 63) u127 127),Z1022,Z1022⟩,⟨Z1888,(R (R Z7358 u16 16) u80 80),Z1888,Z1888⟩,(R u113 Z2714 113),Z4748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4828 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1044 23),Z6138,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u70 Z1982 70),(R (R Z7384 u16 16) u80 80),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u126 Z2775 126)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z5039,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1221,(R Z6492 u64 64),Z1221,Z1221⟩,⟨Z2101,Z7570,Z2101,Z2101⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u78 Z503 78),(R (R Z5414 u63 63) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1461 u90 90),(R Z6820 u94 94),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 Z2319 109),Z7757,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3335⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R (R (R Z5651 u26 26) u63 63) u90 90) u127 127),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨Z1773,(R (R Z7303 u16 16) u80 80),Z1773,Z1773⟩,(R u113 Z2602 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1108,Z1108⟩,⟨Z2044,Z7415,Z2044,Z2044⟩,Z2841⟩,⟨⟨(R u23 Z310 23),(R (R Z5235 u26 26) u90 90),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1292,(R Z6686 u64 64),Z1292,Z1292⟩,⟨(R Z2204 u110 110),(R Z7603 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z3075 u64 64)⟩,⟨⟨Z567,Z5495,Z567,Z567⟩,⟨(R Z1516 u94 94),Z6865,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7792 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3439⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z5742 u63 63) u127 127),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1837,(R (R (R Z7323 u16 16) u80 80) u94 94),Z1837,Z1837⟩,Z2651,Z3799⟩⟩,⟨⟨⟨Z160,(R (R Z4924 u26 26) u90 90),Z160,Z160⟩,⟨(R u23 Z1156 23),Z6304,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2061,(R Z7453 u94 94),Z2061,Z2061⟩,Z2870⟩,⟨⟨Z360,Z5281,Z360,Z360⟩,⟨Z1394,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1394,Z1394⟩,⟨(R u107 Z2235 107),Z7645,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3101⟩,⟨⟨Z615,(R (R Z5602 u26 26) u90 90),Z615,Z615⟩,⟨Z1599,Z7069,Z1599,Z1599⟩,(R u113 Z2506 113),Z3602⟩,⟨⟨Z1004,Z5804,Z1004,Z1004⟩,⟨Z1875,(R (R Z7340 u16 16) u80 80),Z1875,Z1875⟩,Z2674,Z3860⟩⟩,⟨⟨⟨Z186,(R (R Z4986 u26 26) u90 90),Z186,Z186⟩,⟨(R u23 Z1203 23),(R Z6400 u64 64),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2083,Z7483,Z2083,Z2083⟩,Z2888⟩,⟨⟨(R Z404 u80 80),(R (R Z5348 u26 26) u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1423,Z6789,Z1423,Z1423⟩,⟨(R u43 Z2251 43),Z7678,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R Z5624 u26 26) u63 63) u90 90) u127 127),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1656,(R (R Z7144 u64 64) u94 94),Z1656,Z1656⟩,(R u49 Z2531 49),Z3654⟩,⟨⟨Z1026,(R (R Z5859 u63 63) u127 127),Z1026,Z1026⟩,⟨(R u109 Z1918 109),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2725 113),Z4776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4833 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z6234 u16 16) u80 80),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z2006,(R (R Z7388 u16 16) u80 80),Z2006,Z2006⟩,Z2783⟩,⟨⟨(R u70 Z285 70),(R (R Z5046 u63 63) u127 127),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1242,(R Z6580 u94 94),Z1242,Z1242⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7577 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 Z2984 126)⟩,⟨⟨(R u43 Z522 43),(R (R Z5439 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1465 u90 90),Z6843,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u109 Z2323 109),Z7763,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3359⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z5686 u63 63) u127 127),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R Z1780 u97 97),(R (R Z7308 u16 16) u80 80),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2612 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4882 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1125,(R (R Z6268 u16 16) u80 80),Z1125,Z1125⟩,⟨Z2049,(R Z7422 u64 64),Z2049,Z2049⟩,Z2847⟩,⟨⟨Z331,(R (R Z5239 u26 26) u90 90),Z331,Z331⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z6732 u16 16) u80 80),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u43 Z2222 43),(R Z7611 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3083⟩,⟨⟨(R Z588 u16 16),(R (R Z5587 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R Z6877 u64 64),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R Z2456 u64 64),Z7803,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3464⟩,⟨⟨Z992,(R (R Z5751 u63 63) u127 127),Z992,Z992⟩,⟨Z1853,(R (R Z7327 u16 16) u80 80),Z1853,Z1853⟩,Z2661,Z3814⟩⟩,⟨⟨⟨Z172,Z4943,Z172,Z172⟩,⟨(R u23 Z1160 23),Z6322,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2065,(R (R Z7460 u64 64) u94 94),Z2065,Z2065⟩,Z2875⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z5306 u63 63) u127 127),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1404,(R (R Z6774 u16 16) u80 80),Z1404,Z1404⟩,⟨(R u107 Z2239 107),(R Z7651 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u45 Z633 45),(R (R (R (R Z5607 u26 26) u63 63) u90 90) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1620 u87 87) u127 127),Z7077,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2512 113),Z3616⟩,⟨⟨Z1008,(R (R Z5815 u63 63) u127 127),Z1008,Z1008⟩,⟨Z1880,(R (R Z7345 u16 16) u80 80),Z1880,Z1880⟩,Z2678,Z3864⟩⟩,⟨⟨⟨Z190,(R (R Z5001 u63 63) u127 127),Z190,Z190⟩,⟨(R u23 Z1209 23),(R Z6448 u64 64),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2087,Z7502,Z2087,Z2087⟩,Z2893⟩,⟨⟨(R u65 Z440 65),(R (R Z5372 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1433,(R Z6797 u94 94),Z1433,Z1433⟩,⟨(R u107 Z2271 107),Z7683,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z748 u16 16),(R (R Z5628 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z7176 u16 16) u80 80),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R u113 Z2551 113),Z3674⟩,⟨⟨Z1030,(R (R Z5968 u16 16) u80 80),Z1030,Z1030⟩,⟨(R u109 Z1936 109),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2750,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4804,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,Z5992,Z1035,Z1035⟩,⟨(R Z1965 u6 6),(R (R Z7372 u16 16) u80 80),(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2764⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z5025,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1214,Z6466,Z1214,Z1214⟩,⟨Z2093,(R Z7530 u64 64),Z2093,Z2093⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5389 u63 63) u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1448,Z6810,Z1448,Z1448⟩,⟨(R u107 Z2276 107),(R Z7711 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3308⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z5637 u26 26) u63 63) u90 90) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1742,(R (R Z7294 u16 16) u80 80),Z1742,Z1742⟩,(R u113 Z2556 113),Z3683⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4864,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1096,(R (R Z6246 u16 16) u80 80),Z1096,Z1096⟩,⟨Z2025,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2025,Z2025⟩,(R Z2834 u127 127)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z5199,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1247,Z6616,Z1247,Z1247⟩,⟨Z2178,(R Z7596 u64 64),Z2178,Z2178⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z548 107),Z5477,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1477,(R Z6852 u94 94),Z1477,Z1477⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7781 u64 64) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3412⟩,⟨⟨Z971,Z5712,Z971,Z971⟩,⟨(R u107 Z1815 107),(R (R Z7315 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2626,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4890,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1137 70),(R (R Z6280 u16 16) u80 80),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2054,(R Z7433 u64 64),Z2054,Z2054⟩,Z2859⟩,⟨⟨(R Z347 u87 87),Z5248,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1387,Z6745,Z1387,Z1387⟩,⟨(R u107 Z2227 107),Z7618,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3091⟩,⟨⟨Z599,(R (R Z5593 u26 26) u90 90),Z599,Z599⟩,⟨(R u23 Z1577 23),(R (R Z7060 u16 16) u80 80),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R Z2482 u110 110),Z7823,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3496⟩,⟨⟨Z997,Z5783,Z997,Z997⟩,⟨Z1863,(R (R Z7333 u16 16) u80 80),Z1863,Z1863⟩,Z2666,Z3831⟩⟩,⟨⟨⟨Z177,Z4962,Z177,Z177⟩,⟨(R u23 Z1165 23),(R Z6346 u64 64),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2072,Z7469,Z2072,Z2072⟩,Z2880⟩,⟨⟨(R u70 Z383 70),(R (R Z5340 u26 26) u90 90),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1411,Z6780,Z1411,Z1411⟩,⟨(R u43 Z2244 43),(R (R Z7659 u64 64) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 Z3185 126)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R (R Z5616 u26 26) u63 63) u90 90) u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1625,Z7103,Z1625,Z1625⟩,(R u49 Z2524 49),Z3632⟩,⟨⟨Z1019,(R (R Z5834 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1885,(R (R Z7354 u16 16) u80 80),Z1885,Z1885⟩,(R u113 Z2708 113),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4812 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1039,(R (R Z6108 u16 16) u80 80),Z1039,Z1039⟩,⟨(R u70 Z1976 70),(R (R Z7377 u16 16) u80 80),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2772⟩,⟨⟨(R u65 Z239 65),Z5032,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1218,Z6478,Z1218,Z1218⟩,⟨Z2098,(R Z7560 u64 64),Z2098,Z2098⟩,Z2946⟩,⟨⟨(R u78 Z496 78),(R (R Z5402 u63 63) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1458,Z6814,Z1458,Z1458⟩,⟨(R u45 Z2299 45),(R Z7747 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3317⟩,⟨⟨(R (R Z905 u17 17) u26 26),(R (R (R (R Z5646 u26 26) u63 63) u90 90) u127 127),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨Z1768,(R (R Z7299 u16 16) u80 80),Z1768,Z1768⟩,(R u49 Z2576 49),Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4872,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R (R Z6254 u16 16) u80 80),Z1102,Z1102⟩,⟨Z2035,Z7406,Z2035,Z2035⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨Z300,Z5204,Z300,Z300⟩,⟨(R Z1251 u87 87),(R Z6672 u64 64),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2201,(R Z7600 u94 94),Z2201,Z2201⟩,(R Z3047 u127 127)⟩,⟨⟨(R u107 Z557 107),(R (R Z5487 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1513 u94 94),Z6859,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7787 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3434⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z5727,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u107 Z1828 107),(R (R Z7320 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2646,Z3773⟩⟩,⟨⟨⟨Z141,(R (R Z4900 u63 63) u127 127),Z141,Z141⟩,⟨(R u23 Z1152 23),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2058,Z7448,Z2058,Z2058⟩,Z2867⟩,⟨⟨(R Z352 u87 87),Z5263,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1391,(R (R Z6767 u16 16) u80 80),Z1391,Z1391⟩,⟨(R u107 Z2232 107),Z7627,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3098⟩,⟨⟨(R Z612 u80 80),(R (R Z5599 u26 26) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1584,(R (R Z7065 u16 16) u80 80),Z1584,Z1584⟩,⟨(R Z2486 u80 80),Z7837,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3572⟩,⟨⟨Z1001,Z5797,Z1001,Z1001⟩,⟨Z1870,(R (R Z7337 u16 16) u80 80),Z1870,Z1870⟩,Z2671,Z3849⟩⟩,⟨⟨⟨Z183,(R (R Z4981 u26 26) u90 90),Z183,Z183⟩,⟨(R u23 Z1173 23),Z6364,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2080,Z7479,Z2080,Z2080⟩,Z2884⟩,⟨⟨(R u70 Z391 70),(R (R Z5344 u26 26) u90 90),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1420,Z6785,Z1420,Z1420⟩,⟨(R u43 Z2248 43),Z7673,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u109 Z663 109),(R (R Z5620 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1636,(R Z7138 u94 94),Z1636,Z1636⟩,(R u49 Z2528 49),Z3641⟩,⟨⟨Z1023,Z5843,Z1023,Z1023⟩,⟨Z1889,(R (R Z7359 u16 16) u80 80),Z1889,Z1889⟩,(R u113 Z2718 113),(R (R Z4750 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4829 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z6140,Z1076,Z1076⟩,⟨(R u70 Z1985 70),(R (R Z7385 u16 16) u80 80),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R u126 Z2777 126)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5041 u63 63) u127 127),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1238,Z6552,Z1238,Z1238⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7571,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z2973 126)⟩,⟨⟨(R Z509 u90 90),(R (R Z5416 u63 63) u127 127),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1462 u90 90),Z6824,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u109 Z2320 109),(R Z7758 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3337⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z5653,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1775,(R (R Z7304 u16 16) u80 80),Z1775,Z1775⟩,(R u113 Z2603 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1110,(R (R Z6262 u16 16) u80 80),Z1110,Z1110⟩,⟨Z2046,Z7416,Z2046,Z2046⟩,Z2843⟩,⟨⟨(R u23 Z320 23),(R (R Z5236 u26 26) u90 90),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1293,(R Z6688 u64 64),Z1293,Z1293⟩,⟨(R Z2206 u110 110),(R (R Z7604 u64 64) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z3077 u64 64)⟩,⟨⟨Z579,(R (R Z5498 u63 63) u127 127),Z579,Z579⟩,⟨(R Z1517 u94 94),(R Z6868 u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7793 u64 64) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3460⟩,⟨⟨Z989,Z5744,Z989,Z989⟩,⟨Z1843,(R (R Z7324 u16 16) u80 80),Z1843,Z1843⟩,Z2652,Z3800⟩⟩,⟨⟨⟨Z161,Z4928,Z161,Z161⟩,⟨(R u23 Z1157 23),Z6312,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2062,(R Z7455 u94 94),Z2062,Z2062⟩,Z2871⟩,⟨⟨Z363,Z5282,Z363,Z363⟩,⟨Z1395,(R (R Z6771 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u107 Z2236 107),Z7646,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3102⟩,⟨⟨(R Z616 u80 80),(R (R Z5603 u26 26) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1601,Z7072,Z1601,Z1601⟩,(R u113 Z2507 113),Z3613⟩,⟨⟨Z1005,(R (R Z5806 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1876,(R (R Z7341 u16 16) u80 80),Z1876,Z1876⟩,Z2675,Z3861⟩⟩,⟨⟨⟨Z187,(R (R Z4987 u26 26) u90 90),Z187,Z187⟩,⟨(R u23 Z1204 23),Z6420,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2084,(R Z7485 u64 64),Z2084,Z2084⟩,Z2889⟩,⟨⟨Z406,(R (R Z5349 u26 26) u90 90),Z406,Z406⟩,⟨Z1430,(R Z6792 u64 64),Z1430,Z1430⟩,⟨(R u43 Z2252 43),Z7679,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z724,(R (R Z5625 u26 26) u90 90),Z724,Z724⟩,⟨Z1658,Z7152,Z1658,Z1658⟩,(R u49 Z2532 49),Z3656⟩,⟨⟨Z1027,(R (R Z5867 u63 63) u127 127),Z1027,Z1027⟩,⟨(R u109 Z1925 109),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2726 113),Z4781⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4835 u26 26) u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z6236 u16 16) u80 80),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2017,(R (R Z7389 u16 16) u80 80),Z2017,Z2017⟩,(R u23 Z2797 23)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z5047,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1243,(R Z6586 u94 94),Z1243,Z1243⟩,⟨Z2155,Z7584,Z2155,Z2155⟩,(R u126 Z2989 126)⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z5442 u26 26) u63 63) u90 90) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1466,(R Z6847 u64 64),Z1466,Z1466⟩,⟨(R u109 Z2324 109),(R Z7772 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3392⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z5697 u63 63) u127 127),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R Z1781 u97 97),(R (R Z7310 u16 16) u80 80),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2613 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u70 Z1127 70),(R (R Z6270 u16 16) u80 80),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2050,Z7424,Z2050,Z2050⟩,Z2850⟩,⟨⟨Z333,(R (R Z5241 u26 26) u90 90),Z333,Z333⟩,⟨(R (R Z1305 u81 81) u90 90),Z6735,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u43 Z2223 43),Z7612,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3085⟩,⟨⟨Z589,(R (R Z5588 u26 26) u90 90),Z589,Z589⟩,⟨Z1572,(R (R Z7053 u16 16) u80 80),Z1572,Z1572⟩,⟨(R Z2457 u16 16),Z7808,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3488⟩,⟨⟨Z993,(R (R Z5760 u63 63) u127 127),Z993,Z993⟩,⟨Z1856,(R (R Z7328 u16 16) u80 80),Z1856,Z1856⟩,Z2662,Z3818⟩⟩,⟨⟨⟨Z173,Z4944,Z173,Z173⟩,⟨(R u23 Z1161 23),Z6326,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2066,Z7463,Z2066,Z2066⟩,Z2876⟩,⟨⟨(R Z378 u16 16),Z5307,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1407,(R (R Z6775 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u107 Z2240 107),(R Z7652 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z5608 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1621 u127 127),Z7078,(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2515 113),Z3617⟩,⟨⟨Z1009,Z5818,Z1009,Z1009⟩,⟨Z1881,(R (R Z7347 u16 16) u80 80),Z1881,Z1881⟩,Z2679,Z3866⟩⟩,⟨⟨⟨Z192,Z5008,Z192,Z192⟩,⟨(R u23 Z1210 23),Z6456,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2089,(R Z7503 u94 94),Z2089,Z2089⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z443 65),Z5376,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1444,Z6801,Z1444,Z1444⟩,⟨(R u107 Z2272 107),(R Z7684 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z749 u16 16),(R (R Z5629 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (R Z7179 u16 16) u80 80) u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,(R u113 Z2552 113),Z3675⟩,⟨⟨Z1031,Z5972,Z1031,Z1031⟩,⟨(R Z1939 u97 97),(R (R (R Z7368 u16 16) u80 80) u94 94),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R Z2756 u62 62),Z4791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z6012,Z1036,Z1036⟩,⟨(R Z1967 u6 6),(R (R Z7373 u16 16) u80 80),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u126 Z2768 126)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z5026,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1215,Z6468,Z1215,Z1215⟩,⟨Z2094,(R Z7531 u94 94),Z2094,Z2094⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z486 78),Z5392,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1449,Z6811,Z1449,Z1449⟩,⟨(R u107 Z2277 107),(R Z7733 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3309⟩,⟨⟨(R Z775 u80 80),(R (R Z5638 u26 26) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1748,(R (R Z7295 u16 16) u80 80),Z1748,Z1748⟩,(R u113 Z2557 113),Z3684⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4865,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1097,(R (R Z6248 u16 16) u80 80),Z1097,Z1097⟩,⟨Z2026,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2026,Z2026⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨(R u70 Z292 70),Z5201,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R Z1248 u87 87),Z6618,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2195,(R Z7597 u94 94),Z2195,Z2195⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z551 107),Z5478,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,(R Z6853 u94 94),Z1503,Z1503⟩,⟨(R u45 Z2330 45),(R Z7782 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3418⟩,⟨⟨Z972,(R (R Z5716 u63 63) u127 127),Z972,Z972⟩,⟨(R u107 Z1818 107),(R (R Z7316 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2628,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4893 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1140 70),(R (R Z6282 u16 16) u80 80),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2055,Z7436,Z2055,Z2055⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z349 u87 87),Z5253,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1388,(R (R Z6764 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u107 Z2228 107),Z7619,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3093⟩,⟨⟨Z605,(R (R Z5594 u26 26) u90 90),Z605,Z605⟩,⟨Z1578,(R (R Z7062 u16 16) u80 80),Z1578,Z1578⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7826 u64 64),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3498⟩,⟨⟨Z998,Z5789,Z998,Z998⟩,⟨Z1864,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1864,Z1864⟩,Z2668,Z3845⟩⟩,⟨⟨⟨Z178,(R (R Z4965 u63 63) u127 127),Z178,Z178⟩,⟨(R u23 Z1166 23),(R Z6348 u64 64),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2076,Z7470,Z2076,Z2076⟩,Z2881⟩,⟨⟨Z385,(R (R Z5341 u26 26) u90 90),Z385,Z385⟩,⟨Z1412,Z6781,Z1412,Z1412⟩,⟨(R u43 Z2245 43),Z7663,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u109 Z657 109),(R (R Z5617 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1626,(R Z7109 u94 94),Z1626,Z1626⟩,(R u49 Z2525 49),Z3633⟩,⟨⟨Z1020,(R (R Z5836 u63 63) u127 127),Z1020,Z1020⟩,⟨Z1886,(R (R Z7356 u16 16) u80 80),Z1886,Z1886⟩,(R u113 Z2712 113),Z4746⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4826 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1040,Z6120,Z1040,Z1040⟩,⟨(R u70 Z1979 70),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2773⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z5033,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1219,Z6484,Z1219,Z1219⟩,⟨Z2099,Z7568,Z2099,Z2099⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u78 Z498 78),(R (R Z5407 u63 63) u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1459,Z6815,Z1459,Z1459⟩,⟨(R u45 Z2301 45),Z7754,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3326⟩,⟨⟨(R Z906 u17 17),(R (R Z5647 u26 26) u90 90),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1771,(R (R Z7301 u16 16) u80 80),Z1771,Z1771⟩,(R u49 Z2579 49),Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,(R (R Z6256 u16 16) u80 80),Z1104,Z1104⟩,⟨Z2038,(R Z7410 u64 64),Z2038,Z2038⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R u23 Z308 23),Z5205,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1252 u87 87),Z6674,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R Z2202 u110 110),(R Z7601 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3052⟩,⟨⟨(R u107 Z558 107),Z5489,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1514 u94 94),Z6860,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7790 u64 64) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3436⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5731 u63 63) u127 127),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u107 Z1830 107),(R (R Z7321 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2647,Z3793⟩⟩,⟨⟨⟨Z158,(R (R Z4902 u63 63) u127 127),Z158,Z158⟩,⟨(R u23 Z1154 23),Z6296,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2059,Z7450,Z2059,Z2059⟩,Z2868⟩,⟨⟨Z353,(R (R Z5267 u63 63) u127 127),Z353,Z353⟩,⟨Z1392,(R (R Z6768 u16 16) u80 80),Z1392,Z1392⟩,⟨(R u107 Z2233 107),(R Z7629 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3099⟩,⟨⟨(R Z613 u80 80),(R (R Z5600 u26 26) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u23 Z1586 23),(R (R Z7066 u16 16) u80 80),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2496 49),Z7843,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3575⟩,⟨⟨Z1002,Z5798,Z1002,Z1002⟩,⟨Z1873,(R (R Z7338 u16 16) u80 80),Z1873,Z1873⟩,Z2672,Z3854⟩⟩,⟨⟨⟨Z184,(R (R Z4983 u26 26) u90 90),Z184,Z184⟩,⟨Z1201,Z6372,Z1201,Z1201⟩,⟨Z2081,Z7480,Z2081,Z2081⟩,Z2885⟩,⟨⟨(R u70 Z392 70),(R (R Z5346 u26 26) u90 90),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1421,Z6786,Z1421,Z1421⟩,⟨(R u43 Z2249 43),Z7674,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u109 Z664 109),(R (R Z5621 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7139 u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2529 49),Z3649⟩,⟨⟨Z1024,(R (R Z5846 u63 63) u127 127),Z1024,Z1024⟩,⟨(R u45 Z1892 45),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2719 113),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4830 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,Z6160,Z1077,Z1077⟩,⟨(R u70 Z1988 70),(R (R Z7386 u16 16) u80 80),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R u126 Z2778 126)⟩,⟨⟨(R u70 Z283 70),Z5043,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1240,(R Z6568 u64 64),Z1240,Z1240⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7573,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z2978 126)⟩,⟨⟨Z512,(R (R Z5433 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1463 u90 90),Z6825,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u109 Z2321 109),Z7759,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z5662 u63 63) u127 127),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1778 u97 97),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2604 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1113,(R (R Z6264 u16 16) u80 80),Z1113,Z1113⟩,⟨Z2047,Z7417,Z2047,Z2047⟩,Z2844⟩,⟨⟨Z328,(R (R Z5237 u26 26) u90 90),Z328,Z328⟩,⟨(R (R Z1301 u81 81) u90 90),Z6690,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u43 Z2212 43),Z7607,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z5502 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1521,Z6870,Z1521,Z1521⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7799,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3462⟩,⟨⟨Z990,(R (R Z5746 u63 63) u127 127),Z990,Z990⟩,⟨Z1849,(R (R Z7325 u16 16) u80 80),Z1849,Z1849⟩,Z2659,Z3810⟩⟩,⟨⟨⟨Z164,(R (R Z4936 u63 63) u127 127),Z164,Z164⟩,⟨(R u23 Z1158 23),(R Z6314 u94 94),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2063,(R Z7456 u94 94),Z2063,Z2063⟩,Z2873⟩,⟨⟨Z372,(R (R Z5291 u63 63) u127 127),Z372,Z372⟩,⟨Z1397,(R (R Z6772 u16 16) u80 80),Z1397,Z1397⟩,⟨(R u107 Z2237 107),Z7647,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3103⟩,⟨⟨(R Z617 u80 80),(R (R Z5604 u26 26) u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1604,(R Z7073 u94 94),Z1604,Z1604⟩,(R u113 Z2508 113),Z3614⟩,⟨⟨Z1006,Z5807,Z1006,Z1006⟩,⟨Z1878,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1878,Z1878⟩,Z2676,Z3862⟩⟩,⟨⟨⟨Z188,(R (R Z4988 u26 26) u90 90),Z188,Z188⟩,⟨(R u23 Z1206 23),Z6428,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2085,Z7489,Z2085,Z2085⟩,Z2891⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1431,Z6794,Z1431,Z1431⟩,⟨(R u107 Z2269 107),(R Z7681 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z746 u16 16),(R (R Z5626 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1660,Z7158,Z1660,Z1660⟩,(R u113 Z2549 113),Z3671⟩,⟨⟨Z1028,(R (R Z5870 u63 63) u127 127),Z1028,Z1028⟩,⟨(R u109 Z1930 109),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2731,(R (R Z4783 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4837 u26 26) u63 63) u90 90) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1093 u81 81),(R (R Z6240 u16 16) u80 80),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2018,(R (R Z7390 u16 16) u80 80),Z2018,Z2018⟩,(R Z2808 u63 63)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z5050 u63 63) u127 127),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1244,(R (R Z6598 u64 64) u94 94),Z1244,Z1244⟩,⟨Z2175,(R Z7587 u64 64),Z2175,Z2175⟩,(R Z2996 u90 90)⟩,⟨⟨(R u107 Z542 107),(R (R Z5463 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1467,(R Z6849 u94 94),Z1467,Z1467⟩,⟨(R u109 Z2325 109),(R (R Z7775 u64 64) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3394⟩,⟨⟨(R u23 Z941 23),Z5699,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1782 u97 97),(R (R (R Z7311 u16 16) u80 80) u94 94),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 Z2614 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R (R Z6272 u16 16) u80 80),Z1128,Z1128⟩,⟨Z2051,(R Z7425 u94 94),Z2051,Z2051⟩,Z2852⟩,⟨⟨Z335,(R (R Z5242 u26 26) u90 90),Z335,Z335⟩,⟨Z1360,(R Z6739 u94 94),Z1360,Z1360⟩,⟨(R u43 Z2224 43),Z7613,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3087⟩,⟨⟨(R Z590 u16 16),(R (R Z5589 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1573,(R (R Z7056 u16 16) u80 80),Z1573,Z1573⟩,⟨(R (R Z2458 u16 16) u64 64),Z7809,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3491⟩,⟨⟨Z994,(R (R Z5767 u63 63) u127 127),Z994,Z994⟩,⟨Z1858,(R (R Z7330 u16 16) u80 80),Z1858,Z1858⟩,Z2663,Z3823⟩⟩,⟨⟨⟨Z174,Z4948,Z174,Z174⟩,⟨(R u23 Z1162 23),Z6328,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2067,Z7464,Z2067,Z2067⟩,Z2877⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z5311 u63 63) u127 127),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1408,(R (R Z6777 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u107 Z2241 107),(R Z7653 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5609 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z7086 u94 94),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3618⟩,⟨⟨Z1016,Z5819,Z1016,Z1016⟩,⟨Z1882,(R (R Z7348 u16 16) u80 80),Z1882,Z1882⟩,Z2680,Z3868⟩⟩,⟨⟨⟨Z193,Z5009,Z193,Z193⟩,⟨(R u23 Z1211 23),(R Z6458 u94 94),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2090,Z7507,Z2090,Z2090⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z446 65),Z5378,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1445,(R Z6805 u64 64),Z1445,Z1445⟩,⟨(R u107 Z2273 107),(R Z7686 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 Z3305 126)⟩,⟨⟨Z764,(R (R (R (R Z5631 u26 26) u63 63) u90 90) u127 127),Z764,Z764⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R Z7187 u16 16) u64 64) u80 80),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u113 Z2553 113),Z3677⟩,⟨⟨Z1032,Z5976,Z1032,Z1032⟩,⟨Z1943,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z1943,Z1943⟩,Z2757,Z4794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21186 ok21186)
