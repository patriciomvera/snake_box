import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s26657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 106113677861009) (lf 7084261376612771282968) (lf 106113677861009) (lf 106113677861009)) (node (lf 105015911309471) (lf 6567707497755597504520) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 7674692309255023198258) (lf 1810645) (lf 1810645))) (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289417) (lf 918839882200645660) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311039013061) (lf 7674512144379207122956) (lf 119311039013061) (lf 119311039013061)) (lf 16577781927)) (node (node (lf 44533509398543) (lf 878304192522305566) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176731369614) (lf 7600923341861002149928) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412365) (lf 8707745989688981749780) (lf 53331750412365) (lf 53331750412365)) (lf 16443662549)) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220062870) (lf 7822347338732888768584) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 8707709969688055742500) (lf 1777863) (lf 1777863)) (lf 3219847))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 8264961083723387158552) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 7010501413119470108680) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714698912) (lf 7674728343549600366652) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9597722763) (lf 864780748316999696) (lf 9597722763) (lf 9597722763)) (node (lf 15772115115) (lf 1008922871206674460) (lf 15772115115) (lf 15772115115)) (node (lf 13893214411) (lf 6936768483318561112078) (lf 13893214411) (lf 13893214411)) (lf 15906726059)) (node (node (lf 88520417976457) (lf 1144006675268616232) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953460881) (lf 9371783759039157452854) (lf 12953460881) (lf 12953460881)) (node (lf 6510223377) (lf 1062946279820984368) (lf 6510223377) (lf 6510223377)) (lf 16577896681)) (node (node (lf 88520954929289) (lf 7084261372214724771856) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064487979) (lf 1004417075240370184) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 1044926379994841126) (lf 6510288921) (lf 6510288921)) (lf 3375377))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 9371864807339775852568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 6936768480020026228744) (lf 1613893) (lf 1613893)) (lf 1990851)) (node (node (lf 9887797112474236461060) (lf 864780748853870616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15906349221) (lf 7379535385880762466334) (lf 15906349221) (lf 15906349221)) (node (lf 100344827939109294114897932) (lf 1098966279941685268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114718439)) (node (node (lf 1204243) (lf 1008913531397734458) (lf 1204243) (lf 1204243)) (node (lf 7852204083) (lf 7527136375461634375738) (lf 7852204083) (lf 7852204083)) (node (lf 696403) (lf 1098981673909780540) (lf 696403) (lf 696403)) (lf 17114816699)) (node (node (lf 12550660251) (lf 7084387473004291375120) (lf 12550660251) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 116010423418930) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 680011) (lf 801737494453698608) (lf 680011) (lf 680011)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 864783491727163420) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 8707709954294892953608) (lf 13490512007) (lf 13490512007)) (lf 15906676933)) (node (node (lf 87420906365063) (lf 105564055535644) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819243151) (lf 8265060166213724373022) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465414) (lf 7010564470111323176980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7315726385)) (node (node (lf 83572884127876) (lf 927851487487967304) (lf 83572884127876) (lf 83572884127876)) (node (lf 7852040213) (lf 7822320312737077985344) (lf 7852040213) (lf 7852040213)) (node (lf 134704470204565) (lf 8560081973902582349860) (lf 134704470204565) (lf 134704470204565)) (lf 8523833455)) (node (node (lf 86441664369572064459407374) (lf 8265060158517142978576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956063) (lf 1062965523287736382) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 8560145030894435418160) (lf 1728667) (lf 1728667)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 1138821) (lf 1138821)) (node (lf 864779649745617040) (lf 7822131139562495524888) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200551866527) (lf 7674512142180183867400) (lf 140200551866527) (lf 140200551866527)) (node (lf 1040479) (lf 8707718984583891894322) (lf 1040479) (lf 1040479))) (node (node (lf 110511187435657) (lf 3277185) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044931881915957384) (lf 1144019866924613660) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595131529) (lf 6936768482219049484300) (lf 128106595131529) (lf 128106595131529)) (lf 7047028777)) (node (node (lf 44533509398537) (lf 918841536971112478) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477609) (lf 7822320299542938452008) (lf 4362477609) (lf 4362477609)) (node (lf 44535523123217) (lf 846766900637040676) (lf 44535523123217) (lf 44535523123217)) (lf 16443547861)) (node (node (lf 12282159239) (lf 7084234350616960499728) (lf 12282159239) (lf 12282159239)) (node (lf 3825655833) (lf 9371954905720602493000) (lf 3825655833) (lf 3825655833)) (node (lf 2023635) (lf 8707718976887310499876) (lf 2023635) (lf 2023635)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 1026913085091496068) (lf 8264979098121896673304) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362543153) (lf 6494001586253917896712) (lf 4362543153) (lf 4362543153)) (node (lf 843843) (lf 8781587031169715273788) (lf 843843) (lf 843843))) (node (node (lf 11476787339) (lf 918841536031588368) (lf 11476787339) (lf 11476787339)) (node (lf 12684976293) (lf 7822176178857304195102) (lf 12684976293) (lf 12684976293)) (node (lf 8634004080183119200394) (lf 7674692289463813898254) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9224444023324234301610)) (node (node (lf 114909770817677) (lf 878307492667850806) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816619585683) (lf 7822284278442500816950) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573321) (lf 855781796473192498) (lf 123709085573321) (lf 123709085573321)) (lf 16510779608)) (node (node (lf 720660063086346376) (lf 8264852992934283558928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550665770) (lf 116008006647822) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777877) (lf 8707709970787567370278) (lf 1777877) (lf 1777877)) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 9371900836136794882072) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 6936777487219280986120) (lf 117111747322053) (lf 117111747322053)) (lf 7047258181)) (node (node (lf 13758505101) (lf 927848735823216664) (lf 13758505101) (lf 13758505101)) (node (lf 1062952877965000868) (lf 9371783745845017919518) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912724033677) (lf 7010501419716539875348) (lf 114912724033677) (lf 114912724033677)) (lf 7449976937)) (node (node (lf 12013707411) (lf 918839888039215168) (lf 12013707411) (lf 12013707411)) (node (lf 3422855189) (lf 9371810782835944980538) (lf 3422855189) (lf 3422855189)) (node (lf 1990867) (lf 1071986464424575084) (lf 1990867) (lf 1990867)) (lf 16846332093)) (node (node (lf 33537050976269) (lf 7379562399781945344016) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124061) (lf 950373881590972452) (lf 4094124061) (lf 4094124061)) (node (lf 1007643) (lf 8707664940288851722288) (lf 1007643) (lf 1007643)) (lf 3440927))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128457) (lf 1144006672784883740) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 8560172030501967134728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15369543845)) (node (node (lf 113810124972175) (lf 112163272884252) (lf 113810124972175) (lf 113810124972175)) (node (lf 11476983951) (lf 9371873817837565493278) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644899552838074382) (lf 846758097833099284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 860209)) (node (node (lf 116558232961156) (lf 954875282128011340) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772796967) (lf 7822338327135587500096) (lf 31339772796967) (lf 31339772796967)) (node (lf 729171) (lf 7010564478907416199204) (lf 729171) (lf 729171)) (lf 115457101795695841518534718)) (node (node (lf 105014032031887) (lf 9371954874934276915216) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672799) (lf 5460866824533992112136) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 9002947953457562779696) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195179)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 1008911880453030032) (lf 7084306412609045069848) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17114325151) (lf 801728703729385480) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 936852081955274808) (lf 2089183) (lf 2089183))) (node (node (lf 7379382255801213173892) (lf 79169333723152) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1342130966965346338) (lf 1144024264971190300) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8560262142083443769540) (lf 8707709956493916209164) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638241449)) (node (node (lf 79724190736521) (lf 1008895937332641822) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450153) (lf 7822347321140702724136) (lf 1450153) (lf 1450153)) (node (lf 5436448841) (lf 792724804620124198) (lf 5436448841) (lf 5436448841)) (lf 2089207)) (node (node (lf 10330428896601853558792) (lf 756683904920027152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 9371900864724097204300) (lf 4362543129) (lf 4362543129)) (node (lf 2023623) (lf 8781695104366632828964) (lf 2023623) (lf 2023623)) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 7600923333064909127704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115624304816) (lf 7674593206973476683784) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876163) (lf 9003074060844199149628) (lf 1876163) (lf 1876163))) (node (node (lf 15944059559941) (lf 1008895936393117712) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906201741) (lf 7084369466302363254814) (lf 15906201741) (lf 15906201741)) (node (lf 59928551710733) (lf 792721505279934484) (lf 59928551710733) (lf 59928551710733)) (lf 1941739)) (node (node (lf 114910844559497) (lf 1144014371850010678) (lf 114910844559497) (lf 114910844559497)) (node (lf 837769598262853778) (lf 7822338321638029361206) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912724066449) (lf 114359947362360) (lf 114912724066449) (lf 114912724066449)) (lf 2056315)) (node (node (lf 972865490711134344) (lf 7600815242275805528080) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 103916399648923) (lf 1004392886789505044) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272217) (lf 8707908129171172032550) (lf 15101272217) (lf 15101272217)) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3539287) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128487) (lf 900806791724777500) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 882780298319167496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852564549)) (node (node (lf 43431850270731) (lf 1144021517937393688) (lf 43431850270731) (lf 43431850270731)) (node (lf 1062952877964951692) (lf 7822284265248361283614) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 130306960629901) (lf 6567833605142233874452) (lf 130306960629901) (lf 130306960629901)) (lf 909417)) (node (node (lf 1220629) (lf 954868685058244672) (lf 1220629) (lf 1220629)) (node (lf 4094107669) (lf 8265060181606887161914) (lf 4094107669) (lf 4094107669)) (node (lf 102762974726248130400632900) (lf 6936723459416915230756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 15906611389)) (node (node (lf 10478164998020038606860) (lf 8265006115321614434320) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548475) (lf 1004407182319927344) (lf 1548475) (lf 1548475)) (node (lf 1810635) (lf 1044931877552980016) (lf 1810635) (lf 1810635)) (lf 3178789))) (node (node (node (lf 79791760533807327459983364) (lf 3539313) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 1144014369366392860) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 8707908112678497615880) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 6912794663)) (node (node (lf 13892837519) (lf 116561319460892) (lf 13892837519) (lf 13892837519)) (node (lf 16040419471) (lf 7084369471799921393704) (lf 16040419471) (lf 16040419471)) (node (lf 131405532717199) (lf 7010609506107596963860) (lf 131405532717199) (lf 131405532717199)) (lf 16577896691)) (node (node (lf 2080579607) (lf 1144026468625399884) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855654) (lf 8265069192104676802624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729111) (lf 846766893926121508) (lf 729111) (lf 729111)) (lf 1148553160883421374)) (node (node (lf 8191210140627843072142) (lf 837753097467166744) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117051) (lf 7674476113383164837896) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321693) (lf 846774590507515954) (lf 6510321693) (lf 6510321693)) (lf 3211569)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 7084369463003828371480) (lf 1351843) (lf 1351843)) (node (lf 35738356260913) (lf 6272631650169745866760) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709890896033) (lf 1098981670956531768) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379454317793767399556) (lf 878294295977984016) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1400971) (lf 1144026463994478620) (lf 1400971) (lf 1400971)) (node (lf 8560262142083443769480) (lf 792721504877281294) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449960491)) (node (node (lf 114908697059465) (lf 864783498371137576) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879653521) (lf 7084387493895012302902) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 846773497706807344) (lf 5436448785) (lf 5436448785)) (lf 16577880247)) (node (node (lf 10330573028832560988168) (lf 900799095143366672) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1531963) (lf 9371954912317672259668) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 792724797640802342) (lf 6510288981) (lf 6510288981)) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3408207) (lf 11074084997) (lf 11074084997)) (node (lf 15503532199) (lf 7822320290746845429784) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 6936741458422261956616) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 8781713156148537688168) (lf 1892547) (lf 1892547))) (node (node (lf 81000833945388945089052676) (lf 107212584484888) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12685025421) (lf 7822239229252087496734) (lf 12685025421) (lf 12685025421)) (node (lf 100344827939109294114947140) (lf 882793497827508244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 900827140340645946) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929061901273685835922) (lf 8265096208204882935862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 941365585509941392) (lf 936852087324147772) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056427)) (node (node (lf 3959660571) (lf 7084369458605781860368) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 950362885400789012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778333) (lf 7674692304856976687146) (lf 778333) (lf 778333)) (lf 3375389))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 1008893184392282140) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 1071931485487300616) (lf 1630279) (lf 1630279)) (lf 16443580645)) (node (node (lf 9961593089371192508422) (lf 100066497314844) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040468651) (lf 7822320294045380313118) (lf 16040468651) (lf 16040468651)) (node (lf 8707854107422429315212) (lf 7231916391796985692180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 909361)) (node (node (lf 5704458261) (lf 1144019866924613667) (lf 5704458261) (lf 5704458261)) (node (lf 7852204053) (lf 9371900854828492554298) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726246480931749908) (lf 8560054952304818077732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 137454792966332)) (node (node (lf 10551960965571011592206) (lf 7822320286348798918672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244511) (lf 1062965522482430002) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 8560136023695180660784) (lf 1827019) (lf 1827019)) (lf 3326245))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 954865381221548060) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 6936615359831718608908) (lf 128106595147973) (lf 128106595147973)) (lf 15638257831)) (node (node (lf 26939175854093) (lf 139651063988252) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040583311) (lf 8264979106917989695528) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125265038) (lf 9002857866071852417044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846315699)) (node (node (lf 10268893331) (lf 1144027568137027662) (lf 10268893331) (lf 10268893331)) (node (lf 855784546461073558) (lf 9371954901322555981888) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974871) (lf 1098968476816965668) (lf 974871) (lf 974871)) (lf 794689)) (node (node (lf 123705863954585) (lf 927825091356753944) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 6936615357632695353352) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 1071954575231483954) (lf 15101305045) (lf 15101305045)) (lf 3375413))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 90117) (lf 90117)) (node (lf 123705863905425) (lf 7379409281792660979736) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551866551) (lf 666607515399782408) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 8707709977384637136946) (lf 1810637) (lf 1810637))) (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (node (lf 792726454291169416) (lf 927847081589604380) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035269) (lf 792721504743063564) (lf 128107132035269) (lf 128107132035269)) (lf 15503777959)) (node (node (lf 26939175837705) (lf 864780749256523806) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176328683662) (lf 7822284270745919422504) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436465229) (lf 8707800032884510294036) (lf 5436465229) (lf 5436465229)) (lf 2007269)) (node (node (lf 12282159251) (lf 1144037461594194016) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8265069196502723313736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 8781496945983028166692) (lf 2023641) (lf 2023641)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 9371765728147973521432) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738222010417) (lf 8560027915313891016712) (lf 35738222010417) (lf 35738222010417)) (node (lf 1013431976446263456) (lf 8707746011679214305340) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11476770955) (lf 864770297789153296) (lf 11476770955) (lf 11476770955)) (node (lf 11879669925) (lf 1144030862041055260) (lf 11879669925) (lf 11879669925)) (node (lf 15772262603) (lf 7010555459613533536270) (lf 15772262603) (lf 15772262603)) (lf 16846282987)) (node (node (lf 97316510998665) (lf 1144021519011135528) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1071953479075741744) (lf 114912858317001) (lf 114912858317001)) (lf 16443580633)) (node (node (lf 88520954912905) (lf 7379409277394614468624) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576115755) (lf 950349690724188172) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 7231970444888118886438) (lf 5973286937) (lf 5973286937)) (lf 3408145))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 7822347312344609701912) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 7674638242969750470664) (lf 46734412161093) (lf 46734412161093)) (lf 1990819)) (node (node (lf 9731940491) (lf 878307490654584856) (lf 9731940491) (lf 9731940491)) (node (lf 15906152589) (lf 7527109338470707314718) (lf 15906152589) (lf 15906152589)) (node (lf 130306155323595) (lf 6567779561946705330196) (lf 130306155323595) (lf 130306155323595)) (lf 16040911055)) (node (node (lf 82814444134824463330082835) (lf 1144021520219095098) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094058533) (lf 7600923351756606799930) (lf 4094058533) (lf 4094058533)) (node (lf 679955) (lf 1098982773421408318) (lf 679955) (lf 679955)) (lf 16846315707)) (node (node (lf 12550627475) (lf 7822257235954015617040) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 14161281080) (lf 1548349) (lf 1548349)) (node (lf 679963) (lf 6936777509209513541680) (lf 679963) (lf 679963)) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 900812289282998300) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 8781496930589865377800) (lf 15503843527) (lf 15503843527)) (lf 15906676901)) (node (node (lf 9731956871) (lf 107215269134364) (lf 9731956871) (lf 9731956871)) (node (lf 16040583345) (lf 9371864810638310735902) (lf 16040583345) (lf 16040583345)) (node (lf 100948774286038799349235726) (lf 8707664924895688933396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 893009)) (node (node (lf 954846693886673028) (lf 954873085252239432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716799950966112276) (lf 8265042170506912530496) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9003002018649834406084) (lf 8781442902787499622436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833407)) (node (node (lf 88521357615247) (lf 8265069165716397735952) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576148511) (lf 1062972120357503038) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 8707718983484380266544) (lf 2056395) (lf 2056395)) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 1008894837821472912) (lf 8264852997332330070040) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12819292319) (lf 8559955857719852957704) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 9002866889763781591090) (lf 778271) (lf 778271))) (node (node (lf 110512261177481) (lf 3342721) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044931881915941000) (lf 918844280247222300) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107668971721) (lf 7674647252368028483596) (lf 128107668971721) (lf 128107668971721)) (lf 15638257865)) (node (node (lf 10035389090457605750796) (lf 927848736225869854) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288670225) (lf 8265042157312772997160) (lf 3288670225) (lf 3288670225)) (node (lf 6510223439) (lf 855774099891798052) (lf 6510223439) (lf 6510223439)) (lf 2023543)) (node (node (lf 6715326495144419672198) (lf 7822104113566684741648) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 7822347340931912024140) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 8781505953182282924068) (lf 1728663) (lf 1728663)) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 9371783742546483036184) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 747672308692598792) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 8707908141265799938108) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 927848735286345744) (lf 13624270987) (lf 13624270987)) (node (lf 11476967565) (lf 8264898036627138740254) (lf 11476967565) (lf 11476967565)) (node (lf 1679437) (lf 8707709957593427836942) (lf 1679437) (lf 1679437)) (lf 1941613)) (node (node (lf 114910844559501) (lf 927848737836482614) (lf 114910844559501) (lf 114910844559501)) (node (lf 133603213631667) (lf 8265006136212335362102) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858284177) (lf 936846589766008882) (lf 114912858284177) (lf 114912858284177)) (lf 135256306680024)) (node (node (lf 7969714099905612644488) (lf 9371657637358869921808) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550665754) (lf 122605076414478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 8781496947082539794470) (lf 14564368537) (lf 14564368537)) (lf 3391763))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 9371954879332323426328) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 7674647250169005228040) (lf 125908377215173) (lf 125908377215173)) (lf 7047258149)) (node (node (lf 13758472325) (lf 954852741401444376) (lf 13758472325) (lf 13758472325)) (node (lf 1062946280492531852) (lf 7379562407478526738462) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 121510062301325) (lf 9002749779680795328532) (lf 121510062301325) (lf 121510062301325)) (lf 909421)) (node (node (lf 12013723795) (lf 918841539252813888) (lf 12013723795) (lf 12013723795)) (node (lf 7852154917) (lf 7822320309438543102010) (lf 7852154917) (lf 7852154917)) (node (lf 1728659) (lf 6272640672762163413028) (lf 1728659) (lf 1728659)) (lf 16846266557)) (node (node (lf 10478020865789331144716) (lf 7527136352371890192400) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 1004417077119418404) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608356753915930) (lf 8781451916583824146480) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473695))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999369) (lf 837769590141796380) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 8560226073697495678984) (lf 1646665) (lf 1646665)) (lf 9003074085041038983332)) (node (node (lf 13892722831) (lf 113260637044764) (lf 13892722831) (lf 13892722831)) (node (lf 16040419495) (lf 8265096195010743402526) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967755) (lf 855765297222058004) (lf 131405666967755) (lf 131405666967755)) (lf 7047094321)) (node (node (lf 116558434312324) (lf 954875284275494988) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638441930791) (lf 8265060184905422045248) (lf 34638441930791) (lf 34638441930791)) (node (lf 778329) (lf 8707664933691781955620) (lf 778329) (lf 778329)) (lf 1148555360443678942)) (node (node (lf 8191075032088930599054) (lf 711652306021744664) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691405495) (lf 720652915320127496) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810525) (lf 8707908134668730171440) (lf 1810525) (lf 1810525)) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 7822176175558769311768) (lf 303139) (lf 303139)) (node (lf 9371810785588751548574) (lf 87970057486344) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826975) (lf 1044938474622779448) (lf 1826975) (lf 1826975))) (node (node (lf 7379454313395251101828) (lf 107212047613968) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1342130965958639626) (lf 927853678659469340) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 7969930299079227113608) (lf 9002857861673805905932) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638012073)) (node (node (lf 88520417992845) (lf 1008913529518686238) (lf 88520417992845) (lf 88520417992845)) (node (lf 1581233) (lf 8265096200508301541416) (lf 1581233) (lf 1581233)) (node (lf 44535388905489) (lf 846768000148668454) (lf 44535388905489) (lf 44535388905489)) (lf 2023655)) (node (node (lf 10330573011789929414664) (lf 819734300642738192) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825541145) (lf 9371954907919625748556) (lf 3825541145) (lf 3825541145)) (node (lf 1630359) (lf 8781713118765142343716) (lf 1630359) (lf 1630359)) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 7822284261949826400280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115624304800) (lf 8560036922513145774088) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876131) (lf 8707908142365311565886) (lf 1876131) (lf 1876131))) (node (node (lf 42332338626565) (lf 1008913528579162128) (lf 42332338626565) (lf 42332338626565)) (node (lf 12685025445) (lf 7379517371482252951582) (lf 12685025445) (lf 12685025445)) (node (lf 44535388872717) (lf 801728704534691860) (lf 44535388872717) (lf 44535388872717)) (lf 15906676941)) (node (node (lf 114910844690577) (lf 1144021519950659638) (lf 114910844690577) (lf 114910844690577)) (node (lf 1089973376620322978) (lf 9371864823832450269238) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085556881) (lf 134151156957240) (lf 123709085556881) (lf 123709085556881)) (lf 8523833403)) (node (node (lf 972865490711117960) (lf 7822176171160722800656) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911276715) (lf 950356288330924052) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777865) (lf 8781695105466144456742) (lf 1777865) (lf 1777865)) (lf 3473689))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 918821190502694940) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 936823494652919816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852564517)) (node (node (lf 43431850270727) (lf 89620801110044) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879669927) (lf 8265006123018195828766) (lf 11879669927) (lf 11879669927)) (node (lf 8707854109071898132676) (lf 792714902036152340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449944145)) (node (node (lf 46731190509587) (lf 954870336271843392) (lf 46731190509587) (lf 46731190509587)) (node (lf 7852236857) (lf 9371864826031473524794) (lf 7852236857) (lf 7852236857)) (node (lf 102762089264516544363790356) (lf 7010510435711887654948) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 137455329968348)) (node (node (lf 85837127663780156267462668) (lf 9371810759746200797200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581245) (lf 1004417077924724784) (lf 1581245) (lf 1581245)) (node (lf 2056413) (lf 1071953475719856176) (lf 2056413) (lf 2056413)) (lf 3195173))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 864793387331960860) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 8781695088973470040072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040927463)) (node (node (lf 7600770206283894702214) (lf 123156241842204) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819161231) (lf 8264961092519480180776) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297862) (lf 7674692292762348781588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846332147)) (node (node (lf 1677910023) (lf 954876381639639118) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 9371873836529263165504) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680007) (lf 1044925280483213348) (lf 680007) (lf 680007)) (lf 1040481)) (node (node (lf 8191210140077751713934) (lf 864774695634042904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 8559919828922833928200) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 855781789896474674) (lf 6241820749) (lf 6241820749)) (lf 3244337)))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 7379517368183718068248) (lf 1368227) (lf 1368227)) (node (lf 4362592317) (lf 6493992579054663139336) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976714764496) (lf 1099008059235991608) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1006739467) (lf 819744752043212816) (lf 1006739467) (lf 1006739467)) (node (lf 1925291) (lf 954876376337989660) (lf 1925291) (lf 1925291)) (node (lf 8560262142083443753096) (lf 846764700405825550) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040960235)) (node (node (lf 97317584773263) (lf 878307491728326696) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953460881) (lf 7527109351664846848054) (lf 12953460881) (lf 12953460881)) (node (lf 6510223433) (lf 855780696961564720) (lf 6510223433) (lf 6510223433)) (lf 17114783975)) (node (node (lf 10330573028832560971784) (lf 954842291477118992) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638710399027) (lf 116007603994632) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 6936768496512700645414) (lf 5973385289) (lf 5973385289)) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3440975) (lf 13221568645) (lf 13221568645)) (node (lf 12282290311) (lf 8265042148516679974936) (lf 12282290311) (lf 12282290311)) (node (lf 1614019) (lf 7674611221371986198536) (lf 1614019) (lf 1614019)) (lf 1990891)) (node (node (lf 9887797105876965343236) (lf 878288798956634136) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15906349233) (lf 8264961087021922041886) (lf 15906349233) (lf 15906349233)) (node (lf 100344237589254090412032012) (lf 1044923084413141012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523735119)) (node (node (lf 7674638256168252850316) (lf 918841538850160698) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094107699) (lf 9371900852629469298742) (lf 4094107699) (lf 4094107699)) (node (lf 1008921229322190992) (lf 1044938478381236284) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056379)) (node (node (lf 3959676955) (lf 7822239221555506102288) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150620029098) (lf 1004406080929234964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761931) (lf 8707709972986590625834) (lf 761931) (lf 761931)) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 1144001175226662940) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 1098953083654176776) (lf 5302198343) (lf 5302198343)) (lf 15638241477)) (node (node (lf 9961593097067773902854) (lf 107214597963804) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819243175) (lf 8265042151815214858270) (lf 12819243175) (lf 12819243175)) (node (lf 8707854109071898083468) (lf 8560081965106489327636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449747505)) (node (node (lf 5704491029) (lf 1144019869408149568) (lf 5704491029) (lf 5704491029)) (node (lf 4093943829) (lf 9371954898024021098554) (lf 4093943829) (lf 4093943829)) (node (lf 134704738771141) (lf 792723698129174564) (lf 134704738771141) (lf 134704738771141)) (lf 1126034063100707004)) (node (node (lf 10551960982613777399830) (lf 8265042144118633463824) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956091) (lf 116011093688376) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 8707709976285125509168) (lf 2056415) (lf 2056415)) (lf 3162407))) (node (node (node (lf 110510650499207) (lf 3416479) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121808009) (lf 1008908577555300380) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035271) (lf 6051198665889813790732) (lf 128107132035271) (lf 128107132035271)) (lf 16577847527)) (node (node (lf 44531361898509) (lf 819744752982736926) (lf 44531361898509) (lf 44531361898509)) (node (lf 855780697633505422) (lf 9371783751342576058408) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092016033906830) (lf 7674701299961603538964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9224480056519836713138)) (node (node (lf 10671562903) (lf 1008922875703066708) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161190) (lf 7600977402648716738632) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038938879508502) (lf 7010609514903689986084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 211114689036352)) (node (node (lf 106113677910161) (lf 954846689523630104) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114341567) (lf 7674485120582419595272) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 1098976173398360114) (lf 15101305037) (lf 15101305037)) (lf 3424565))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 7526983234382605828120) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 6936642379230459625480) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 8781496953679609561138) (lf 794719) (lf 794719))) (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044931881915957412) (lf 954868679756480540) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455598217) (lf 6936714439023520940044) (lf 114912455598217) (lf 114912455598217)) (lf 9076870068535266164902)) (node (node (lf 44531361882121) (lf 878307491057238046) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 8265006128515753967656) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 801730904363253796) (lf 44535523155985) (lf 44535523155985)) (lf 2007253)) (node (node (lf 10671546503) (lf 1144037463741677664) (lf 10671546503) (lf 10671546503)) (node (lf 4362543159) (lf 8265096218100487585864) (lf 4362543159) (lf 4362543159)) (node (lf 1777815) (lf 9002857874867945439268) (lf 1777815) (lf 1777815)) (lf 3252619))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 11342749829) (lf 7084387477402337886232) (lf 11342749829) (lf 11342749829)) (node (lf 4362575929) (lf 8781388844198808289288) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 8560226102284798001212) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 878307490117713936) (lf 13624254603) (lf 13624254603)) (node (lf 11879669901) (lf 1144037459110920220) (lf 11879669901) (lf 11879669901)) (node (lf 15772278987) (lf 7674647253467540111374) (lf 15772278987) (lf 15772278987)) (lf 16040943819)) (node (node (lf 114908697043081) (lf 878304194132918326) (lf 114908697043081) (lf 114908697043081)) (node (lf 3959873587) (lf 7527136373262611120182) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 97867272749106) (lf 123709085573325) (lf 123709085573325)) (lf 135256306680024)) (node (node (lf 119307280490633) (lf 7526983229984559317008) (lf 119307280490633) (lf 119307280490633)) (node (lf 67624193450035) (lf 950357387305697292) (lf 67624193450035) (lf 67624193450035)) (node (lf 15101272277) (lf 7674692302657953431590) (lf 15101272277) (lf 15101272277)) (lf 3440913))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 9371873814539030609944) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 8560081958509419560968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1597603)) (node (node (lf 13758472331) (lf 900827138058944536) (lf 13758472331) (lf 13758472331)) (node (lf 15906349197) (lf 7822257243650597011486) (lf 15906349197) (lf 15906349197)) (node (lf 130305886871749) (lf 738671706507608084) (lf 130305886871749) (lf 130305886871749)) (lf 17114718415)) (node (node (lf 10134659219) (lf 900825489529700416) (lf 10134659219) (lf 10134659219)) (node (lf 4094058517) (lf 7822284280641524072506) (lf 4094058517) (lf 4094058517)) (node (lf 1745107) (lf 1062977066146562152) (lf 1745107) (lf 1745107)) (lf 16846250171)) (node (node (lf 12550627467) (lf 8264979093723850162192) (lf 12550627467) (lf 12550627467)) (node (lf 4362575931) (lf 950357388916310052) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 7674647272159237783600) (lf 1007691) (lf 1007691)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 31339370061833) (lf 954855485616750620) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893165191) (lf 8560145008904202862600) (lf 13893165191) (lf 13893165191)) (lf 16443547845)) (node (node (lf 113809185431687) (lf 109964249595932) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040468623) (lf 7822347315643144585246) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929465358) (lf 8781451901190661357588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 892977)) (node (node (lf 116558434312338) (lf 1144024269602144328) (lf 116558434312338) (lf 116558434312338)) (node (lf 11363716797751540088852) (lf 9371846814931498893376) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 8117540287063797563540) (lf 801730897383931940) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523800639)) (node (node (lf 105014166282391) (lf 8265096187314162008080) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705591) (lf 1062972121565462608) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 8781505959779352690736) (lf 1663131) (lf 1663131)) (lf 3522857)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079192) (lf 9371657641756916432920) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325175) (lf 8781316786604770230280) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 8707908135768241799218) (lf 1843423) (lf 1843423))) (node (node (lf 110512261243017) (lf 878285499884830736) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 954873077803057180) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 7231970430594467725324) (lf 128107132035209) (lf 128107132035209)) (lf 15638257833)) (node (node (lf 10035389090457605750792) (lf 954852741804097566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477585) (lf 7822338313941447966760) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 936838893184614436) (lf 5436465169) (lf 5436465169)) (lf 8523800631)) (node (node (lf 1253401) (lf 9371630615761105649680) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 8265069198701746569292) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827015) (lf 9002866882067200196644) (lf 1827015) (lf 1827015)) (lf 3211529))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1409392645) (lf 1409392645)) (node (lf 10846928731713944436742) (lf 7379562404179991855128) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115691421857) (lf 6936723444023752441864) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925349) (lf 8781695117560772362300) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 954852740864573456) (lf 1155085) (lf 1155085)) (node (lf 15906201765) (lf 9371702681051725103134) (lf 15906201765) (lf 15906201765)) (node (lf 59928551710789) (lf 738678309751390228) (lf 59928551710789) (lf 59928551710789)) (lf 1639370194860933196)) (node (node (lf 97317584773257) (lf 954863187500105782) (lf 97317584773257) (lf 97317584773257)) (node (lf 133602945163411) (lf 9371810780636921724982) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573265) (lf 103364830920760) (lf 123709085573265) (lf 123709085573265)) (lf 16510681304)) (node (node (lf 972865490711134356) (lf 7084306408210998558736) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105016045559987) (lf 116009215361044) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272265) (lf 9002857875967457067046) (lf 15101272265) (lf 15101272265)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061863) (lf 756691601501437980) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377247941) (lf 846751500763332616) (lf 125908377247941) (lf 125908377247941)) (lf 7852630117)) (node (node (lf 918813498284261508) (lf 954870333587488792) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062952877965000844) (lf 7527136360068471586846) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306155323533) (lf 6936723450620822208532) (lf 130306155323533) (lf 130306155323533)) (lf 7449976913)) (node (node (lf 12013756563) (lf 927847087293972544) (lf 12013756563) (lf 12013756563)) (node (lf 7852154901) (lf 8265042167208377647162) (lf 7852154901) (lf 7852154901)) (node (lf 1744981) (lf 6494001601647080685604) (lf 1744981) (lf 1744981)) (lf 16443613373)) (node (node (lf 10478164980977407000588) (lf 7600923328666862616592) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1423172670715281436) (lf 950362886608748582) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1827037) (lf 846773490995888176) (lf 1827037) (lf 1827037)) (lf 3490079))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 864791188308672540) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259970569) (lf 8707800026287440527368) (lf 57729259970569) (lf 57729259970569)) (lf 7047274535)) (node (node (lf 10671480971) (lf 113262784528412) (lf 10671480971) (lf 10671480971)) (node (lf 12819193999) (lf 9371900839435329765406) (lf 12819193999) (lf 12819193999)) (node (lf 131405666967751) (lf 1071938082557067284) (lf 131405666967751) (lf 131405666967751)) (lf 663601)) (node (node (lf 1237015) (lf 1008918477656555596) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 9371864829330008408128) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 8781451909986754379812) (lf 729159) (lf 729159)) (lf 1148555360443547838)) (node (node (lf 8191210140627843104918) (lf 756688302966538264) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 630578718380752904) (lf 12953575611) (lf 12953575611)) (node (lf 6510321749) (lf 8781695110963702595632) (lf 6510321749) (lf 6510321749)) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 8264898033328603856920) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 846764700003172360) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1062952873400696888) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793297612932) (lf 734173610343907344) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736881380117200906) (lf 954875276826345500) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560226109437932765320) (lf 6936642382528994508814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1049465172316979368)) (node (node (lf 114908697059469) (lf 1144003926154002462) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450129) (lf 9371900844932887904296) (lf 1450129) (lf 1450129)) (node (lf 6510223437) (lf 801737501433020464) (lf 6510223437) (lf 6510223437)) (lf 2023607)) (node (node (lf 10330573028832560988180) (lf 837748699420655632) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 8265096221399022469198) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 9003074047650059616292) (lf 2023575) (lf 2023575)) (lf 3195149))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 12282306727) (lf 8265006119719660945432) (lf 12282306727) (lf 12282306727)) (node (lf 106115624206496) (lf 8781397851398063046664) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925351) (lf 8781695118660283990078) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 1144021517400522768) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879620749) (lf 7527091324072197799966) (lf 11879620749) (lf 11879620749)) (node (lf 59928820162573) (lf 87970862792724) (lf 59928820162573) (lf 59928820162573)) (lf 1941733)) (node (node (lf 6493974569610265067656) (lf 864793393975787578) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1089971177395601554) (lf 8265069186607118663734) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085524113) (lf 855787294031331388) (lf 123709085524113) (lf 123709085524113)) (lf 2089211)) (node (node (lf 1269787) (lf 8264898028930557345808) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 950357387842568212) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 6936768498711723900970) (lf 14564270233) (lf 14564270233)) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 927828389891653660) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 1044909887320424456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 6778560549)) (node (node (lf 43432789811215) (lf 107212987154460) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819243179) (lf 9371810767442782191646) (lf 12819243179) (lf 12819243179)) (node (lf 8117504253868195217548) (lf 6936768486617095995412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449944113)) (node (node (lf 1946361877) (lf 1008911880586788928) (lf 1946361877) (lf 1946361877)) (node (lf 3825508373) (lf 7822347331036307374138) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726248130400632852) (lf 8560036937906308562980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 137455329968316)) (node (node (lf 10478164998020038557708) (lf 7527172381168909221904) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564735) (lf 950362887414054962) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 7231970450385677025328) (lf 1810587) (lf 1810587)) (lf 3227941))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 900822184887795740) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485861384) (lf 8781713103371979554824) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16577798375)) (node (node (lf 1187857) (lf 123158389325852) (lf 1187857) (lf 1187857)) (node (lf 16040583335) (lf 9371765736944066543656) (lf 16040583335) (lf 16040583335)) (node (lf 8191291231262545068174) (lf 8707709960891962720276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443662515)) (node (node (lf 3691192343) (lf 954876383787122766) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 8265096213702441074752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974919) (lf 1062939679261130788) (lf 974919) (lf 974919)) (lf 1040449)) (node (node (lf 88521357598865) (lf 900803493189877784) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691372703) (lf 720654014831771656) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820701) (lf 936846584397103154) (lf 6241820701) (lf 6241820701)) (lf 3260721)))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 7527091320773662916632) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 738665109437841416) (lf 35738356228145) (lf 35738356228145)) (node (lf 8302034753247350751392) (lf 8707718990081450033212) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 2885787659) (lf 878301992559493136) (lf 2885787659) (lf 2885787659)) (node (lf 12550758539) (lf 1008919572671741980) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 6936714440123032567822) (lf 1663051) (lf 1663051)) (lf 16846266603)) (node (node (lf 114909770817679) (lf 1008898686447255592) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953460905) (lf 7822257256844736544822) (lf 12953460905) (lf 12953460905)) (node (lf 53331750363153) (lf 936845490254381104) (lf 53331750363153) (lf 53331750363153)) (lf 17114783927)) (node (node (lf 88520954929301) (lf 1008885487810871312) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638710399019) (lf 122604673761288) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385241) (lf 8560081975002093977638) (lf 5973385241) (lf 5973385241)) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 9371846792941266337816) (lf 15503646887) (lf 15503646887)) (node (lf 1630403) (lf 8560054936911655288840) (lf 1630403) (lf 1630403)) (lf 1925315)) (node (node (lf 9887797112474236461066) (lf 878301993096364056) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 15906250893) (lf 9371765731446508404766) (lf 15906250893) (lf 15906250893)) (node (lf 100344827885064449117683724) (lf 1062937482922655764) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17114718443)) (node (node (lf 7674638256168252850312) (lf 927848738104918074) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825623077) (lf 9371954895824997842998) (lf 3825623077) (lf 3825623077)) (node (lf 1008921229322158224) (lf 1062952876890751036) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114816755)) (node (node (lf 10671579283) (lf 8264961079325340647440) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 1004407180440879124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007709) (lf 8707718980185845383210) (lf 1007709) (lf 1007709)) (lf 3440925))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128485) (lf 819747494782369820) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893181639) (lf 7674692286165279014920) (lf 13893181639) (lf 13893181639)) (lf 15638241445)) (node (node (lf 87420906365067) (lf 102265520603164) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879637135) (lf 9371846796239801221150) (lf 11879637135) (lf 11879637135)) (node (lf 1695823) (lf 801722101290909716) (lf 1695823) (lf 1695823)) (lf 893033)) (node (node (lf 117108257235091) (lf 1144019866924638272) (lf 117108257235091) (lf 117108257235091)) (node (lf 7852236837) (lf 7527172407557188288576) (lf 7852236837) (lf 7852236837)) (node (lf 134704738771093) (lf 6936768495413189017636) (lf 134704738771093) (lf 134704738771093)) (lf 134156258083004)) (node (node (lf 10551960982613777399822) (lf 9371846788543219826704) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356211743) (lf 1062965523153518652) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 8781496952580097933360) (lf 1728715) (lf 1728715)) (lf 3211559))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289445) (lf 1144016568389681180) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614601) (lf 6567707499954620760076) (lf 114912455614601) (lf 114912455614601)) (lf 16040911047)) (node (node (lf 26939175854089) (lf 878301993499017246) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176731369638) (lf 7379562412976084877352) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1712209) (lf 8781505944386189901844) (lf 1712209) (lf 1712209)) (lf 2007157)) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161174) (lf 7822338331533634011208) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 7674692301558441803812) (lf 1777875) (lf 1777875)) (lf 3162371)) (node (node (lf 123705863954577) (lf 1008889885857382424) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200686117023) (lf 8781289765007005958152) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843421) (lf 7010609522600271380530) (lf 1843421) (lf 1843421)) (lf 3506485))))) (node (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 7600770210677578252312) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325179) (lf 7231790284410349322248) (lf 17114325179) (lf 17114325179)) (node (lf 778319) (lf 9002857882564526833714) (lf 778319) (lf 778319))) (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560081976655523119240) (lf 1008911876090232860) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906181) (lf 6936723446222775697420) (lf 128107668906181) (lf 128107668906181)) (lf 1908841)) (node (node (lf 44533509398541) (lf 900827138461597726) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416572945) (lf 9371810772940340330536) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465225) (lf 90170691354660) (lf 5436465225) (lf 5436465225)) (lf 16443547861)) (node (node (lf 12282224791) (lf 684626310076760080) (lf 12282224791) (lf 12282224791)) (node (lf 3825655849) (lf 9371900862525073948744) (lf 3825655849) (lf 3825655849)) (node (lf 1728711) (lf 8560145024297365651492) (lf 1728711) (lf 1728711)) (lf 3326211))) (node (node (node (lf 872488965) (lf 3375433) (lf 872488965) (lf 872488965)) (node (lf 15369314469) (lf 7822257240352062128152) (lf 15369314469) (lf 15369314469)) (node (lf 4362575921) (lf 6272640657369000624136) (lf 4362575921) (lf 4362575921)) (node (lf 876647) (lf 8707800054874742849596) (lf 876647) (lf 876647))) (node (node (lf 10403045515) (lf 900827137522073616) (lf 10403045515) (lf 10403045515)) (node (lf 15906250923) (lf 7084306415907579953182) (lf 15906250923) (lf 15906250923)) (node (lf 13893197963) (lf 846754799298215950) (lf 13893197963) (lf 13893197963)) (lf 16040943787)) (node (node (lf 97317584773261) (lf 864791194952532022) (lf 97317584773261) (lf 97317584773261)) (node (lf 3959840787) (lf 7600923349557583544374) (lf 3959840787) (lf 3959840787)) (node (lf 114912858316945) (lf 846774597218435122) (lf 114912858316945) (lf 114912858316945)) (lf 16510779624)) (node (node (lf 119307817394313) (lf 7822131135164449013776) (lf 119307817394313) (lf 119307817394313)) (node (lf 94902964506261946789871642) (lf 116007872430092) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368585) (lf 8560136018197622521894) (lf 14564368585) (lf 14564368585)) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3473749) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174565) (lf 8265096191712208519192) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 801715504221143048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8929278100447367282850)) (node (node (lf 9731940485) (lf 918841536568459288) (lf 9731940485) (lf 9731940485)) (node (lf 846773498378748044) (lf 8264979101420431556638) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 130306155323589) (lf 6936714443421567451156) (lf 130306155323589) (lf 130306155323589)) (lf 1144045712696983758)) (node (node (lf 10403094675) (lf 900827140743299136) (lf 10403094675) (lf 10403094675)) (node (lf 7852236851) (lf 8265006138411358617658) (lf 7852236851) (lf 7852236851)) (node (lf 1728707) (lf 1071984265401319528) (lf 1728707) (lf 1728707)) (lf 16846332141)) (node (node (lf 837756402512576650) (lf 9371783738148436525072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738222026781) (lf 950362886474530852) (lf 35738222026781) (lf 35738222026781)) (node (lf 614427) (lf 8560090987698906873904) (lf 614427) (lf 614427)) (lf 3408159))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728186064937) (lf 1008898681950502940) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503777927) (lf 7674728314962298044424) (lf 15503777927) (lf 15503777927)) (lf 16443547813)) (node (node (lf 10671497359) (lf 112161125400604) (lf 10671497359) (lf 10671497359)) (node (lf 12819194023) (lf 8265069173412979130398) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929432590) (lf 9002812830075578630164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 860241)) (node (node (lf 954846693886673028) (lf 927853686511222860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 7600977398250670227520) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 6936777502612443775012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523735103)) (node (node (lf 87421577519247) (lf 9371900831738748370960) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705567) (lf 1098994321514725456) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 8707800048277673082928) (lf 2056347) (lf 2056347)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079184) (lf 6715371531134182948888) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551833759) (lf 792721504474628104) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 855787287454646328) (lf 1827023) (lf 1827023))) (node (node (lf 6198790635083801870468) (lf 89619861569552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342104577679573002) (lf 1008916274136809500) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 128107668906121) (lf 7674692288364302270476) (lf 128107668906121) (lf 128107668906121)) (lf 15638241481)) (node (node (lf 10035389090457605734408) (lf 954870333990141982) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1369129474381381648) (lf 8265060171711282511912) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750395977) (lf 1098968479770247204) (lf 53331750395977) (lf 53331750395977)) (lf 2023667)) (node (node (lf 31337759285257) (lf 711647907975233552) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 8265096220299510841420) (lf 4362543145) (lf 4362543145)) (node (lf 2023647) (lf 8707908128071660404772) (lf 2023647) (lf 2023647)) (lf 3227913))) (node (node (node (lf 2483134469) (lf 3539273) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192706764834) (lf 7527136356769936703512) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 869299194305052832) (lf 7010510420318724866056) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990885) (lf 8781713131959281877052) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559947) (lf 954870333050617872) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906349227) (lf 6863008537417445982238) (lf 15906349227) (lf 15906349227)) (node (lf 42336231399437) (lf 747685509006147604) (lf 42336231399437) (lf 42336231399437)) (lf 15906726093)) (node (node (lf 114909770817673) (lf 1008913531129298998) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213598867) (lf 9371846809433940754486) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085556937) (lf 104464342564920) (lf 123709085556937) (lf 123709085556937)) (lf 16376463576)) (node (node (lf 972861642219094152) (lf 7527028265980833103888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103916399648939) (lf 950349691261059092) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843417) (lf 8560145025396877279270) (lf 1843417) (lf 1843417)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 864777994168942620) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 855758700152291336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315693637)) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 1062952877562298508) (lf 7600923336363444011038) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 130306960629957) (lf 6936741465019331723284) (lf 130306960629957) (lf 130306960629957)) (lf 7449976881)) (node (node (lf 7748434236364146507923) (lf 927848738507571264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094107685) (lf 7822338323837052616762) (lf 4094107685) (lf 4094107685)) (node (lf 64327135043605) (lf 747687701855387684) (lf 64327135043605) (lf 64327135043605)) (lf 16443482301)) (node (node (lf 10478164998020038606868) (lf 7822284257551779889168) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559227) (lf 950363986791481392) (lf 12953559227) (lf 12953559227)) (node (lf 1810643) (lf 936845484885475376) (lf 1810643) (lf 1810643)) (lf 3522847))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 1008906378532012060) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 9002947931467330224136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449927719)) (node (node (lf 10671480967) (lf 116559171977244) (lf 10671480967) (lf 10671480967)) (node (lf 16040583339) (lf 9371954882630858309662) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967695) (lf 1098959680723943444) (lf 131405666967695) (lf 131405666967695)) (lf 13577299093589848621104)) (node (node (lf 1677910035) (lf 1008918479804039244) (lf 1677910035) (lf 1677910035)) (node (lf 93694038668630720082395158) (lf 7822347334334842257472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974937) (lf 9002812838871671652388) (lf 974937) (lf 974937)) (lf 1148555359906676926)) (node (node (lf 8191210140627843104910) (lf 819738698689249304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405471) (lf 6936606350433440595976) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 8781713125362212110384) (lf 6510321741) (lf 6510321741)) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 9371702677753190219800) (lf 352291) (lf 352291)) (node (lf 35738356260921) (lf 6125057697579801018376) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 1071960072789655608) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399558) (lf 878288798419763216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1532075) (lf 1008918473160097820) (lf 1532075) (lf 1532075)) (node (lf 8560262138234951729288) (lf 8781316789903305113614) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315742763)) (node (node (lf 97316511015049) (lf 1144021518340046878) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460905) (lf 9371954888128416448552) (lf 12953460905) (lf 12953460905)) (node (lf 53331750395921) (lf 96767761121328) (lf 53331750395921) (lf 53331750395921)) (lf 17114783987)) (node (node (lf 84628054252196339615170568) (lf 864770297587531792) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11511056563710617518104) (lf 9371900865823608832078) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9076798002143725928598) (lf 8560054953404329705510) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3359055) (lf 10000343173) (lf 10000343173)) (node (lf 11342766215) (lf 9371810764144247308312) (lf 11342766215) (lf 11342766215)) (node (lf 106115489988768) (lf 765686707202113544) (lf 106115489988768) (lf 106115489988768)) (node (lf 1990887) (lf 8781713142954398154832) (lf 1990887) (lf 1990887))) (node (node (lf 9887580933094851559428) (lf 89620398440472) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906250917) (lf 7600878300367170224158) (lf 15906250917) (lf 15906250917)) (node (lf 59928551661581) (lf 846764700808478740) (lf 59928551661581) (lf 59928551661581)) (lf 1941709)) (node (node (lf 7674566190327676371080) (lf 878307492936286266) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1089973376418857106) (lf 9371873831031705026614) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1008921229322191048) (lf 882808891795603516) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056435)) (node (node (lf 2080612379) (lf 9371702673355143708688) (lf 2080612379) (lf 2080612379)) (node (lf 138001260109995) (lf 122605479067668) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777817) (lf 8707664936990316838954) (lf 1777817) (lf 1777817)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3440987) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 954849988058529820) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 1062924286098341896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906709733)) (node (node (lf 9961376916589078724614) (lf 107213658325020) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879669903) (lf 7600959365160463040542) (lf 11879669903) (lf 11879669903)) (node (lf 8707854109071898132620) (lf 7010555462912068419604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 909393)) (node (node (lf 46731190542357) (lf 1008913531800387648) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852204069) (lf 8265096210403906191418) (lf 7852204069) (lf 7852204069)) (node (lf 102762974708232082422267924) (lf 8781397866791225835556) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 137455329837244)) (node (node (lf 1302559) (lf 7600959357463881646096) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 950373882530496562) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827027) (lf 7674692308155511570480) (lf 1827027) (lf 1827027)) (lf 3309861))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289447) (lf 918836583665713180) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 720654015100207116) (lf 114912455614661) (lf 114912455614661)) (lf 15638257863)) (node (node (lf 9346855575561) (lf 139648916504604) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040386703) (lf 7084387486198430908456) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297806) (lf 8781496937186935144468) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577880243)) (node (node (lf 3691241495) (lf 1008919579315667022) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841239) (lf 9371900858127027437632) (lf 105015642841239) (lf 105015642841239)) (node (lf 581655) (lf 1071946878650089508) (lf 581655) (lf 581655)) (lf 8523620417)) (node (node (lf 106113677910169) (lf 918817891967795224) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117047) (lf 639585917635510280) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241755165) (lf 1062947375842525234) (lf 6241755165) (lf 6241755165)) (lf 3309873)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 7822239225953552613400) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 6936714436824497684488) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714764448) (lf 9002866895261339729980) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2885804043) (lf 878304191582781456) (lf 2885804043) (lf 2885804043)) (node (lf 15772115115) (lf 1144027563506122780) (lf 15772115115) (lf 15772115115)) (node (lf 5302231115) (lf 6936723447322287325198) (lf 5302231115) (lf 5302231115)) (lf 15906726091)) (node (node (lf 114910844559503) (lf 1008913530189774888) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879653521) (lf 8264979114614571089974) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 1044931881311469616) (lf 5436416017) (lf 5436416017)) (lf 16577781943)) (node (node (lf 84122774184073) (lf 1143993478645252112) (lf 84122774184073) (lf 84122774184073)) (node (lf 67624193466427) (lf 950373879711924232) (lf 67624193466427) (lf 67624193466427)) (node (lf 6510288969) (lf 846767993437749286) (lf 6510288969) (lf 6510288969)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3539279) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298439) (lf 7822338305145354944536) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 792708304966385672) (lf 1663171) (lf 1663171)) (lf 1925283)) (node (node (lf 9887797112474035109892) (lf 878304192119652376) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12684927117) (lf 7084387480700872769566) (lf 12684927117) (lf 12684927117)) (node (lf 100344827939109294114947084) (lf 1071944682177413140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943823)) (node (node (lf 7674638256168252833928) (lf 954870335869190202) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825623061) (lf 7379562422871689527354) (lf 3825623061) (lf 3825623061)) (node (lf 1008921229187940496) (lf 1071960076145508412) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114816747)) (node (node (lf 10671579275) (lf 9371765723749927010320) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 1062965520469164052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761883) (lf 8707908131370195288106) (lf 761883) (lf 761883)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 837761893560287260) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 8560136001704948105224) (lf 15503794375) (lf 15503794375)) (lf 16443613413)) (node (node (lf 113809185431691) (lf 107214866432028) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040468647) (lf 7822338308443889827870) (lf 16040468647) (lf 16040468647)) (node (lf 61028331806735) (lf 6936777493816350752788) (lf 61028331806735) (lf 61028331806735)) (lf 7315726417)) (node (node (lf 117108257235077) (lf 1144021520621748288) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852236821) (lf 7600959383852160712768) (lf 7852236821) (lf 7852236821)) (node (lf 134705007206549) (lf 7674638258362913259556) (lf 134705007206549) (lf 134705007206549)) (lf 2089087)) (node (node (lf 10551960982613777367054) (lf 7600977371862391160848) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956087) (lf 1062972120223285308) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 9002857881465015205936) (lf 2056403) (lf 2056403)) (lf 3227943))) (node (node (node (lf 110511187370119) (lf 3408255) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 900825483422728220) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 6936642381429482881036) (lf 128106595147913) (lf 128106595147913)) (lf 16040911015)) (node (node (lf 44531361898505) (lf 837759151492251678) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071953479747289230) (lf 7527136365566029725736) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523156041) (lf 9002866873271107174420) (lf 44535523156041) (lf 44535523156041)) (lf 2007283)) (node (node (lf 12282175639) (lf 1144030864524427348) (lf 12282175639) (lf 12282175639)) (node (lf 1107986125593821334) (lf 8265060189303468556360) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 8560136017098110894116) (lf 1827033) (lf 1827033)) (lf 3187075)) (node (node (lf 123708011454623) (lf 1143997876691763224) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325111) (lf 6051198663690790535176) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 7231970451485188653106) (lf 14832804045) (lf 14832804045)) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p26657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x397a78bc3ff077a0efc19582a09e2b1c543944ef9879e3be2789c31b08613c4603481929e1b184c7864f0f8b3e147430b4f0d87de3922785c0eb1cbd3c26191837c973f15145cf47cf903e1f3a783c5fb0a661872782c0890d293c0e2f387569e031f241b9880590ea201277fc8611dfb21d43d84efb8e261c3c3234ef98e761d5a767c61107fa07b42f3876c8f8b3b3c3e24ef78b4218140dd809903b53bd639f873d0c8d3bce2a4873d0df53bc607484f49a3715142b344498892158a211cd2f0846346a777c5450ac53bb60a483309dd706e41e381ce9dd30654773c1cf1cef3a8c3d74e53836e05c473b81da8133394c0ca4097812e001c04c4ee58bfa1d5a771c6731dc3195c34a4edf8d7a1b043234edd82b63aca76dc1571d6715047594ed98e223b5e30887350ed93b562db81ac9da716642a0817102b2076c75b85549da30e241b94ecf90fa2172766c5b71d5906fe0df80dd03d53aee2ce85411d752076431881c9d9703dc0e64ec983320d440c942a18542191a763c401030e3922625c23d0705100e2018c4a9d6b183475a4ec58c160f640dd81da9d870c6c21a4ec188ea210e421887b10513afe19283aa9d6316dc7584ebd82b6073a422c875108921fe43d887e9d7715540ca8eb9908621ec3d743f18e821c4430883f10ed93ade421887b0f8d3ad62d78ea09d67155442288750f7a073a758c1f702f606b2757c6730ed53ab60bf81ac9d5703540864ea98e523a9e37f87030c8d3a9643187cc9d4721ec3dd4ea18bfa187a74fc17f0e3a0df274ec1b71c9a39de0e78c6f8f8a21f43dc4c6d82f63922635c5a90e51088e01982228fb701cc3ed88770f151a0e34186810b2d312e3a08c438e3a1db261dc63b0c7e053419b47b590c61ed2618c5b7035d2fee37b87288f03087c3c04bf18d322e8604f8292973f17e42b348678efe1f42404c03d02c11fa604d80f9016d1f9e32c86948fbf05243dbc0450ac205a2397c0451ced1c9e39385830e5d07160e281c300451e5643c87948f131fac14f8e888efb1df4002478583860ef2267c7ef061d131626784c50bd11d760cc87558f121eda22bc7550ba61d721dbc43b08ad0ed60308596855319cc34a429198a60aa462583b705220e6410c83b518da0b0462e835106a63024637878182923a323bfc8770fb50ede10b8c3b055a0eda148c29104320edc33182290582010c62e8ea118110e5e10c80470cd208a2148c29118960aa6629833b18ba0b041db429f8f0a1f7a148cc5305523a7c6048219052238fc37a8c6f06a60f4462e4291853e30ec74f8c090292010c121886718860d9c14887e70efe20241db82c118ba108c1cb818d02c11a7e34e869f0bd10ede63683b590ce3a72154c29f18763a7c604814904323a346378c5306a6317415f82c117e231b404e8697052a1fa43c087dd0292086419b86f90c820cc4021824310ce310c15482730dc231aa154c367173e2e84618822d009601440118bfb0156029c2f4860102d10a7e74f8c09029208641548c5d053e3a34752429f8552317411383b3076e0ed414e829f1d461bd47524ea398ba3a8c752cc6f06a6314a751c2191c7e05240218b9f174208fc21f85e90abe05a211fc647004608fc32380230e3e06241c04ea186a2314a74fce9f18a50a4674d829117e21a5c1618c6c9d3f219c1a88c5d058231b474ec6e518853a6e04e828e9d331f7474bc8790fd13a5621d80470cd2114a747c43b008e19a422a4c6790ee1f9a26dc60309b5219e10c82b705660ad41518c6d18ba2fc461d8e8f10ce319c334831104513a4e35680bf10d321a43ccc85b0f313a2e3008566904721cc4114867856a2fc401882b718da12dc3278439056631741518c3b1d1e027434b821704320c44114862f0cce31bc356886510ce1dfc3c287e710460a5422383990742153c6258e8b18113a4643286ac9d1f027434b82170432002c01280470086319c60484390c9e12dc0e480bf0f261e5c3bf87850fce208c14a844707320e842a78c4b18de3a3637a83368fab21cc3ea43af82921bd41d783369d17052419b4e89842e01441184e878f423a1643e87c49d0719843a94c698af61f2443a884e93af275c28f85111d05275e6348e830a06275a634c5190a1a2dea5f9cc6918e212dc5f94e8393be141c4ea4e81809e19b4118482d90de20b273fc251048a308a73ec60d0b5e187a243c60f1cb511e624384790b2d39ee35286c68e8b0f043a1c7450e86191a73cce5103e6126e0df8022892b126c2c084949cef10ec2b0866508ad1a9635286a30bd139d62da81ae9ce716d40d84e7190f6210a737c5f50aa60734736c8451cd721d43de4e698be2073430b87bb10f6217a733c49f0975399625384fa9cc71c4c38787390c8d39861028a4e9cbf183c22e84a10a4613d272ec73b052e0f441df4e5b88ba13e272cc45d0c1a14a427a4e578c1a14bc2fd861a9cab30a461f82551889394e3e2887d0f5922162db81b087771f344318884836706e41e483aa835306cc2c281a887730eec2f383b89ca306040de81f29c9f1abc35986469c9b182c0db86d29c971ac435a86469c9307040f64e47870a0f5c19283729c8b16442c1808d092d390e19283c506c51b4e1ee8e408b731b4c3668e2a8ad715042b585b90aa939060bb81da9c7f052419a4e3d8426088a71dc03d0199) (q (ReplayFast.packedGroup 6 0x110c7bb84b91fd320d442340e18be6110c0708f769fcf169478e4fe58302008a7f1c4111db13f862218cb89fbf1a1c3954fdd88b6139a7edc5fd0c413f662e384e29faf192c71e414f8302053a7eac84308e13f4e1928d2a9fa31aac22b4fcf8e6a1dba7e6c5f702ae3c7c2218e7e9f9716b430d4fc98cb6114a7e3c6c909c13f1675c81929f8708d41c04fc18bc61d4a7d9c7350ed53eae24f84e09e1f17c47dd4edd8f62138276dc5a90e4e3bbc68d86911d353b4e2c8872c9d3701142294e818c023bba73fceb91eed39e62c8872a9cdf17ec30d4e698cb6113a5d0c5a91741398601b803b0ac9394e0c4805b80b6165a721c44d1ddd2e862fc861a9117060c0114889897213843d8883090fb181c7d9487b8bda3b4a43cc5f51db921de3058e5290eb17d476d48738c2639e2437c5411cdd21ae3028e6890c70e14721485b86be3eaa42cc6051e1d088e32a822290af08545d04855849e39fa40fc2571d01085e10b8e9a888b07e473041dd8c160772116c215045908c610a8230845f08541174293842e0a4a147c217051d0a5610b8294887310e422244478872111a2abc5410aad138e30384e28aab15042aa45518a8215422acc5410ab1078630581e083b3182c0ec41df8c16077a3b4c6090ed113a630384e889cf181c27344e18c0e1382272c60709c91f9640f87e48fff207c3ff485190c621423e0c8630f811e0e43987828f1f21cc3c7482190f220823e9c8790fa520d643788348f4f21bc3d347e390de1f8a3c3c8750f0d1fee43a87fa8f5721ec3d5414390f6050a419c87b1065213e43e884e901721f44054815902a222a412c81510491e7e42d879e8f23216c3c8485390d622223bec8770ef9172e42b85ca90a321642e5484f90a6172a3d5c8550b9515ee428857a8f0f213c2bd41438f56050a002c78700091e0e3c180049f7f19b4119c21504653ef60bb81db8c16076a7ddc5a10c2f181430b44498b4e17fc2244fb982f607b2369c60b0da5112e300844a8e37184438d4f078c1a3c1a7bec5b71ef93bb610f8eec9d4318447504bf1842e2fc2746c21f1d1939963078e6484530864114444f8876113a22ac43b08a91bee2a486fa829f152c0a7424184360902310c60d0c41187e306861e8c3b183430e461b8c1a186a2b2c5450ac912a621f84a888a310ec22844538876114a27ac60f09e9188e306862288d310f423444f78c1e13da279c60f09e513e630784f889f7183c27d476b8c221daa3b7c6110edd0cde10f83368673087c19c4335843e0cd2198c21f06610cce10f83329c7f087c71f4f3d82fe22120f8c61303e107ae30981ea9c93184c72441ed8c2607b20f7c61303dd1db6308876c8ee318443b84ef388023cf238bc7171de5395e2d68e569ca3184c7284fb7830e102c0f9c61303e53ed622f85969f6707642e384e29f63117429584989def05c477b4eaf825e025a225c5450e12112a38dc71b1d5d3ebe307845d0b2d3eb634484729f570d641b08d709f533cb43e341bf8c2606fa7d3c47f0b2d3e96388872c9f471bf43934fa18cba1a527cfc17f035d3dc630887411ee13e7637e872881c3210c23740dd81ba03840114f9b9dce06427ccc4a11f2f17ec29284d298db18340fc8c6c9f2b14cc1044f938e4a1d4c34386ab0ddd3e46305817103b53e3e2fa81571dd521fe39a86110e2221fc3b54f8d88fa025a7c5c7390e6e191a7c4c5d50bce1d6a415c8751055154e2a081571dd639b42a94f8780da0e547c1481d8c8e3a9c38787248f9b1f3440e842a9f0b3db421547c3903e1f0a7c1c5f502ae064473b8eea9f031ef477e81909eff1eec42f487f8d821af4754480d90fe20327bec7150e593dee39983e51e351eee43d87bb1e753bc6309845d0a563bc27bcc6ab0eb1310e309840f1885396e30980f11cb53dde2a085529eeb02d40e84f73893e12fa774c5a31dd13dc6203876c9edf17d47a44f6d9d4620627b5c45b08e50dee2fb837a9d1716a47454eb38bea3aca7b4c5b70e513d9e39686770b2d3d9638887289ec7110c2374f61869a0d1c0e74f5f82e206522b3c5450c02159a720c60b07d23902201c61108053d7605681cc9eb7164c0d54f599d461e8a7abc82d0f653d3e2fb8f4e9093218c42447a9903e1ea261acefd0f4930966398c25049630d241bc7ad0f6321f441b419b8f62033c43a87a5021906460cd857103213d562fe8f298c1a07e47944f539dfa206a745c5451d1511262a284489ea302d4282810a9e971cec2048f4a90db21bc4364f4f816a07527a6c5850b2a1ca22b1c6030ea5112e22585629e971844388876c9e8f10040c38f469e93055475d4e8b8e0a3a2a7a3c1c10c2639240f98f4581ce084278fc59d1e3d39566ce826b1ca93d0e30187589e83055c0e74f3f9cee0652735c1930bee02d43d88e6b03993cf63098187038207ca79dc1b9079205540e7437b816a07321bcc3790b2a0dea79cc5d30baa0ef2763c6131d8d3cde3068f289e6b02247394077810201dc0114f338c221cd438e83f70ed93cc60dd8f2f86e60eac401c8031e5b21ec4064f2b8a82110c2a8480190fa2002794c5b10c3d3c9e35e8f24909b21f4426857a9e4b1c5c38d86468acf16ac2b34f23910620f6437883c9e4301a40cc4f1f82ae065278ec60d1d413c6e19281b29e33184c2048e489e2f1d0c78b40e981d2) (ReplayFast.packedGroup 6 0x180c802513f8912196c01d8454a27b1554736837a8aa3166c2a8472b8cae1caa89dc147014e008a3e2c56d0aee185c3e281da9a9316ac040815f0355351e6a48d230dc2351a89cc121025e135289bd1371ae635541298c22a26f44dc123825f186544de62a82491b4144d649788cf11ea3d244be4d4d8cc2199422b4c29985209741288269182d30a66a68263049630a26a6cd4d18353b5e0a483388edf3b5c39a876ea267092c1288d5ca087166482150c18b324302898c3c910f144be05a810ea25b149430d512b840a3c72894cea30a42217c7874e838c021c247418eee9a9b095c6a64d2f9a5e0cf4685512782ea44962d090f88b7f00640b441d5807a05a20e5c1cb0b7e0752891c04122430284066511f8146033288ec21b04320a1a88dc043008e1592865d0cb10bd17062e084e0a2331f2c41e87c90c16035422d87870b82138a88bc7c7206b02d42fb9034a21f3bbc8878d1aa22b392c3ac51138382082a888cd1b1dde0524887c04502c144362e985d5077d442e2538022893717940f94185807a01042b240dda206037488181f103de061424d5109810601e40114eff9dfe3c7a883cef51e4f1db43b7cf270edd134e2f184d2a20b07040f750df8b0a164c24b4d279a4e437c1a483451a11349e6598d2706b63412881c1bd030207b23ecc7d90871053e0de814ea2030ccc37c86f50ead43fe2cc85f10f8e3a147518e7110ba07347bb84b30c2d43f67b08372a1f7180c7e8c6b70eb121ae2cc85f50a2e02d430b886b10be171c4198e71097e3f442aa50f982aa17c479fcf3f1e7543de277853aa1eb00d406650f3893e1392878c29707710ef639d83bc9fcb178c3b74fc7830a3f9225cc511093e3f1c25c50e18bf64382877c1570b3a06dc04c50eda17e2102875c52d0c4143a61fc90e781ce07c2872c3fd0ed93d262fa81751e91438e0db8f90a1c314cc31045518be6110c2a850df996e0d0c656409982ee02647de502388b6408a3fec5550ffa0d8a86ec5850c3d436e0b880991f21436602283b6827b03ac09e50d78be6127c07086dd0971408e0349022a1ab17cc2aa50d3891611ec2cb50d18cee19d42cb50cda19a13d2867c5111d8128ee2cc859d0b3628ea866c2f909e5432e41984bea167196485950c982ea0652863c4431eed0a3e04f828ea18b0fb4424c297077d1ff642487fc9bff337c2a78dfe900705d419283e50e1a3dec401837298ef3a5c3f84bf598ee2fd40818c98a16b0f3c85a50a782aa429a861c1cf0f822042860c7c5213505ae033819082cb05ac0058164a17f3a1483e50bd87e610c285dc5af1e293b2e0b881b70b3a055c2fa8fc50aaa21044258e850f863b2c0ec50b9893e42de42787b89fa31bf47e850978bfa425a75bc1db1d6e155284bc5af212d02a60548022a16b0fac21850b38cae115a858c3fd1db142be349853ea15b40242734ebb82b20e2475d50ab9e5a3bf4764c1931d92066419f83aaa1530564853c3890329429640087aca14710fc2f450a180d6043284fc16d06f942761f68430a13717b430b50998dfa3be284bc7350e223b643b5842d1eca1cb43ac87030dfe19cc846509587f63b6239fc6731de91cf63b687711eca1cb439f873d0ce6196432350939d0a3ef2848c68b1d4d39060b881590712065475d87ad0b7e3a14720508f846e0a0a846c69b0c8d422e18b8430a073035481c84e4a1131a4c396508781aa07621fbc3f71dea1db2814c1bb2051209635d8faa8fb320943ec50859a363bbc3a9815f2107198422950818886056c437507f8a32127c06a81d90f8e1f2c419883d097e1b2c27250798ed61db435c83d520f2139a83ec1b71c8141ee0db81da88d311a42cb45518aa23fa42605079907e1f3c0ee50778882136283ac7b91d0a1ec4820d04103b13d467a886cf097d41ce74281dca0e31994227506f82fe06c2836c45d09e541ae72790699f161d4a833c07d02fa06aa832c5c5097d418e0db81cea0c3127c427505f8b2a06b282ec0410cca115282dc0d503b9416622d8faa81cb039401140ef81da03bc01150578f8a185a82ac0870351414e39a90518e221daa827c087036141362c08593035d412e3488646a09319a41db504782f606c2821d0430aa941167bb90439ce2217c30b50418aee138a81fc5011f553de67bc84bea07b0f8c81dc1bb1f7940e62e381d8a06f117429d46bd8d821af475350359d460732819c5fb1cf940c639d87589dff3bfc787502f8b2213ea816c7350e3a10343b6502b881e07b2760c4430be63b047bb502987ce3e42813c6fd0aa940960208452a04705c406a81931dfa21f2810c45b01aa408443e4fc59f8a1552810c82b08e5407e2d6861ea03b1bf42a8501b8bc6136280cc4bf106a1efa80bc73508221db280ac6930d22114a809c05501214046204900ca01f004c0b0500d8e821db2805c76d0ed60f5435c81df09ca402641e87caa00f056475d50059f1617a2801ced3092d40062fe8fee9fff3ae40c84fc388163f0a7fec1c103e53fee00c81609ff311d4421c8430aa121f63e4883b10f911c62d48e8b0e0a05447778193088215dc23844f18d4a13c42544ff788ba13d27facf8b0ead3fce0ba838903313fc622d84e288a300ec228472b8cbe1caa445c18911153fbe2d7861a9fdb05c40db81d89fd71d2c2f44fb1811616cc3498fb08973))) (q (q (ReplayFast.packedGroup 6 0x150c0a144238c22108a1d4c6650751437e2fd912ca19707ec87450978b5e3d92815c1872055088e1098222875f087c1d7504582b216842f6855510823a147c84f978b3217b48224e1b8b4a463a2d3c5b12255112e2d3844a9b6705fc8a344f9a12e3ad2278c4f909ee119488540ab8bd202ac2784889893e22226cac1c10c261cec30185e89b2307d40bd81b1037e01da211c547087a16dc38885968833108c20b84191a2d355e6ab8d9106a60d746ba4d919c2a38c41ab8d809aaf386c6ca834f1c61355621d843f1f2d30962d285f91ddd22ce21f843d0a5a03ac27a485590aa309412b82631aad14c629888b2833f067c2cb4c298bce1d6242acc731b6609246c8440f9852103c42a8d5504b630ca862d0df1ce542f618990bca1830f4c1908436a0b7166c43c487b8bea21ea75bc71d1d6d3dfe39d85e89b3b0f9c82d4d778bde140424f90cb213522ce21d843d011216d4249440f985231146b082491b390fbe1f787730ef2191c20788b31aed3d862db8547087a1c5475bc17f0b2d35de84a87730876003c01088f9228217c44c0816902b635dc45a8eb720861bb418d8cb09d6f3adc1e78cb706a632d275bc94307920f4c65b4d7782b617c401085212136410c42f86fd1d463adc19b8943196606e47b048b38c8e103c21d909511f245042f8898102b622cc84d904310be1bf47518d77116a3adc4a18eff879206e40e74eb7879e3be4435860312e135de84d885f1d4617c40ad904303f6080448b88d102e2418c1a98efe916710ec21f843d09fa146c290851512ca22d4459897097773dfc787496f86a60d046ff440f8876151c21e895f0c221c4476c914107aa254c2cc85ed081e16dc2cb816d02f624147b286fd10f6238a497d0c103b521ee0ad81b71d6d103e21d914112a63b641ea87350c0a003c01088c302ce0564207892f1252100c6218337126e241477b81bb19660d0443d492f8b320f540ba838911c643e4877893708122412207c43b2282254c46181590b321cd421f843d081e24a40ba8389032a3bf4430909b09fa146c2908515128e22944a588b38b66124c3019138881f310c10643ef8c8e10ec6bb83ef12ae1dd44c286110e223b648a0897d1166233c1c8840e916710ec8a0897d0a8e10f42db859703ca05fc489892f11ea21d61e59198881f255c467840f10ea2504204820c90eb16740ac81950f5e3a8c7c788f4881f05c40ba840f12250fbe3238d77004222cc46783ef12820cdc43a892f064a0e244b78bb7887645024b7c8cf001e00844be816702b2337243ac6471aee00841f78337128222cc38a88cf0876003c010914112fa059c2ce88f5079206e44b78875085a1bf41be85850e5125be0ac83c90372337c674834123190fbe3238d771166233c21d800f087e151c01083f1130a450439d83cf12fa059c0ac83ef216a46545d8896f0baa43124b7c73b0bd20c8488943ef919e25f40ac859d004224bc19a8175071206543d68e85125e0f3c47a913520fa1bf44898ef907de3ce2459c43b001e151c010843d040207dc45988f5122606dc8cb894107e226148a0873b079e25f40b4815b176e24bc83e87c71d460dec87d896e976f0f3c2db8715216a05fc8ca859717632ec45dd834f176d465e0fb891311ea06dc2db843b001e151c010843d07320f2419b914112fa05a40ad85f5039e1ee4742903d125e1c540bf859706fa10b45dd4e058b6642226bbc6471aee255c3ba89851c0a10ec8a0895712fa003c01088f502d2056c1e58cb69c0b10ec8a0897d1db2255c1e18e05232e100c204919aa32f0f0c21d914112fa3b64388861112ae151c21e8941232e16dc2cb817f02f6466e497891311ea46660ad85f51d39465e1e1897d001e0084467816711ea05641ea85f510ee32cc4898325081f103c49751938b6e3d92702ced900420eb420683389aef0c4c8c94d6d9ada38146bb83431c2d381619e833b1b0537e61f684329adb35b46fc834f1c09465618e8228a3270f4c21b51919296110c4a944a781be129c27a44b988b617dc2d1844302ae3ddc07088410f6212e28c7c5f90ac9158611a83ff07010ea62b08454874f0ea42e483a6a0971a34825518d8b3a21d28c5c6730d46191a8c4c5af0e221cf28c3c5b11d41461611a837e903f085440f51838eee25e28c0c1bb1f211f5e3c887d6a2ff0bec33f86c6a2fb19fc120517b8c1e183424681190a7945e62468092a2ef19e4120517580b2015417f5167a2ce2b528b9c3e7163145c601b8092a2df03dc026806e87770eec3b44ed7843e08d411b8ed70c82008a557c3e107be0f6c557516d94ce1ddc534516b87ce2c1a8b4c3e907ca2afa8abc04f22ad459e1f18b48a2cb0dac1174233809e08ca8b0c60f0c2602848b051638d320a4a8b0c11122a1457e07a80cca2bb01448ab422d80a208b28adc05104614566339860f0c221a6c36351578cde08c28aac0a101e5454e028866d0461426e2cc909aa2a301540794c77813e31dc187514f8b6e1cb21b8c35106aa36121b7c3710af20dba8a6c25d04c630fa04ac5b30b6e025263bcc770525452e8a58cdd06b635928a5c34506863312401c389100545264b589690045451e2d882050359451637a8334a24300d4088912086ef052c1bb833496f714545bd51438a06141c5bf4b7b8a16146c5bd51418b5218043828eeea00b) (ReplayFast.packedGroup 6 0x14d47e5525b84063cda790c5a31e4149662f785171f75495e08c9255837a07aa929c2051e6d3ffe7ff90c6a3f31ec474281b723f1125692784950a7d494622f8496a49f16cc2d7853ea49b051c0e3524b8432086c14147d78fae088a924c2012181491e8d182cc9d9f07dc0bd87111d9d44ee2db81b1035a015401b913aa48b00e4921c65d045149060fb8434a47f152c2a281689fd71d447f552178dea0cca410c1bb02ee0f8c0f0481f809a009c07b80728c93192440f843910421f7270cc5710aee11ca6fdc24d22c935e66bc8d6f1c0e0d3c6fd4d799af2361419e8e189af30cec1a18d78a32b086490b9194a47b1c542b0469d8d421a741df41c9805a072405b40bb813602ea234c68308d13c8e0aa88768b93180439a87528af3051c0b044e983be07742bb85790b8e17242748f230ed13d4624f850501aa17dc05a81b703b213943e387cb10661e9c7a84cef81ea482c28f8b62998b33a4677835d198948ee30087051df144c60dc9130a473055c86d523782ae21da91ac1bb07b20772919c77316ed48c63b98b2ca45f249c916c17f0e2a44e2915c385085547fe1c7842aa1431aec5a450398f623a148ff4307860e4282721c0d51d0a1ec490683d50ee21ae481c4e098e0e16a47214aaf9c122aba863c59b218d2eae0888baa88e31804238513d8bea44f286bc50721ad421630090849daf052476b51198a1244627fcc59b1ff13f362ce8fcc9c83167472050818b3642021fbc71d07ed3f162ce8fc48973140c25c4ec980d23b22817d02f0ee148a63458724a44f15d43b4522589461aa2224c705089148862d49220a4471a4c24b52218e0a3c52769c5811da5487e3bc877313a5477e1ee83e11675139606a91df09c948760ac9042a4371c4c39652198e763f4290bc00f0c8d48564d980691611484e11c8288a4231a2c396520f875a0e02194c32906f947de72f82e520d911962508464871b146c8fb419980ce0e340cc520d8f623a1406a8fd983be07742bb8fd8894f14ac25350a38a8e428a905c51b0a422722904c4d909b6128429e520782fe4612902c0eb0a4e480e25084f6a4031adc3ad51ff81aa40e681c857709cd47f60358472a0db1284291906ca3f70fcc84551f9893e410606a90408ed71cd43b551f78a162d7a8fac6bb150547ce0ab8554a3e3003400f8160895f12bc89643b78cc20eda8f7c149008605a2878c3d121e10ea602283a8a3a7180c06486b723a547b61ee83e114e147ae18a829705f5475e18a91d689c704d409f80cf09fa138a704c3e11c11105e20b841d1a3106267428ec480f7106469a406380f6062403151e982b22a8a8f3c21f043a0ee28f2cd4d076d478e05681d2a3c301741204f57832e3d5c7b551df907e1f3c0ec51dd872e13628edc055004547667b681d0a3af0a5c16351d5816a110c4374e879d0e07728e9c4a10a4e135a6cec1bb1b39416627f90588c3b149430e5073a0e6205a8e8c3230ff60d8a83ac0d5093e41d40e85019816a40647ba517387d245ca8e7c7a91095472e24f91caa39b1c7c7da4b3581aa2cd289ac45d0a5644d27b1c5111ec5470e2d691c29ccf141473351cb8a0a138a5cfc5a5173d47262d6845d0a52124a8e3c7a1021946ee7c591ba9d0f3a1c08551c58c1647123b5c71d0ed5471624f80d50a0a36f40ec85730f561f1a8e1c5290c3547061f083dd16791f6e40f804f0fb502660b880991f7a0d1478051bf846a0c6417d51bd8a56121a8ddc7590eae1c0472551b9893e1ec442785731f5546de8db8b4707c22d6a8dbc3d907ce2de28dac13f09de04d28d9c03f232d46c670c835b1af1452e8a58d711be20d246745169843245a28d7c683048146b60bf8380a3570e041bc8719066d4126509806b13150c7618e8436808f011c82451a99a9a113a260c043045104f6295813c853b0cac35086b5053a13028d3c149066d469638f87191c9539862428e6108a516ee10c821d058d130610f8329047d12f625e85bb098137066e683451b813f262418fc8a347198c11451a181aa138a8cfc055011d060e1bc838103060cda8cec66500820eda8cdc171210d466638e877081cb03ac24340df81be03922e5c8450b95465e333822888cb119427d518f8e6a1d628b4c21d059140de1ea8ed8892b125c81b8494a29b198486c44a788ba129a8a3c27522170164049506589ee13ec22e853e885f0c6c2174e0987ba0f645904aaf955e442c5644dbd893e03540ec900909c536de2de906487370e6c6de8e09074238721cdd1471b760e6c6db514787460e747015143887a151c2cb40e38186031c011406381c608ec031505f85aa0b4c1c045838b06417a89cc21f04360dfa7adc5890a920cdc1bf4ddf9baa377c2a78cd488c316047ad406388c2018a885c3d9221544d624c84930cb60eda5d5c055006a024a5d4cbab1752165a4f1c5190a2a140c4f1512d8a8217cc3d548ef91de23c40114843908611ba827c17f209d23f647d88fd0045441620291049c93101472450dd83de07c42ea90dc9fef14ac7fb4f278e6a1db479385831d0544ae1ed83d714e1444e0c3840b03e103860ac80e0a18f17cc863510b87ae0f6c55e4f758bee3dd2853c175214d433e2cd90ce9d83166c76040e18b36038287cc3df22d143a62859142a0c709848a650438bda410a1b8c35906e1150e2f890628287)) (q (ReplayFast.packedGroup 6 0x4b1e2909042a58b18f495952c382b6410a960c1b70a8631bc0ed52bf891a14fa406c70d0e663dec40687689c8b1e041bf4e3f8dea38fa397c5951c8a02343978e7481330e2404c52a19002391a893c6010a8a45043828e8b0e4e31ac21d865b008a47c42c787130e1e15e43238f8b254110d61c4912687d70fac881843503e20b748d552bd87ce3c8a1f5c3cf07d610ca39fc6590e7d4aee1c5817525733e3c73b8f1ea56f1c447b8456582c215920c5c0170042062c8a152b582ea0e2c7a9cf531e411db64e78c2c8e7f1c447e7873f0ed91cf6388873ca56719041f74fff82b23ffa91cc1b70b3a48e204cc3e90e1a05d4399832501314ac62d090a6833305d40cc50e59d4a40f20f7c1f103de16542f390e4a55f007401081c721451f067bd81b9079220443e088ae9d8301b40ab8ec0a55b01ac4c5c5f313154aae0338f9aa0e741cc21550eb840e43aa954c0d52072471a0cbceb9032d48de2fa9236a0eb17dc83a4cc580d23312882c59d22093cc61928f30813306ec04c52a7836e436a797c56f1e5d4a962808f0ea547056494345ef8bde185a950c69f0ea5026604c8f2e9d13014474480d70f3e1f8294fc4c91f914a762f487351cf5409632d90249a1f0d64687478b8b563bba2c1c583229d01d63c58074a53700ec8415299810e2212077c0ef10e515860bf85609ea73d4c215510587b206ec8824fd990721f1c7ec50038b66400a844c5b30e2a4222943d287218d40ae81585e718854a5e0739112a1df0f741c590eea52b17d40ab83d9078e21da949cfc70b2d1f9e38a85b70fce3df20f0c1770e1a0fa40f0529188b614242734c6d880a31b2947c603251b1adc932528b82ae3dda262c6010a8a3a2c38291410ea601142629082a5131c142d48f64a50f21043d89058a50b0f54806c71120194a0e1038e7ca05f17d48f94f8182aa3e040e54fe59fca40ba940c1570b3a44f2786c1ff1e1a161493d4011806a024400880cc89ab17ec29284d4a4ff17d40ab81cc89331a4c24c527d8b663d92435c0b503960f0c435527b83fe3c72733c5f7016a399a834c5b10bfa186c38291411d16057c7b487270e263f2432d84c720d149de7259068a4df3a1483d526784063ad292bc7130e1e392a3f3c7e70e5146c60e19144a3271adc166518782f607d40df925700ed44ee0fc9186a0eb06dc05a850520e91cf61fd85b70e79448e7538f64a20b0e447fcc15921b53f7e07391049e7b16cc3964ebd8b663eba75bc1791da939ce2508e5f08ba13540888492893316cc24c4de58992448a260c6670981215e10f821b06f1164e3bf8c671d12189c42b458d8b1a16042c9858721a20a0423f86949bc702347394de18a920cda0f0d11903c1320e18589ca981f320c07b8c0e9b6737846f286c91bc535963088eb680b705f402d44eb8d4a13ac2544d358bfa186a662c45b0c0e168c2a081570bea3f140c986fd0f5a1ecc426882d0e163f7c7b5457b8f8615ea210c4211a6916e666285b91c4a1b247134cc59c5238b436f8e2e93cf16740b881b702b63c8c86d835310f527962d4860124d5276683e8c6f115d273e12f82531aa1270e339869b07dd26ee6d282471af9216e662885b236126ce1a38353134f0d746b2499b868e35e21a0c99b06820d5c6b3499b9ae20d2c6f8498b8a26110c7fc41898ae206243dc48af8bea3af2433c5b7211108ce014823310ce38f2456c71506f918762fd861c830708144f2926f139e060c1f8877313cd0fde7668f3d006e05a2102d26f139e060c45788ad0b5e266c75a8205131605940aa85fd079e1cec77c87590dfe1ac472587130e5a412c3459276830749bc4e789bb0306464c4f383f724cd188e89d81f087ef16dc0bf87150c1a42ec1028db324a6188c8a78f3d0f02173c869865921a20dfc13c8694830726ec38a926f139e270c1f983f7046a0e040c183790b0a1bd478a43f7a4de273c1f9898b13660e4c4ec898b133605940aa8ceb0b661c5493789cf115e22b478a872d0cb21a2c1fb89e70ee60f9c4f289a724f307fc75a49d9931626cc1c989d9012e266c0b28155180549de4d989d924eb025c1c98c02a24b05a40d749bba24a26ec4d3817b24de273c0fb85b71daa06c401b816907f2440a4ddc9bb13860f8c0bb81bb224a266c0ed87c723263cb47bd89e6a24b26ec4e1926f139e22bc456898b071205d44cd91251006279427c89e6a4e7145430b5271838249c2937d26f0ef22792937d26f082a1dd44f38eb523260822938c4051cb949be7f1877513cd1af67d986bd1ec9464e8c988af115a49b638886bd1f6549ae3ab92698e4e1ca433a8f8aa4cf1dcc4f252658e760f443ac4f3f82aa0e4479f47cd870a1f347de52638cae1c9a7a2c0c50196008a20cc187082f07b47a281f280f701ec20c84171a591e263c48856a42b485465b8d4106b234b290ad215196a0d4c660521586a20d7c6995049a092276690a806d00ce2762824d049147138de241844e8c4716c43114295813a1a5c14a4e078db21bb43728e369b0b004400480929adf34641228d1299cf35bc703926306ba0d0c6734d6fa4ca35bc6c2834d1acd35be1a2835f1add49966618cc7068e332a931ce0719be0d2c67c4e0786c20d6c1a48e068faf00ac3eb8072a4c3027c5f880d90f3e1fb292fd1232242124a864c38b2191077e0bb81dea4bb) (ReplayFast.packedGroup 6 0x1aec6064cbf8b5e49ec4844bb18b5e241446192f70afe238c49489531762252c65f88a503fa3c1a65fc1750a1a16bc800852f194733144a34bb1873215fc4a988c311c6055c2d792f7125200843208339001e058c00e84ab12f2229406680b5064a31f24bcc1fd1d6917be1838167087617bc8a085fd200213f44bc88c312a62ec4452925d11c612e44a34bb1887645044a985f302e2127c0dd896709ca1cc439986b920a2257a4bcceb50bfa10ec8a081bb03ae18341cc8207255e1cc439a8979176224ac10285f712cd2ec624f81bb0c0e17cc89689670f8e40a445a4979893e06ec30388cd111a234489687c71b39259647c8981097225924b3c171238917be0eb860d060e0e6421d91411d6a17f480085ef115214cc4468183255e224c39a85f5116a0f9c4f348a99296081c45445ef887645040dd8167001e008400e80170bde231c8a48171210e23a43e385f50f7517be72b85ef200213f42fe860d037605c484387c91dfa03540eb8399255e1cc439a88cf11f225bc7688964919f1f3c44387cb107a1aec1f3922709cd17be72b80d5200213f42fe81d70c1a0e64462845b255e1cd446886bb215a3672183c43b0bde233c4b381bb25e60c1c4bc88bd228210b4466816d1d8a0f143e38ea3115e22e24bcc30725e6183446783991ec217f495787350da71dd4499430782ce17bc467896725e625e41b3860d037610541cc8bb10bfa400493392af09fa1b4c39a87cb08261e9c30683990bfa4abc39a8017003a03cc1ec81670eea25c445a8e5701aa0c344b2830719460c444914bb183760e643ba849f0c0e1b4c3e3860d0bfa4abc3988735225a25ba4bcc3670b5e18340c587110eea23424bbc5fb1e6d233e3bc85ef12ee233c3ba88c911a125de31e86410c8a18e43188f5507dd25d60fa929892cf1de41cc89130c1a17f4957873512c31dd448b490ba282243a2f7c6410c8a18c431e86390bde0fbc0c6857f12ea259c30a8775119223e4485896092cf1dd44c088c98e2223244b349758c2a05b40ba89670e221dd44b045ef8eea0e644ba92f30c1a17f4957873512de4a5447c45018a0217ba4bac1670eea10ec48b873522821844487839911aa4abc7c785fd0c063a8c489890910be4a924b7c43b2282260249ec43b127925864c28933030e10b24a7c6bb197d24f68a0897c925710ec0078021003a005c8a088ee92170e2c95c48ed8dfa425a464ced903ca3ad2455c32507ae37ca2bfc43b001e00840b08e1a8a3b06dc7738f5e885b1c544b344238e7610b20b3c42302ce253c31e86410c8a18e431883ef0eea18344bc85af1d6a1cd43888ed90bfa450c28e81e5255d147620190110315108e0b3894f0876108c4bb860d0a3a242c4768f61228224ac43a89748a3b108c7aa89768847059c4a7843b11da1474495877712f2108c8a0817b12ea21d4485451d8b6e059c4a78547087a35948c1442d8c2607048514167976e25d40b3892b085a05fc7a688c90dfa167428e896f127914760b3892b085a3d3437e817f119214744858bb712ea42d44768ecb063622aa216c51d1d9e33740b3892b0e2a2edc4ba863d0c8218e4318896712ee10b449e83cf216a465418d8960885b059c495842d0afe3c5437e8bb712ea1c544b389770b3225be89888ec885b2edc4ba816712561c544b389770b3214744858ecf19ba3ccc4bc843b0c8200847b088c902b22ec449e833703760f9c45690db208a10b44b74bb1a16a0c6c10549678c1a16bc8a149618c2a23b4105815b17623d8228ececf02ce24ac38a8bb712ea10fc320854700420fd497a81ff030e4bec47685b312ee22b4455815b12c20cdc28e8f97088636544b34ecf9d6a25dc0b3892b1e661dcc4bc4cdd976e003c96f453184fe49120b3c16712ee14c42d388c88a632edc4ba816712ee23b42fa85af06ce167485387ad24f63a1448592ed25d6279a0b3c0210c820d9c19a8bb712ea003c3b9897907e224f419285311192059c0ac838919b914c63b9897907e224f45db89751d9e108c485816d03760f8c49785150a3614844b389610a6222aa97dc1fb252d4be60db90ff20f94bde38a92f58c26061c8a152f38c824bc632286310c7a4bbe31c83eea5db0fc4799893d207a24aa88bc1b7222e41ea975c97907d224aa974c5df0bb6165a973c5cd0b9e4342614c5d518512eee2f88bba9bcf1b5c36c86cb1bcd3d060b88f40a5cb0bb421841978b36065c8634beb81f22faa25dc83509754b8e1c492e182aa32d296fc02102d14b7660f824f1aa14a660bd9298a5b71c143ab52d180d24b42768c1571e2139260ba83251da134be0bd81f51c9134a66978d28a5b320c425f52d782f6039c0f552d582f6392288cc1711ea140860aa837b1cee3c427eac5f50b463f549454edb8e0a450439384831db53f0e0c387151f8521f622d86bb01aa42b484345c380d20354810887d0d0e1cb438591190f0e170c84352d38bfa4a0a968c3911ffd36f61c881591ebd15ce2fb81b70c12127c2828dbd210e13942b987c70ec21eaa788c5a31e214b3e0b88fcca47317ec9294f418b4601a48104edd8436086414248438bea3d02212d239084a48da234c5c71db90ed61da846889ff166c22184ff08b6210a966c38b1e91473e0ab8069218e473c89752cb836e4632964cba1184a196c2418694a1870f240dc90c31ef5)))) (q (q (q (ReplayFast.packedGroup 6 0x152c05091da92e3137c4b3d15d0fc21e7c06c49658b363caa42dc85b0a3214544ed485b93aa14845bf437190b625941b88cc706ae33e21a0c967068235e2183c307041d259e4cd89a692cb216c1b8834f06a6332a4b1c69922ae3a64149496192c237b436e8dee92c31b2c3688dea92bf17d44f3464980561922485c45b12151f6601987d89287009c8b744ff8be613fa406c3e51019109e2ce928a8843109c21049078c06241a478c54b11e1111e32a8446927f04546f249398b3a40ba459c8b302cd24de2ff8e08876735540b3429d87660a72238c5a308e108fe42b823e924b168c7ab49178c0e46e2485c59b21ad24262d59084920f0f3c90c48f18b163d6a466c3e122e5111e0198446918f31bc7ba48c58e2619e48a748bb8be22ec245ac6bf0d5122a672591a5114f08f41c040dd82f6352406e489f82ee4b023ecc6550fb2088a1d8c3b1029a3a3244ecd7304ae353a44cc899113a395413382651865227644c8c2b1b3209a46d0489991322274127825118a9227644c8c3f04ae374244cc24d04aa094c622488d98ae1b2c62c48319a8e20c436786d51a8920c669086c91a3d1d861a4890a8da7021c618462188221b140788fe48ae716dc0fb9046885b0f2419283e3037605dc1c48f23254e16f4797442387da10ba183c5fd0c4234d42d88208840b165480841e182f63b0a0b3c1e108464bcc10288d5060e24041f8891702ce003c31e80210c72005c36386bb085a17ec72b928324a6241c0488897117615fc0b18069121e055c606442d9212235475a85a70bfa249477c8821040e22ec0da86fd2502225a102c423060e07844808905256e25820f0c6d3113e078410292b712bd08160f0889f25e60fc447c8eb50b4e17f477c896f040e234437e8ecb1169078697985fd03c21b4c97985af02ce186c5db8953040a496c29a85331186238c4a384b91295081636981e125e616bc30d84fd176e254c44f860d0846059c45280d5124a32040da8f61125205dc216928f1295078697985af02ce4a0c929861b0afe13f40f088f1040a23340db81710ae6395c43e89628ae723c42b9896a83c34bcc2d7861b09fa494c941816703c222e444980d50ec223a435d8167093e05c4979889f09ca06d44924761912622e400b8423003a03cc3af92f302ce003c31e86391cae1b1c47280910d7601a45fe41e1801e4bcc92980210afe058c00b92831cfa1d7c44f86d302ce18f431c81e1111a055c3b088a91cae1aec3638091114e30340368899062e40623b0d28324a622340ab859d02e217d40db85410c0e127c3b087c720fa41ec44e90bb0dfa47cc4208763109d1d8673890990aa910b624f860703b21f1c3e5912d107a1d8487941e18bea003c9799253004215fc0b185af0c3613f400b8423003a4a0c079889f02ce0784216849f23f202d441884bf0d564992216c8c721323b2a0f0c16701aa06dc3af92f30c7a18e472b86c7126e231443e859b03c205b421688bc926f03540ab86bb192d227e36992f30b5e1834211830702ce24dc46f81b70b4e22fc2bf893f0b3a17d40ab85fd25064abc30d889f0e6213f44b390231276395c49c46d3860e1b4c3ba8965205a250a4b2c77525e618343698f61082a108c0b392b7190225944b88d258a6640024b2c8d1200214d42bf89649903082475a49258c1a10fc2a385fd1efd1b4e1838c81124a4adc3694ca3836e0772640d2f30846320465183070eea250a651c5af0c1a1c44692818a99034adc4a7877510ea25ba4a7c77511f10eee1f4870d077641f2211cf05060e108c93889408847253c18388c90eea250c2fe8422929f3f7c97985af24f60c1c49b8c8125aa230c0b3800f0c7a008431c88e30afe254c0b18157080a40344af86c7129d320645281670a1a16bc97b8929060e24dc0078021003a07e4461857f02c6238c0ba895302ae328c72b80cd129602d47838c809947230c45285af19453f7e84e8eb5213a0c1c7828fdf128142760fe92f2a0af022473a4c1b84ce098460d45018b3e41643d88500a0330f3c84e4f6b8d123daa7c7c15721913c1e30c84229e0b18549794ed18b0a432a767c1f502f63b3a2b2c43b001e008430085649d9f10448734ec583ea4a5a761c1f521cd37ce0fe90e09b2b127c6b2c5f72031349630885fd0e6a3d549574cdd80d233742d9894699bb10ec21e806500d2488c4a348cf81aa1ccc28688ce87fb06ec8cd41ef87fa07ec07381ee8a0321742804cc583f60fe47614cbfa28205a24d3cd79197e269c1a04cbf9af20d4c1a04bb1a0ae41ea485c3551a49208621d890a8bdf021c78245ed8bda23d42fa893c860f0c1c97945ed8be217b44954307860e059c2f78bb11042499c452482190423d5448248218c1a3d84494839903ae035441085fd20024abc27e87310e6a233c4af4bb18b4e17be2d7830702ce17bc5d8857f197e49ec4874cbf82ce17bc1838bb1197e331424f84ab001e15fc01081630c1a0e64303801d0a8217cc75a81ff040e235406688970372055c28280b506f632043dc8619109e1cc49574cc58b5e49ec45d4cbf82ce0c1c2f78bb10afe337465f88c7198a22ea66ec90f12d633160ff9032997f059c2f78307176215fc969800f0042058c3068399087e151c00e8639002e32fc2fd8e571cfa02440ff81c711aa225c957890702ae1cd4034929d122e) (ReplayFast.packedGroup 6 0x42ac3e445c382e2168c305845b0b85232e0b38207030613e44b988caa0f3035422d850920f133a61e984ab147e421c57581fb095628fc5ab90b117322a84523915319d2291c0c18b8500d22a840b283c91006055459c8c051f86025a8a9c7152293200c59c4ce9895628fc55083c9095628fc5238aa11c0a2c4c0b2839319d1421e2558a3f15422d5c0eb820b212a2e643999037172a3d067a0920516721ae41dd50378e661aec1dd8b391e830c6c698497382ce1c442d7872d0d0e3d044b984f8907706e44018df116723f0c58944738a3e116c948883b107e20ac3d484730dd204327acca9b0d764aa278dd1fb16293c560e58f59021d10be1f9842e9df3291c0ff8a0896fb2a840ff8a56947f074477c8969a12a2df2456d095154507460e888ad1fc61dda456c4e512d207443bb86110732180c39a92af0c061adc39a875324da1de44a841d1947e25a40e884e483e30c4c69841d1a12a07445c581f703e107462db839903a205fc1f9922d0e2a34c44568f151a920e0482f8e8d0dea08f416f80211c9e191c7c5922483a30f240dc85f1210e0f8c81e83250f8e3a8c79681d1074e02b4146831307a6464a5c8c80b1e3528fe4b49149206e28fc21a8b90a29325a48a48f33169e2eec698831b0a42060a698c3f31a61452684a8b4f086a421e3b98b3aa06f28fc3bb873518861ddc76c83d50be20f24791877915a13c6630183d30d6e463a77cc779150934c61e98430952b0f4469847778eee2a525c8c77916512e3e27d816697171dcc5764b7d8ee62a8a5b4c77316b12d3e3b98a4892d325a42724b3189920b42586d03716b11dde3bb923295bf148430b88611dfa4ac254ac77916ed25a64b486030ef24a345a24a3f8ef228ca4b4c773251e42545ac43f594920fc451343eb830e0fd41f544e592d22e442728773171d25ae14b83ed221a0ee439d8757236239724b4d16f22e508161028f1889cb454c5b485fd09ca16b6941818289cb460c56f915316d245c451f817122922e4407a84e516fa01a41e98a9502ca055478887ad1d0a41f459891fb24ea2c32272d171147e460c56f915316d205c48a48b910bfa25ac4b485ad238634d454a8b8b09fa06dc84386bb119e13945a785c520623be41dd86ff166246949088e4aa30745245c885af24f61dd45b451718b4e45c28b9d09516d145c68b78b68a0bf05fc82f516fa2a61de45c751538eea2e448a4c96b12d2450e9369096a25b035490691c686530ca41fb5125849630aa7b5c5a300da3daa884c5b30121386e70d84c91741441e1619107027200e4923510784320b0c8848138a20700e48d150e7807e490a6f6c3912295339e10f821919cd37966f68de513e543967538456941f43941c88385141d439657883891421438639d83c0a1b7047417f50d784e619e48f044f3887a10fc27981669cf3160473c5031879e40c2865d0a715713706177843092cb17cc4b24cd38c021cdc38087568e33370438c8cd29b83370438cc71906a20cfc6e1471999aa0cec668432d8c861c64011832d0df543260aa842ca177003400f8168834b0fcc85d419f834a48fc0cf50bb8b6e3c540bf8ecd0f0222b2856c15b02aa289a851c5bf24993ac62db85739df61ca225ec511088612f20f8c3f91d6215cc01b817b220607c4920816900aa045c8a087050e4e0a042449170a143136429b462387f2188a84ecea310be148484d50998a2a2eea846c15b02aa29227dcc7151f7142162778e54a05f1bf478a45bf801216fa79ecc971e793f460bf88ac9f2f221c36c87688a1f110c2878f969f733d341c04f3d876217a274cc7111e79387e0b885a11175383e4db8773136937f62ce91309ba3179c2ea8fd09af70a3c74c822c9a631cec695c603240126be2908515135d34366868d31067a34aa6b9c043234e18bc1144cf19c1e35ec6b9835706aa387c3c08cf09ae7383c6bd833d1bf9358635b86032411231e463825f04ca3582463cdd104b635ca435c8c720f9188e0fb817b0c463ee237bc333242e1bdc7b445178a2e426c0ad885f1d4621aa811c1af035205ec10750198b5e437a807d1d9085522ae1c288aa9ff743a45b84fe58d6613627efc5890d4a3bea7bfcc251d362e7a7adc3cb1eaf056c797c8af1cdb39b48634f2b8c96098c71e4f098a2a27f23edc2570fb53c1e37f86fa89af180c26b47db804e1f6a782c5a90b2d3b0e2d984929cfb1d6430180cc9cab059c88386c69a471b943658d229c6f1ee42b8926e800f001c8074e099e120d8a6f8c15507264aaa665cccb185937be0a58f669bdb056c0aa8a329bd700247fd47078b523784383872497630e245d84de582b22a126a4cd491e29378632d86591ddd36860dc85f7122e1ee479d4d998016024a6bcc20102fe3cd242cc5f110b135562c2872c9a9f03dc6164d498cb21cb26a3caf3064a2be2665cccb1b4d0e8e0aa8cdf0746333a0f6c17b03f207b2674c15519d1351692e82089a43429c2b78e489a3f0eac872881099f3310412b8dd89997098c6a84c978a963782619c08706320a2a5fec5b71e292ec61928df08efb196c71b4451890a1142314c25122a5085602882150efe1df4314915a96ff15142a5858b0afa44921dbc03b076d279e33989e68c9311b432449e78a92151c32b908c934f42845a14073809a03f4039403d807a48fa4cdc0350a8e)) (q (ReplayFast.packedGroup 6 0x6dc2fa81cf03123aca2b4c5010ad21de41e58ed90e6a414417183d50c461cf40db8875115e3a8c35e881923fe2bca39ececf1db20f5431192b7158e2aec377c1b90c0915a628087790c4615a418483050d7a21d457946bda0a61b140b38ed905ea16dc38880870e520a0c10c926c8c4718447be922d1ec2103439f8bfc8ad31de476785b70e22244448986bc8a0314042b485af082a3f8c1048ea08ad33f8c2b44605915e3db491545019fc614022e1c5b30e49158e35b85628a0314042b485af0a0a167c2e18a05156a05d41c592b9256e2b0a2e1c5af0a0a170c43a8a1c8b874a548778425250a2c6a2b4d02d0ad2170c30245698ef23b641ea84250ad118163bc8a0a8a0b14cc7374501a0a61ae428285010ef2282c80085350a5a280c503815b250d140628281b70c0a400429a8875205a1402302ced90ef210342b4c8751441141676c83d5084a170c80085350a5a4adc2b4902d0a09170e76c83d5084a1c443bc8f71081a2b1c95d8aba8b3f1c4420687710d8a059c42b91888ad305d41c58fcd25722b02282cab709722aca280cf5b1435138e03485090219126e86f84e4885f351480f442d81e2126c72c44239dfa429a1fac50321e50fae1228d7c879f3dac036875d105d07fe25286a8827b04f40ff85a70e7904f609e831b879e07c44b54207a23e0b220d2c17d036104f60ff813d0b4e42c40d2877312f625f431141a5930225fc311413d827a07fc0d285a707d5069609e875f03fe06942d3831a834b06942728207030604f43dd81ff0ee6169c0f88b39079221aa1f5c77316ad0c6e5c58aea840f49240ff413d87a607fc84a81a509ca1eec5ac813d030642f441d87c71d460f247ba413d8b4e42545cc84e50a2a17dc100831b040e04f45c3859f0c2e2174742883b07a610ba103c31b0402169c84a8b9915da139428a86050bee2e5c24f82071af2022459d883b02ee0f8c3e387cb0f8a22ec419883d207e15a427186b90f5602b42824207a12a2e5c2728b990a2a14dc5c38d1d0db2140209ec089027907fe1f5927907d617f40ff820714f20fc455183cf034a139455c81830a32295c4fd83ed2116397453281b500ce0c2c1fa91c31eb10fd655c8183061607fc4fd83eb0bfa081c53c90310d560fc455181a509ca146452b8171151a1a241c98f210f5a1ecc742886d1f221d9c377420783fe22b40ff8a5703762ae40c183eb0bfa27ec0b8873307ce40a43e387c9119e3cb477e8a9b23862a342d18ec883ff07fc1f58f0d040e0fac2fe81a509ca07fc39d83cf0eb21aac504839907ea4a0c0c185190846290c8e18a3907da422c509830b20921a2489787a10f4a1ea4742882b10e23864377876720f5108e05a85f7093e47e496c420783fe0f3c1f583ed2116069472e81b509ca081c0c18519084610b45544423834a13940c1851903fe0f3c1f583ed211617f472e81b5016a17dc0b8907f0b86470c824842320422c222e1c519162210b60338423861644bc0aa90350f45081e1e78207084507fe1f5842d03fe17f480f8fdb034a170c51f85388b873b4493d45059a4636da216c7bb07d617f40d284e50a0a10b45138ac516aa4b4c0b891c303062d2c2d18069215a39aa216c5050f760fac2fe81a509ca10b45048a4321d6060c84a8a49079207c44358a1e885b14143dd83eb0bfa069427285f725a6060c05a909512d20f4c8e1842d15b201a40b283c902aa16b6602801118fd10b60b885f70b5a0f4c1e481551be210b42e145ad87ce055488b450587d617f40d284e50a0a289c56281711ea216b2282c3eb0bfa1414504909514924a0c4b981828a0b1eec0d284e51572060c84a88cb0e660f242824ab9a5a60faa51fc1ff07f203c486e496995ca42545cb891787924af2465d11915d914167ba87b90bee127c28289170d96359241dcaed207a2cea3ddc1b703722b120b5c39302d50fae1f5927107d60f3c3dd820b1bf11eee1e783ed1e250fae1f5873d92d22a821f5c3eb0e7a1eec8588b688f770fac39e8a27034a139456285150ee62c3470f473d87d61cf484a8b4e8e7b0fac0d2909909c90fae0d284e50bee291c5ab873d21622e648a48b5721622e641f581fb03060f2441d473d948e069427285f715d607c459c903d0f761f1a27cc4fb07fb17442f18756834b4a3c2558a3f07fa48e4550923909f2069459c8b5712f625f439e8b991ef62044752907d0c462baa39ed23912fa25ec39e44f9a4722d5c1e981f715d642545cc84f9167240f47d48f7a89f348e44bd897d0b6e180c0bf87151a921adc3ac85df0bb63d9c7c543fd87fa40cc94784ab147e2d5c5238aa107fa2ae457588cb09f22e645c291531c0a2c4c0b2839325c12ae65ab83eb21622ce44018b9889f3168c5ab81b902e213e45ca88cb17321ccc1f390290f8e1f247968efd15723b240c14ab991962e643998f4091973ccc8648b3889f305c40dc8507212a2e6443e903703050ff69478ce91cae081c0ff818309f22d2c51c8ad907fa40645c043fd87fa233c78c8b8689f333a480c84f88b873c6c59d44f999d2081c0c183d303fe395c30184ab147e059c7f784fd0b862b145be8ef9121a01a427c8aed02ca0f244018155157230148fd80968b87081c0c188cb0b86289c5248a4312e7233c6ce45c38b5e168c03481710b862a6c5aa8b97036e1ccc1f390290f8e) (ReplayFast.packedGroup 6 0x206440d8ea31dfa3dd479084e50a5e2e1a184c77500ee018c9388779074a4a2489383cb1d1605443828b5b13d22ff459e830d070a0f5c9158309102e16f45c843a5882a3f8c3bb8b9883a306e46f841bf8e2e15a203bc77500ed037634983b480ef25e40e880631fc601dc06e86010e0a449c0fa80e725ae179c48487570ea6022415d82c50269037620a877680ef25bc3098b9913062e4c3828e8b0bee05443d48b5b078e3bac3dc8ea31002206423c817b12ea07d40ae8bfd162e06fc06e8077167a0e9477683d5064a10ac1b7824f182111e65c985f71d16054477587bd1dfa1ee44009141008a1c1430085a90a8a292c8878605028a2cf438a87250e0e11e422947a98e0a180439ec73b07a21d5a302c3d71a4117fe27a816683a3018c6f984ab0c263f8c0e889370bfe1c144b785630bce1814311c1f525ad181639c8e8b0e0a16a42a2910f23e205147c58efb21a21c92262c61303821cec26241d183a22e622b5c0b52101154e24e90b68a27144c8e745518c0e4182216c5d51e05107e0438f9e865302d419443a5870a0e3c57943698bc207ca1b1c51300d644ba194ce6d03950c261e38f851dfd06d6301906a833718347be817f0e2a40041ff8561070208f43f390d30bc239720c4c67d1cf5018e1b4806307960c343ba818903363d54800860d036a0c245fe84250dfa0f540ad87a90bea2b2477591311d46166c40c8add085642241c78aac86131dd4186815b155e13f42fa8309157a107c3dc87bd1d0a4834422907b166e15c429285291eee2ccc2218b2e861317d474e8605159106d67aa85fd2002183439d83d1251e49943ab86ab0dfa1bfc0da817f245a0ffc7b088a8836b056c2fa81b5036e3a747598b330b3641d45978529166d06d627e85f515c602d42a881cb15ba1efc29488351ee62ba20cdc3cb0eea06240ad80f5082a3ad4104900109fa17f418685f50a820ca42a983090e2a102c0c38fc3033606e477587b90f7a3a8c3fd8845103206d437e918d1d6615ac50b859b071e28f42158363085a14bc1d28a4520c229020dac5af0e51066e5158afb072237c403381b50322066c0f943098eea056c2a6816509fa0c342fa8309083e2c842ce8ea3072206e479f8f83103237c40b6806908562bd459783d5062210b4297869319b62cdc59986dd1b29154e0ad8367061222541c592cd02ea1ebc41986fd25723a8c22081cb015a02d45a986b72036158a194c0f5082a21e475a41898ef21dd4186855306522d6c0dc83c702b622bc3de87fb0c0a2cf45fe86fd0c46062457746238e2a05ec2058fc306fa1cf458b4605878e1812194c0f50a9a1054938820f065222ea2a9c30d01ea17d42a68415149608440ab855316b606e41e381651be232c41888b168aa7292c0ab80f5082a08442a6816507960f4465b44259efa05fc38a837d0702325c11a823d21a61f9a20fcb21037222ba184c3cb14461814515406386d21dd43bc80630612499c7aa89ab10ea056c1e581b70e2a05fc5fe88af0dfa1ef43d487fb07aa107c70443098bea27a40ad83cb06122d6c2128aef0c4622ea212cb5b130a260c2db854d02f63b140fa80e7167a07ac0df83850bce06f403b86bd03561bf40ea887086130f2c0ad8d2f15de22ec0db871502fe0ffc2b08bfd115e2c5c1be86fd0f7a0e3c8e840638eea1de42fa854d082a056c0b2885700c618342d78eb520021094104898d138e167479f913102da05d437e89bf0e2a102c7e18725136e0c247c389dd21a6178464b8bb303e60b741c140638a9a05940ad85f5082a2d6c4f48983130a292c1e581b90b3a21241c88f3f1d663e6c2a980e702da05d437e806508822cf420584191f8617542f3889b0eae1d4c03182c5058201244394857882a215c75a8879084b40042d7877502b614144bc85350a5a232c0db88ff084a106c47d48ff94823d6c51e48fb836e17d40e787bd1dfa167443b841f1ebd232e5068ae315ba12e45744879a4e2082242bc7750ef217d420a8a4b0722215c577887902da401c37e8f4c90eb26fc43a89aa91772bbc43a8b3c86530ffc194484995de4a545ad45618e2a1582202c1c1080a2122456c687219d1066205841891372d6c5258b891f0e2c5a42bc1b70b3a0f2c42b432982fe1c5419448978e1a182483e817718d122562ce8f8e90f30704202841690e305ec0fa81bf03d617540de87570ea601dc15d813488eb1a2423a48638b36475242bcdbd1cee22ba41dc211205520ce2fa8f1f1d72109a3fcccb71a6e153c6a047bb9f661ac479246ef8ba21aa2204d011081216547fe45018a0234b22cfc2c923660b32280c4291a310da62808369256e1eec89d86110e6a17f4957830d1db20f542cf91430dde0f2c76c83d5212e1bf43d446ef91fe23ec1e586ee8f8b1b8c6eb47bb8a020da495b8735227618443dd85fd255e1f123d4c1b70f511f16933859f228621d444d47bba276499c44b889522851ea64578e3710f11d7639585fd0e061d4a2b4c6c502ce3b7a1fbcef520a10da63bc85690a0210542a68fe3041e0da42068e9f07ee05247664369a56e1054107875d061a3b6482986c505f20bd41718c991a220da459a8aba86d31bdc68b83691a291d764d48875137918160dc83d70c091cfe186830913691cf6191838f06c51af619288630ffa1fe42b8856f2541188e5fe86fd0313))) (q (q (ReplayFast.packedGroup 6 0x115c37f85690ce62bf458482c9059a2b945608aef08522bb421b812915712b063ac860315812c26351873707dd2bf622b86ff216619cc10e86a707dd2bbe3728e1495db2a1c574c77315112b9633990e724860b340078ad9843a1a9c8724ac5958a0332148ca8505212b1601a82828317412c391872123f6062a12ec25d048a09446bf425d9aa209746d34ac38ce619ec3964ac18dca1bb455a90af1c4d2aee7008d7d069233ca55cc6e5156f1bb47134ab58dca2ace3748e2a9553184c9494a858212040c6474a398cf6165a509ca1318ba04045fc44b59472326a060c4b7096a37544ee8dd6817b180c22b87590bc646cc8ee4003817a000c060483782ee20da02bc057011e068421b4a6b9b5a368c2a78ccc85232fbc083829094c7298c5f780f917f129962c084fa94c703f40818c7894973a9c77d872d0b021a1202dc093012e16dc02d4a498b5e1cb2523c269049e369a522c24d1899290e1328d9e947f042469c4a3d95fa13fc5804a3981fa3052513ca2718be09947094a2784d2099c6264a239446307c1348d7e9447097412d8c5e943f4b7412d824518592876235853894370ba46d44a1788d6114a509c10901fa32a2089c113086d28365068ddb0d963772506c6e50db238ba504cf8b1cf902fe04e80be940f013407f80d8937b01544de4a05891a26d2501c05904f227524f2c2f51ca927762418e94935712344d549d5806a04948bc49a98a4226a24e1c5930fa2088a4dec119012526d6339827f1f4126a628a89a8935704c429f49a98a3627524c2c99113da01a45314671813603dc05b422d86d608b2029c67100a608c24c1cb6b16ea110c5b1473f8e7e0c341858b048e7f1cfc4e84981a3822de41f48b2a92ff00d48cf497ba3ea2a221efc97b225629f41ef8a6a92fb1a643cd8e97052525ee5398a8907ca29b24bac5fd231d25be8748b830a222e324b4c51113c124f65b589338a322742498c781035d24b64c48a2d00d6284248ac1590b3a4352489c56905c616ea488cc3b0bd10f661ec8a7307ce2a221f0c99701aa2a0a1ecc3e107b229f2487cc8315fd1eae24f87aa921b24345b683d916a524361f083e7168123ee0ab85f51d46478c47d47ab8c161eac3e3883920811f9e46287e69213360419e8e0286570c5414b83ff23d646fc11e832a91ff15c40ed48b5976e41a2252c4a511690d8e185836287eb1aec1fa48fb8bea150473887ab084e127483b48cb83723cba0d1c7150e0a068a45dc8bb135a01b44e448bb80d2019c57e48ab93a6019c58347438e0a0592150c743054122a61c9838915e5229e3198f7e8e3f1c7c453432b87fe0f4414b90f11cba0cac725859f1f1110b61e8842d1cb9226e62080f7194122562fa85f709c90a8615083be90ff20f47d545f98b4a17e47778f7f1d2a196c1434233849208ca275c5dd09d513c627984f090fb1c5482f48798c063f92014c0291e5521d63878f06884f17d42134857827a2a12424c041253d20de1f18f309043143443e48198e0a27923fdc6011db51f362ce8ff88e2f195c4e144eb8ba213aa302c09f1d1117ae2958e7287bb2fd460780fd17d508ee208876e82bf0e440c840ef881605ec0af815d01de08ec8d54185830a446c16543c7887a10fc5c7419b88223c9a03bc3dd0f99018e03b860503360f1c03141a3973e309402285af03450f2e3828bfc878f1c145fe87050e2a16bc20a8b9f184a01140d1cfe717421c9410485331f91018e302819b00ee018c1e383cb03464a243ba8933126241a20d1c1b707ba3ad480087051d164504635872702be068c21d87131f924b2483484c72496115c18283c30f990f2e944882120d21dd448a43c7a24e066a1d2cdb30dd21b6471a419b8c0a01dc03183a5079616bc80087150bd60f1c9338183061a40b438b8bfd09fa066c3ba81b70ff62e5c86f84e50bee02d47ba900f0f7e0e3c3d38b15225e481c03287811f3d1fee90680d50f4241cc086838f00ca2c547cf8781240d1c5e1ec83e103362d622f5c5fd082a17ac21783c7205a0f2c3ba81b714922e1c0b8815507223ba21e3d02d10310e96302807700c60e941e3926703061c5c1e591df061a06dc3ba87cd16751c5e9338183061a06dc2fe860d0e6a1c5c95b92af0796450c3e6892c878f2064486890f22850e9630290010bfa3ad42d7807700c610542f58209085e141429684e50ff61dd41d2883723be29245ac83c71e4520de82987170d720f2c7918a1f1472290c7268833a01241621d2d2b723be0e9452447fb8b5e105475a82090a0a1394800852d0bfa10bc5048ae50ff620663ba8aec8ff72b642d190530d72432c41b90588bd717ac2fb861f0c363e54272471787aa0f641ee900d1639181603186052442105438b902d0eed1c5e3ba902d1731181603180770c0a1de438b40df81be46f238bd2891d1610543d484130eea3bb459e88ab16b50eb61d68eec8c0b105438b87770c091c5e3bc87170b6e24f44bd887e8e2f1de40b28415041a2ce49718a468c0b1dd45cc45bda34e481a23cc27305f50e961e58f2286131174761407780c601dc18483a51eaa449a1d2d2711fc6060c7aa9001074a3f0c3ba83cb09fa29245ac8b15037242341c880671be206442fb87b309ca20b4292852f172e3dac5c343a5830640043ba8b3b14922d6418683d7071605d40dc83c70856) (ReplayFast.packedGroup 6 0x22c43bc87750a322e4a49ecea71fe91f165c380ff022e2e1c1d98b8700561adc3e289bb135614ec0788b828f8b13f427987c50a4224f207fcb8701fe327c64e8247194d22c635a88b081ff25f407f44938cae1634249497d80c61de43ba8b85154922c63bc877511621eec4f440ff81fe0eca3e2c6b50f8903fe07f84c39b56360c1238e1681ff00ac50680f50cae1b5c07f858d092626ea07fc02b057a2ae407f824901ee321207fc02b057a2ae402880ff01ea30e404f897d0986137406d81d71705130e07a8a44892726ac24684c309252ae66a78c86948b1adc29d4a0d80560f1c32b83150f8b22844e887bb243d01d62468eae805700ac03a8ab9141a291413990e70f892ae6015807511362832513ca271bb237341358c409447288c6ae8c4104c63762531c2f30861284e6ea846d1bb12646371803f0451226e17582c88f8b0bac16646ef94262c4c62046a784e6123401c910a80eb00ac169807481ff03fc59e44ed841a34f2267ce2b0da238ba25ac2611c2903065048bfc80eb00ac16f8074814b018c4c8407596b601d416f802a80eb00ac16e83c70cf2086c8598f8b21ca1bbc3ac402b957200ac6d486e51b3500ae55c802b09d9013e531889a80572ae4052802b0d4e12d455c843105920bbc506402b896a2ae405284370182018c121828305121a4c01584ab141a1f1442481290a7a0aac277804f1bb636d46508dd50d2e164c3278e90805712d40528ab9050600fc1448431086e03040318243055640543e28129019a14fc050846b07f2082c0c6802b009f1b946dd8c61195603f42c984ce805731040278db51baa3284015859300e91a9e13f8a44896b12d455c84ed859a45a40528a0d148a1a9c339869109d912d655c9169014a12d45068a4504fe1a3434882c90d4e0fbc3208ad8896b12d406480a5157229143498691141a19cc3e291690a6e1afc276c3ef0c82439225acab90182018c0528a0d148a1f14349853f0a7a132c30784ed09de0a0c01f8b1b096a084410785b702f62c745bf8596963b1c8422b4b1b93a2463c90f46499c5619247114b139626375a588cdc31622357225ac4b51a312c266188595229d2bbe39a90fa95730c44052411b823634f255ac2e11c3903fe07f8c8f01ee32a207fc10501fe31e23e2cab90f8a376a521c039232d02960528a43148b2ad458d8dda948702945778a0c94131c843918a08848b09146ae4a099f4e016a4e7ccf904a2093c62f49bd9b36290c616425384a6093c52242539882094c6e64245848e09146e647d7943e2c746ae46e38cce115a232c039140a123429e8093137a1192342c2531c29135e3b689ab0765029618980a4894b02f43ac449389f614f223ecd091a26091c696412383ca083205ec5d320350296052821908ae199c26080bd072e08a4151800f00720c54091853b169e3a9c7c584a482472d2c3918b090552124c82682111a721b8c69e40a588ae1bf4052870502462c348c786030262018c5828aff16061454961413194c21de453341238eda04c45aa40a588ae0294167821d17120a6c16b82d9078e11f438190e51df6048a23ec60321f6178c26b84d9090a00ec5c0809282472c2429f89ab08fa1a1208bc1170ed9029615280a506420294091812702560ad406489cf161a1cd422b87590c022d2c8ce8b0d0246049c07a90b320a60aa42358c151a26342469b804f0fad029618982b5170e2e2405280a105ca2eac890906d02ce00d422b8e7d0e720ecc5049090814b0ad45c383b308ae1c0c15a8b89170e282405282a9091a2d52052c3c70149282600a89d516a9029622b87210e0600d40528e7d1412177c2ed868b00b5029622b8703014a361434590e51f161aa25c4c76d170f2c345c2d05305c63b62586cb0d00c62c143b98b069707083c4e74b818a7a119429f4b7d918a1cb42d9809696d319741544b5b96ae2d6671586cb1c592d5e36886dd1c5d2d564dd86e31b0236a45a9c2471c2926ee4dd8e10969f14fc3458494939f344c60a82491a11216e28f885a8edb273c3b68d9e939f2d3c12489cf1ae12d3e60f824718992d2e5a58e270dba38925a5c6e30dce38aa584cb091c521b2c7134b098dae1b8c71744999da612621d9c3b31612384c1238d7e967b31745f780fb17f12cee59c8d67067e331a59cc33d06aa337a59bc7150bb6177c04780970b66394a584cb0907652cd659a8d7f183e09ac6b84b35966a097c1308c5e966b384c1318c4c961309541258d7095fb332c57e824b04ae307a57ecd7f18be09246d34ac18a8a3c121d9cda71aa209846cf40c1941a45a45608ddb15fa17f43ac80c107662cd2060ca0d15822bf42fe87590e6e115c6ed9169166e199c58d918b003a23a458480c119112cde5068ac115fa17f43ac8ddb22d20b2416880a316122cd658d8b338e6e42cc8c54b09801e22cc0664afd9582376c58d8a0d16122bbe57e8aee961328343398ac11bb645a4349869108ae1bfc58487590c062ccc35f83ee966714dc3e24b2f841a346258ec24918812c6e36e8dd89137226c6444b1381fe3282588c34919a92b065608ab4961b45b45304aef8b3e115a576c9ff00d22a42572c1a70342165a560c457185245a4506867321661bfc2b48ac10c1a40042fe87590bbe3e2c73d801d001e0ecc45984ef019a224c168853114c52b0650690b322d2)) (q (ReplayFast.packedGroup 6 0x22122c31700ae00ac079869b048a013c08286b50d6e16ec95f924f098614ea122c057001200ac079869b092603fc33986930d6e0b0c29f82830232004600885b721ea006c09fcea70ae503fe161828480af0c44004400b8ee6256a004c00b001204fc24a80f28017002409f80f300562c3400583fb00560b0c34d86730d8e03ac27783170a6203fa005cb0d0f76015417883eb058d002609f802b01e61a6c02b824509ae08648d18397055a1adc004800b001e00e4883872720063a9c2a7c6c30a6d135e26b8b0d027e153c1638dc101e5153e1228057027e0bfc0948d3b0dd2346217fc2ff0dda1b9c6ec44d7848a04fc26b802a89eb3e2c37d8e4a8767059c29b8efb0b850bfe6eb86e91c49094e5bd896e848b015c09f802b01e61a6c32b86731dc61b1c2d98f0b0a563fdc08c85d10bc61d5c49e8705001a08642dd9135024210dc1228b0c80af04fc01582530586015c7079103009d015e01582530cc6015c09f82fe84a7015c09f802b01e61a6c12e82530d6a1adc29d924f076616ec261c6c312421c941f6c6ff07dd0ece02b813f04ba094c01580f307661adc29d86b50d360ac469882fb0d8625ac1ea83f90e4e130c37f891d07dd094e09f802b1c1e04141d9805705621adc35a8d3105f625ac1ea83f91c1e1c9c2619217161e351c28c8e0080af0ecc09f802b01e61a6c8ac86731dc61b1c22e8e5f00ae094c01580f30d3604fc1d991590ce61b1c771845d1cbe195c02b81f10b66383c02782b105f60f541fc83ed0986247c48e89211d51015e32b92bf023213d42e885dd0bc624f43ab800d00ae28221d9c13f00562c341d984d784ba0fee33182fe87670c5c09f80f300560ecc161804f140a04121d9c02b01e61a6c33986c71dc6397c586813f0f764afc122413f86260ecc015813f16190ece01580f30d3619cc77186c723ee11741898b0d005603cc32b831506260c5c15b869b0ce61b1c17284d7023226ec27a85d10a3214844b6893c827f0adc1d94105820a0fec09f44f9816a3e0217fc25d05fe00e4114449585f210c223ec06312a906060c09254823310f421f85fe820b11f463c40f3823203cc7e782ed0232041401580f3078e1a8410e8fb31e4a42cc33a413f994203ec6eb4119823204fc33a447d99120404647413f81e600ac16b83c702321a8410e8493027d0c5e90f89d10eea27a209fca4b0e4d0466079802b055a00ac35b813f0232041418b854f07e50c5e09f8105062d0fee08380f91951046609f802b0cae03cc350821d054e1adc1fd847d0d261a341f985370232125223ec3fb027e00ac07982a7161a0fcc09787c487f704fc01586b701e60a9c18bd2bf07e504fe0828283062e04143dd802b01e61a8410e82b107f61adc1f9802b0cae10dc100811d03f60f1c77d8819027a04fc3948581091613e429b413f8056195c1e388190efa3bec3918ea702ca1a2c33b80490a6e399430784fb0bba3d9c445813f08fa1dcc5878aab14ce2c2c50a88a9259d11f60ad8a6887f700ac1588e0f25ca013a18bc1050f760a0c586413f99ee1b6466a410580560a9c07940ff81fe04146eb8a8518b904160828107188103fe6448a8517dd03ce079802b0cc6086423e80f30a62414c09f80ff07f60c5c14443fb827e03fc01580f30cc6086413e86930d1a10dc1fd86b70d620fcc29b811d092b0f1c7c58ea71df61d5c39485d114c90fee07f869301e609f449140ff81e600ac16180ff072e0adc35b82ff092a03d42c683fb1911125624a81131c1d03fe07f897d027e10dc86d83f292fb03fc01580f30d6e1ac401582c30cc608641298e0f022627749278b4f12421ca48d1800f1d4d248638783ee8ff31fe40c1413f805603cc3318219027e11f639386ff0d624bbc52542ff939e11f46cd413f81fe00ac17f86b712421a4c491813f01d614da09fc0f301fe0bfc490827f0d261a34491802b0d620b0c331821909e604fc77d8ea71ed2039c106492380561adc29f83f2924303cc29880ff20a6094c586476d80c61dd43bc8aa48ceb16346ee86d11bb1163636c86e91c5911f64e7847c8a9f04bc21b447d948e30b21fdcd9b1882376450987da852331fc646854f1925094e12989bc82270a446208c89020a375a07fc0f3056e00aa079c11301fe0b1c07982ff02220a0a089c02b0d6e044a1f9c3f30dae1bb46ee43f39bae1b64714411381e603fc16382ff01422b1207fc31101e703cc23e82c701fe044c17f40f388fa0b1c05680f301fe00ac17f82fd019e0fec1f983ed07f21adc35a8e0f07aa130c58b8af3161e2aac57c870d0a3240f439981bb0f9e3e5c74344c3935e1dcc491892115ea2bec556881902ee06ec4978b148927197c931447d862603fa096cd390dae34fa079c12d058e1eec3eb80ff025a0b1c3dd825d22ea2754079412d89261db4096847c89270ecc3b6802b08fa25f426184930dae26ea249c6570b1a124c246917b00ea3b8433a8ae492fb2f345e3824717b522c6753926a8faf04843e2cd6f1a1103ce17f82fd07f245d40508bab01e6123c23f906d24bd03fe07f9053161903fe07f82c70f7645d41f5c25d0f762754122c3eb0dda09146cd43eb9bae0fac6d2425d84ba366c8998dd88f771f5c50f8d9a822f1ad43dd40ff8f8a2e1c07f811705c23f3c5c3802b0d6e22c426b89ba916300ac35b84fd09e6) (ReplayFast.packedGroup 6 0x256189805880f3086c24980791df62df202cc059009e19d202cc0090cfe00ac34d821b0226002433f802b0d360254027c02b009e002409186790cae086c34d92b30261013e02c80f3078e002413c82770056195c33c801104361a4c1fb831701c2013a079c059001209e413b802b0cae19e4008821b0d3604849598317027e24f43778603249d0166004827708620bd41fc800904ee016421b40e18dde030e266853e80b30f1c004802b0cae19e4008821b0d6203fa008c01100b2002416f812b024e04b204ac21b00f1016602c80f320a5016601580c30012049401586b10d6a004406380c30586002433f86c70232002433f802b0d621ad410d80e125662c3440e8a2300b20252070c67f0d621ad410d8d3122fa25ac00980170662038208cc67f043604647714011862a0042098c21b0cf21a542d9813e8023030c00880090056049633a812389260f1c029c21b0cf21a542d986b1027d004600882df0011004600480c300560bac16386630cfe1a6c10d82f5002204647718052823314ac7fb85b30232174445840c38632030a082cc1f180a0d2462440c38186041482941218cfe086c36289e4822718c495940f381e60022082c009018603ce17a8ed881c33bec75384f48187002411c8235046e086c01580e10562030c1e3830101c6041435886b51f16392c753893d10ea3d342ea832f082603cc0f5410581c2030c18e80f382520fca061c0e1001208e410d802b0d360bd436384311f621ad495980c70056032484191410d6a0ac40618009047208dc10d80e31d4e3e2c725893d1ca23d3443a910d1dae1b4c1068b2f196e10846f240e1801208e410d802b00ae0b1c35082eb05ce0f1c2188ea70d6a3e2c7a687571df617540f9807904f23da4106813480af00ac004805704e619d203ccea70e4d015e13986630472086c34d805387da1c9a004c02b01e6002402b80e1170a014c0908fe30245014e082805700f200ac07082c300122e1412e81130e6a03cc34d86c50d82059c753875700a6134429b82fe820b00245c28ed901e60be401580f300ae01e407081250232038401586b701e619cc32b8079058602b402b80090d361aac36281050fae1eea082c113026224f403186010209049677182c3015a1aac2668125109214ac3dd91410262018c082caff160a2c046bb8b0281c30414070414b88fa23ca089c9190ef22472070c0090e22038402b8113202e048e1078d390dda3462089c0f30056002435b811301c300ac07980090246052c01580f30012184402b80790e223b6409c8119027603842dd926d0e4d038632b86731dc617bc247847f0b76279c070414b80561adc01580f3001201e40a5869b0d6a16ec76c86c512261bfc1d9414b8d3619cc771852b0916059c2dd912282471b1436082f905e200441634121899a044a03cc079020b2e14004407980f21adc0154079805601e4161828501e600243628121005601e416181050562048c17c8ed88247090c349902513ae36947108d7d1952270c6dc4121820a0bfc0158079058601e407980090d8a041402b8693050604842808d39071a3fea082c02b00f2133400480f3020a044e362853a820b00ac03c82c3024a0a0a070c1230b2d01e607980090d8a059c360873500ae1844015869b1fc61c4495b8ed905f20bbc20682c70432198c2b4893d1d4e152466988750c06011c7768331029601e408280e1060e1fe2070c6d30117083409d40798a6e434c1d94057a12a0022029c7110b85004634d82190cc63952004c05300ae0bfc015805300ae002414487270d6e03cc34d84931dba1bfc1f780110116153a029c01100ae00240158079086e014c090824480a701e40088057001210dc100802b01e610c41fc82ef07aa47ec20a869b0ce61b1c075869322b21a1c07a8243058e086413f813909fa149c4ee9141027a059402986ff0315014e51d8ddf14d60a4418787f30fe21fd414f879510a6014c089877b065a0a645708a0b01c22b6a196c9fd0006038454742998a8248dc44b8a2082271dcc84d885f10c23a8c41581130532056c2a1429995323d8c548411395c63d8c56e408382960cc203cc113005603cc008869b0ce61b1c07580090cae015c1f58079010609fc163821d05de0fbc8f582990c821bfc39b8875065a0dc6776837087d7044c01580f300221a6c33986c701d6002432b80f500ae090c8da81390506492c29387fb07de0ab438786ff1ed208340eb876d02ca379464a8cd5199e333463b86270c09044e01580f300221a6c33986c701d6015c0048245006a021c13f812505620bec08985910e420ff48664113805603cc34d80570ce6004436380eb05f6046432b8113043e007c0b08b110dda2aea089c93d1d4e174439485812199004602b80f30226004421b843107f20bbc16383eb0e4e086401584930d361bfc35b82ff0a761b0c1f743eb843200ac249869b0ce603fc320871681ff191c77d86ff1ed2082a008c02b0012015c07f802b0012015c1228011099a4afa008c02b01e61a6c339800900ae044c122869308620be408c86b709260042122c2c30505044e02b8009005603cc34d8317048a0bc41f582c70432198c0898055007209fc39386ff07de19ec396914f2211044e34d811309de43dc363853d098e19cc2d9925087d7091401586b7224200ac16180570506))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec79485b121be186c27e804f251e018c0c581b701aa08dc04a805d1fb2077479687cb107a4a447f889a70d76171475f8b2c812b06dc0318bfd0e2a1bf4382809520b62dda04ac17f01aa06dc35d8821252215c441f84730f9e01944988094846f2d944b98b3e8317001491c85fb1e52013c031928f1cae03844818ad5157e1aec45a81130b36062c4068ab083172ff437e913082331c54085c17f06fd013e00285b121be17ec30d84fd2472496c72b818b009e04644cb8a7f15060f84388810b14e606ec100c73520f1042e2018741021629b208cc04f000a16c486f81670bf6496c08c81d9911e450a08cc04f000a16c486f8167023223ac8a14119809e062c00285b121be059c2fd861b09fa395c18687110232019439a90530eba3e941549143170a492a085c17720f2171c805404f831617ec00285b10c3613f486f923924b6395c027899714fe2a0c1f08a8912f6116c273883f0f9e36742748a7307d205cc536404f800a17ec92d8237000a16c486f81d91cae001491c85fb0b62437c30d84fd03164a3c18683d902ce03543ba804f11ee2a4453e88270f4222d422d923502162a8c3e580ad0b3620f48d09291093a1b44237844109b221e43a686af1d6107663ba8a9e831700142d890df02ce17ec7949239149e234c8a1877514b505ce38a817f0ac20ffc3f3838082df06ec53941199c861e8408c40059a4a00120a1d0271f2504c6557805c800b0f4c00240c1a0721d9c9064005800a17ec2d7861f01633f8c10440058b5e437c00280af13e628c451b86bb01622864406928f144902c62d790df000a02bc72b8a2d118227cc2fd861f0412059c3068715030e4a3c51280b11466166c7ce9130816324dc3828ac10402158a057c063048900162fd85af0c3e082430d84fd21be395c0ec8063000a03444e689d30b46116c35d80d313721c5405780ff0e521bf43829131030502be38a845b098a3bcc0c180cf09ce20e47388f9d127100162fd85af0c3e08240ec83c30c2a018c86f81670c3613f472b80af01624a3c0028b73164e200c5a1400580d2018c098895912ba2cb45a480c10ef605d40dc8155124a20540a186e9000904c622d85a300c61aec0698927163204c459489370e0a49a42b141318372116c03485a30bea44c40c58df10dfa283c2b187290e4e1a4473140d38c0e0972058c06316ca2c8c4018389167e1cec262813116c102be2fd85af0c3e08240ec83c300c6437c30d84fd0e2a4a3c35b80af00d2034c5b98b430c1206e4399816f016205ca100cf8b0cee1c920b9c069021a0c2c7e18b0082df018c3d187a511f620ac77e847116dd034e03485a3251e1c5403185af21be1ca437e8705016211cc4d386bb22622dda058c0cf0816061c86f8e570c1a09da057c5af03b24a3c38a80631cae2cfc893872916c21bf46fe400580d23c5405780b1000a05cc0698f11186a138a0a1c16f064e3c440a187ae83b317ec2d7861f0412186c27e90df1cae07645448a8314fe265c304845b0b4601a413a820114da13140ba870d1fe6215c3d68541109909d672b8a7f00d2168c2d790df150625ec3068715030e11cc067840b04ed076672b83c304ea4a3c1ef8237061a076213ac3c30bf616bc30f82090c3613f486f8e570c1a1c540c38775153e2a444cf8aed07220c3413a881b0f4a10ac27183d5019e09de0f985e10bce0ed42b183b1070509d64158efd08e247a40c8425d82ea1c3485387ad0f62170442642458eea27fa11bc775133d08061ef8a8912f62a0c53f8a7314da182422d85a30e6605d438687691102220c3c3883d0b8107663ba8a91256a29c20ccc6891815062e0ab85f503223e6c23487ac82633d2437e8562825b0e2c0ba83d71ea5049e22d80690a123f5203bc1bb00ed04962c487131cf5048e8bf8300824316740ab81928233143475541159292018c473411395a2018c52b40ff9382018c4ca40f39342018c4c740e19596018c52840d19392018c4cc40c3946e03061c48b2c812b06dc65181d907aa427a03dc1b7157d01e6553916b15ed017602991671659016656883e71689014e466805280af05c40db85f502ae3b9c78f4053a1f22ac2027c50d241900ae0ba83d7064a391c1b783a70ade15d47f9819923963eac0688962802314544e540098012004416e80530012004402782e900560b1c088897f0436266c01a916100ae05fc0608f7c80af04444bf88c523c100ae027802b2206014e0048057047a013c01580530586016400882f70ed62c3451186570d2a16cc38a821b0e521bfc35883ee80af00ac02780530586002400882f300b2017410d91e122ee18ac31c8a230ede2c32029c00900220ba417b82c700ae08f43b5802b0cc6002410d92c5005601640278009161a198c0298a2680af00ac008800905d20b1c331821b05e6013c8f086390ede01748bb8059009e289c586404f8022002417b804f04f219d2027c00900220bcc17b8fcf00b2013c174802b00ae0a2c163869301860c5c279807900f633bc62e8a3f1bad01e600880090056124c027823905e6086c03c863b1c9501e611c821b127a3a9c77d80ff0baa3d347b4841680b300245318010809f002400882f70cea08d417b82e921ae0b1c08a83f280230164004809504ea0b7c1e3804f002200ac3588078812b025402c804f00560c445c382b71669) (q (ReplayFast.packedGroup 6 0x470c5b9849f1cce12fc22086e50d963c547d5806511561164911404fa0023ad42fe802b00c6001430683c3021a0174027925b026614b404a80d322821c1474581a3008a420c7bf85791f921d4c38381250e76104c02983a481a717dc03183c307a2034c519811300b23c8a069c5f700c6080406981b71e5e28b495e8b3e81a72b3c48580e0812b182480084fd00c62b345178b5d16ce06dc0aa81710b46116c35d80d3164a068c44a84e51e46073c2a087650af5013e02e810d1d6a0014104804f116a1c14453404f8056043402e81430786013c079818301a206dc7ab404f8056043402e81431d6a082480084fd00c600141e1804f0e2a3df45fe817f07a21a1c37e809502262d845a28059036e1ccc7ba87b90f7a3a14405882b03b606cc70c832300d646145814095816a018c0ad81cb06521ee45658b3f1d0a06dc1f388ff2261013e027815b016a018c0e58329012a1ee485f8aca82873ad41048063000a0f0c08a8acd16ba22d40db84e5115e416c3dc86fd1d0a2ff483e8b24821f31bc83e405d821a17f40158063000a0f0c92e842f2386017445a88a11206253483a811480bb17f48e1925d0c12018c002889507a2043c02e80f3030603fc4e681b70a82056c39990b91dfd017600280630bfa49748e183d1021e22540b3842f200213f42d783c3016a050c027815b03a22b3c02e8b268287183438a8f7d17fa05fc844848d21a639d464b803d09822e9c5d2833d1745043e4e58acd168225cc5b3410d80563d540a1912712f23d542d783c304560f4411b810f1f86043211bc201046e08040318329145a2cfc2ce8803226240bc591423781fe232c068422b800a018c2d78a2f09ca16741e88b41100644c48178b2482873d54893802b0bfa470c4bc8f55200213f4031822b028626244e686bb07a208dc07f4143845600ac7aa8005112a17f48e1900109fa018c0a18a3316de1aec1e88b45046f1ccc6d04143816a17f48e181671eaa400427e80630b5e0f0c10081cb0f721ef43df87b11dfa211441a886d07a2050c0e88a31164e167485341d1816a072c3df88350f7a21143dc87b10a82018c24f8e67097e110435586bb0dca3eac78a84590ada019424b85550d1e1a2c37e87530e623e2c2a881b91269050e10080b500c61c540c39089028628c45a181d11601050e24f84bf0d761b947d584590ada4ba40a1422b80563d54002889512f2018c1e189cb145e0f445a081b9100637c4592908915fd07ce0318f4f13a504b65b984b916c9043e0318b291466060c5b0838900d213e2086c0631466060c8248b03016a0e4c7c0409580c62ac411b8b22809f018c089818309ca0174594402b800a00ac2fe926712f23ad4800925d09fa14b4099812f009e2a2454c89ff14b62a4454f81710b460a141c8818b079e06545518a690f5a1c140d18f7f0bf2200453891ed0e0e08ac3858374809f00ac800852d24ce17f492e80050eea2a0453f897b1506416441c8e7104ee431c893885680570f0c04a899f15120c340158f5514b6013c53883d100ee29f2027c09511ee00ac45a8aa31eaa296c544899f200209142d78f7d17fa1c540bf86870dfa1bfc1e8804f1522262c032806b035e16f4534404f82fe1c547be85af0c1a14a4844847b21a62a7c5348c9711e203541c78fd105e62ea2015c0951512267c1868eb5200209141e189ff04120434538802b153e14a4548812d14fa1ea4027402b812a2a244ff83c3048a3ad4104810d14e20e2c4cf830d200213f41e88a7d07be10ac40b881b1002202c3d88efd005504364ff899f061a400427e85af0c1a1c540c38391050a0a440c887ad0f663bf43d8882d0f4e206c087810d085602b406783d503e617842f38fc30b2e1d7453484591f1a0a6454885a31f590a662d7860d0e2a165c22c88f711f2400427e8529239a434c23b8a9f103a3eac35886d117e50a464ff8aed00ce4224534428582a23a2c8f44095a00213f475a82450b5e0f0c3ba899711c2025445a844510ae15042f983d114e60f6439981bb0f562a0c2948a7f050a29b41928d1e850b3df45fe871502fe1a1c37e86ff1316019403581af0b7a298204ac775132e3ad4800824513e608241e88a730e6609dc1428a6d07be1c340ba8e49100e20143da88811e221da404a8a7e850b09dc4f990010b5e1c541488a7f00d20a12148c1870e2a13f42d7860d0a5202548448a8314c2127c033839303221eb43d883f509c2033c22c859708160da2142d1270e5a22b442b427782a23a2c6f24275a0e239a4393418b8b46062a12ec18d00ce2612122c00515021dd454c4237836e3cba100c54d00c637920eec45b1111062e2f98159088639fc6de40958a5225ea02ec1b710d5013e9688aa2800b17ec002925b247216c486f8167009e018c02e80951142450a04ac05d009e018c00285b121be059c91c8095129a450a04ac05d009e1c4404a81b70402017400285b1009e018c86f81672472395c4a29142812b01740278063000a16c486f81670bf63ca491c8903228501760278063000a16c486f85fb1e5248e492d8e5707864a3c02e80d101e627344e988a101fe06dc35d8733077626e45fe86fd116a416c0c1405da51e013c03180050b62437c91c8e57078601745b98b4316be25340dc88b516de02543e08b26812b2ff437e905a80bb0f0c72b80052472) (ReplayFast.packedGroup 6 0x15142d486010e0a45047458cd30aca03a21e3c3d3027a24ac2a285a90c021c148a08e8b19a603a63ab8457221e47c40228e4b0bb61adc841814501d10eee3f187b2876b0c2c4c943b38616261a1d8c30b131d0e9e185899e87231dcc28a8a98850b27f43b989fe832b426c2ce88611dfa06543b98284870729a43b98a668703131c5984375a2221e14887436f8f023a3419681ae86d3341419f8d06865f0f24960432d80263662061c31b01850ca67b4925708ad030e061813d0c2a056c28b832d03e21bdc1e9800907920ca42db8f690e4e1c4c22b834121661adc3588219127604fa196c13d02b6030c19486150016030c07a816504160f4c90a43298dfa4b1a18cc78117f9030e18d80c2840f17847d740c3a12a030c0cd924900161dcc5648a2b03ef04f44af83d507a63c4a058c3571959002e05887a9001502c60058f4b001602c43b981f700c62ddc290873b02b6410c37e83d11a56145c5b6400b801607dc3b980631fc62d22058c0b10ee607dc03182071e9634bc4e9420781621dcc00581f700c627047678b48810301ac23a400b9fc6018c04081f70015020610392890101081e05880810b56151430a81f7073205ec30985f100c618047458705228205440ae8bfd08760f241989231001208e41038eff21863a8c42f885916ca112c0749276840f0c5c31185e7040e1d4a040cfe3010206e40fb87770792427445740819fc618540fb80b101020c5a103c3170e9a0b1435a86b101ce4bbc43840118a4200420d6c20705a102062db81f502f6411c0d6808105e636440de862285e7008421d8cbe83ef0fe405881f707a610ca102c3c9001106ce161899081d31c4c7da40b18366185405880e904220ca4196820505e6148418c432d83661854058806301d208442f88989040a289413b92891dfe427451943298366185405880e910750c6603180ff086a26e20d9c1b30b421854058806301d217c418c831715be48c218cc1b30c2a02c407482111d8e0c6418b431da1122c3218cc0630ee614845dd8b488367018c0d980e9a16249c407481f10b4202c42f8831d22522b7c2f8877306310c9e2908fba863b066c21a8773137d07be1fc843083371dcc4e340e981d202c48588773131a48ec09e8517120e2902074d0b101861dcc51540c38c2a0f241e98008816302c406180e70811030e058928903de02c439a8c4303360bcc031850b01d2145421a80c323a62c9a0cdc0b11e96018c0f780b10e6a310c0cd831d0c4228c20cdc06303de02c446188c103350c760318a19144a0c941e487350be2379451981650b32414435c831d145a4a1c1938a2e863b286493e86fd0ffa0e1c18e8e98864f286451283250d6e158c37e92170ffa338c1c386e514220c7c668431d8d2628420f7c1ef01610bce2d080631e1e2eec4308423163102c666280630c2a0bcc2d0877301623c3c5dd886116923bf47a3831c81631dcc28a80b0863b018c8538b2c861314ac18442f3998a0bca18ccf3b16410c1e3b98b6c85ff242c51642f380c606ca158ce6108a10aa607a885a85330d3c59c4291804e19c212ec5d909d5091603191ec822304444bf42398e6e21d211bc3c50d7908ae2d183ce833f00dc0cf42018b1e3f7a0f9c7131ecd0776349849883b31dd455241d182fe44e20e5c77315a906ce3b98a3681d303a428d8b3e834717447e040b196da146c28580b116c903a62858515168603a45a0414391ea018c4ab41259656018c537411394b6018c56a410d95a6018c52c40b181d22dca04acf0913ed01de82b820e80bb08e4143400587a60012015c68909fd001602e802b000a0f0c2fe9001016225e4933925d0a5a4a2476c83d500c6225403b902d01a63c8c04a8a3281a7018c5008113159e12e4070407780c628bc566807709c902c602e860d0bfa00ac39a83c3000a02c47aa83d1255e414403180d30d8a450c4a6890320ea2282069c063129604548a140b181623ad2061c89500c628bc59284e5168216748538e771e7502560db8063040201dc0e78a1921261ee203bc8ed25950176015909500ee00ac39a80050bfa496c92e905120021ae4296805d150209dc53f8a83250e4a2442b405d80ee400429684fd00561cd482886b90bfa497492d8005251202544fb89f513f627e422190590b3617cc02e4095800a01dc2fe925b24ba25e4015873520a21ae4800852d2512030c76c83d501a6043404a8a9b14f22a344199180812b441404a410d94ee441427240d3a56e00aa061ca5313d6038452a92a30225017602e88390d5639c480e8752812b062c53a407787a600ac39a860d0bfa0f447f192af03b200ac39a83d107863f8c30685fd255e025403b88e1228501de30685fd0e6a4abc8a188d311ba0c3403b409580560f447f187350c1a17f4957902d11b2450a02ec4430be60772015c3d30055014e42385c70975013e12e898500d627d2015c005078600ac03185fd2002013c5b685f700a62b5402e853524b614b45b28a3716e6168c25c8b771d16068c0a880c30a3901760158063009e014c56a81b712b600145b68eb50bfa0f0c4e98209016a41d445a8b7316ee470c8408b6480a700140158063009e2db480084fd07863d544bc8a3713a609dc0f987b90f7a1efc3d8882b1dfa20d40298b6500d20ca42388b7680a7018c4e980b50bee400427e85fd0b5e))) (q (q (ReplayFast.packedGroup 6 0x58c0028219043e0d0404a819702da0664917817711c2058c37e87051d6a2544101815b10f622842cd9117128a395c4a44199812a238400f800d02c223044af8e8b12a1065e3ba8193812a064a0b6c09502da064e4ad806311ed05b6007821d043e058c00283d507720254321863f003e003400d863302da24d41f2823f124d05b610e821f000a0f541dc806307b623720b3c19b1675058e04a814a82bf174c26940a9801e087405441438f02469c37c875a8043003c22b84930bfa16bc935401d8bfa470a007d2f311660254179800f1186018c45c401782b2057a007c63d0c82191431c863107de025400b800f02aa238c1798eb5041223244a740179126018c452400f812a0bcc0b3843b001e008431c8631002e0074047816d11c6235c1ca806703223bf443081430afe47240b188e50d2a06620a1c1430bda0c9a0b6c017001e0bcc00e808f012a18f432086450c7218c4031891b00ce065a00ec09505e6059c307800f0a8e10f400b801d00ca02442d98693034a13f429481430bda168430b88611dfa064c0b681750b2e1c5446d80631251007604a863d0c82191431c8631003a018c66e819787de025417981670876003c010857f2392058c4a38c070a3e46442928c08803b025417981670876003c010801d002e238c1908211041215fc2d791c925ee058c47788e511b601a428f838b02ea30240cb852511d10c8617981670876003c010801d002e0c842bf85af0c3a47240b188ef11d23f844724321812a238c3bc814285e70bcc75a92f285e70dcc04a820f06a20dc40028167200214a41c1843b2282059c3078f61001e1904010833505e60c8403183a7036e2412190c3210e310e9e03188a51296254c2b58946870718c40b390010a52003c31c80170622024c34a82f316110dc60b3843b087e13521a8c5b702ce003c00e80cd012a0dc41a883738c8207e49784371801e00742db80cd02ce18749794351a1be083a190c8e3061a224a18dc73525b50c4e0ba90a883a30ffc38f8f1680ef05fc03b8ecc832b1c740e840c3832a018c06142a996d6018c54b428580c62a4a102c6010e123784226866a83f71b2c3688e3283ef36c41248c7083770f245a3419594c20f1452f40c387922bda058c9610dd21b643728e38813302c465a40958636026486081fb032a030c04a83d30376026492483d3012a030c18d8409032a0264924912703ed06ee1028ac6832b030c04a83d301320c8418d80092492430421881fb14f627f41ea8a59037646043e38e71078e16740ac87cd06a6155c48a8441152e0324074c6b7017a43ea061d2d30131025604a80c30552449a04ac7730c2a0f4c15483c700120264190843107aa43040fd80951e6642d41f6828506e229f204ac2a9078e0f4c074816501320c8421883d5218207ec0ca809502b218541e9800901320c8421883d5218207ec1a8837114b63c641898a530b66143c528435182b202641e9832114fa3c6418985b306a10dc60ac81bb1dee0d4c822435194ee143c53a43139eca0fdc37e87190dda487204ac61513d60a144f789f11e3205dc0dd8095125d065615483c7013243040fd8615120e0fc454c83ed050a29c428a817107120652154d24901310a6638a817f0fce39145fe42299ce23a8c93f84af084d07be28886891d81037e06f81670a5613ca04cc31301320f4c0f7420b855226a44b489da83e31a34909419ba2960a641a8833b198502660cd85af0b4e0f4c0748165027a425418981f1063610c41fb83d5013217d411c85af02b61c6436c82291586082c00b801d0042003c1b8895f07f223f4861890086e322fc46887c1117908a667b8ce5067633b204cc3d306260c6c0f890950336169c074813d0b5e0fdc11c80e902ca1c6411483f3041622e447c88d511b6237c2ce8098841717f41b98703041508a61c186fd0e4e0dc41b990b3001e08a21c1c38313da293452e8e4114d10e0e1d983b1074e39041da43738b5e17f43938f4d0eae339c859842284171144210840283370f4c18984370862066c382845708561adc210419b87a6425418d8373033607c41898437041610c41ea8009027a030c37b82390792056c4a08b1f158e105c0bb86fd0e06445c43d8b510b3611441f58b4c86e70f4c1898437041610c418d81f1212a0fb41b98705085608641b84373862607c418d83d308620f5437b837307f604f21b9c23925e229ec53788f3154a1ccc386832502ee40f43e487cf100a221c1b98769070e1b6436886cb0706371c6e486b120950fee37b823925e2105c38186fd086a16dc00483fb07060fcc22884210a423e2c72584030c8e410c2e8829b0d520d441a286bf0a7637d2228c6030d6e45a420143fb8dee105c37e8521208605441858718833700241fd83c9033510d61fd8773133d0fb61f68a5a8867311c1a18c1c87f32b241fc8abc885f18048dd442b88ae1adc7a683fd0e4e082c2db8f6906521644007816705e6433495f81ae8847177c2ed90d11f15108600d800d019a16ea20bc3292176339a206c179228910264fe82051451100e7c5911487f7267410289c487eb03541fa43f987922ec21fbc333242e2fea1b8c37106810fce346921a834b10f421d849080fb01f40d243ed8ee629621f5c7130b6648421f0c5df1f1619f455443d78d62392c77d9228879f1ccc386883681d3) (ReplayFast.packedGroup 6 0x24635a80150476001404a83d1087e024410880eb024a03be0778063146a200c5bc40ef800a076454340eb8d6a005411d80050d621d3415782bb012a102c20c91bf02460c0417d85e50cfe3bc434a872681231ad400a823b0d620f443a5874d0c260b14002809502f60f8c075853f0a7616d422e8091024a0e8c1038fb68123001421f8015086a0242075c74b058a00543a683e30d6a08ec04a83d1000a10fc00882bb01d6159c0778eed024a0c9404540eb802a1d3435a823b000a02541e8843f01222ff40924091800a10ec0028a8716ea1f045bc408b994a322c6e280f9062d02163a8874b0e9a3fac64b85e9020a2f5c1a58be6802303ac09d80110116001435b80908023022c04284fd000a004472d80f12406082a008c0eb00220f3c0458085078e41b429089a481d7145400880630116146422c4011812a0014042808b01ca00440b140e58a2a24ca008c0e5089a41b400840e596d641b4226408b811604ec0458085000a025425580eb00c60f3c281851101ca039c54e91bd151d039627e8005082a039456d40eb8116001404a80eb0a222d8a075c08b010a13f400280950a0603945b8408b810a13f400a80950d6e045c28a851b050a11b407584871515021604a808b010a0ecc35b839108db018c18343c78a42146c4d143b3810a04ee00280950d6e0aa2042c3c70d86022c27e82c50576005400280950a2a1464288831706361c3c075843b0a9204ec09c8b63011202142538ebd076608321e3c08b0d6e001404a82850552140c21d8b70850b14542858285078d11a61e78a86889b11345b8850d13a11136290850b1399105620a850308990f1e28a850b16cd094e002819b079e0014129844d0a0e2b6a129c51b0a162b5a045c6c5002a1ad411d83c705f213f416282bb000a025435b8253012204e4044808a88b7018c187444d800a2b9c1e78b70882b00145708b6b079f1de420a8005079e0494816844c88b300144ce437fa41e0dfa1e7c77908b20e14031800507862a941e783d114f511663bc871100c60054002928915420f4453d910506e23da44fe445180c627fa226c77500c60014552443f968e018c53d443d80161de4574443b80c607620ddc063001606ec00444378c6a128c1b9443587a62b02218c71504720dfc11e82f286330c6477641dd811a1a4c43381dd0e4e148c397442f800a0082215cf7d17fa0fac32c84238dfe0fda210c7370e8e100a204c3d30e510f5e5d085a5000a3a2c382914119a6102422b8045098e0f5c8414417830e4732204c0051a9a1c246124407893a178c7bc42998b6e05fc766904f0531100e35a83d685333cd414c41158bd21a7c2544099822a02620e8c7490bd1003e00781d087f7003c21143f9801e10ba1fbc00f08050f5e00783d687c3003c1f043f1801e3d12194c00f06510fbe00784f487db003c59943e7801e207209fc00f027d0f960078aa88657003c19542a1801e0a8211dc00f047503be00780ee87c7003c4384117801e045a1edc00f21c90f4e0078efa8403003c10043c7801e1dba0dac00f03690ed600791868767003c7e343b1801e49aa1d3c00f10310a76007829c8747003c8d240e3801e038a1c6c00f11150e2e007918a8707003c8254373801e40120e2c00f03890dc6007926c86db003c7c54369801e3a9a1a8c00f1e490cd60078872864f003c3a24321801e393a18dc00f1c950bce00786468047003c01141b18afa162c0d8423f959a018c52941a588d61a520cdc38d16c6141c5b841998bde06bc0bc817f2289026604c819906aa343a0cccd3306c2341a0cac1950ec20da20caccb3196a0cf46564099813233020b6c16d14c20e1c536416d871e0e1452e4163a41633bc4e84155992e244208acc6b1ed20592087c46d0fb504165e48bcb0bd102464f180910a1614344f0409193c6277c2908b8c803700147724015812a006c00a8091020a240a048c01b012a238400d809502aa249c0bb810f126a045400a83c901224b040ad8950821f006c04a8155124e005410c821f11c2002c4818177012225442cc815b021e256c76c83d5258226cc43d410f91c2056c005890325f24a3c4a4409182c6025400d88e1002a002c4818155124e086410f870525120244087895a82c7025400d88e1002a002c4818155124e185400f800d0436087c0b08277041a0664659836d195d055604a801b002a185410c801f001a087c91688c10b4223840b08277001617c4481820d1a4e32cc65683c3067a147208ac3d507ce3b644ad410580162382048c56702a2150c1e1834080371de400ac0950296003400f801b02c2001410c821f002a018c6f688b68037005403180050122065446c85fd002a0e140488219003e003410f831b02d2452a00ac091012a2554002801b11c2041400a89030bfa045449a8155032a249a0aac3c9036e0f8c7de87c71d460c6c4578950822b001420391e6820b02540028219003e003410f81611a4e0054104401b812a255400d809512aa001410e821f24ce066408283d5077224d2082c09511c20f2410e801f001a087c460816107460662048c095032e058c0b6801b9206005604a801f001a3ad40fc816111c2001410c800d043e00540fe81f9114223040aa801b1cae25140488069020a2ffc1a18c0080370864006801b043e045406680b518f631f41a18c7e82db)) (q (ReplayFast.packedGroup 6 0x7660ec8d8683cf0b5c16741d99aa6095c61041d1803a274a0acc15902d5071e00e89d300c6267a0e2c25504d6305a0b3c167229506460c881c5176a0d6c5e241c5868a0d0c5d7413f837e1cd400a85af0e221cb439590510e361a6c09f40d381a608fa0dfc00512e900ae09e8a11145e28b40158a3083232f545e38349177103fe07f801d212a263207fc98900c6261a079c0550045007604a801d0ebe0c5a00ec0950eea22841eb8183032226244cb80ff0dfa00744dc80f31392166c8988173138103ce2fe80050855007607f86fd012a17f43ba819113123ca4079899711420f5c0c1900109fa05dc83e83e90f9621ec41e856d0b36034400e8e57139a20944e540ff812a1dd40c88989132e22841eb818300362ff439d89b90f8203fa0c8c0950eea22841eb81830b5e00140c6859d037e265c0b2819101fe200c89889b90dfa1c540c3801b08ae1c9439583fa832316bc4cb81590bfa001439d81c100361d6437e87031272212c3ff8755030226e47798401077a1a741df8323022e0b5c1f9818d135a0e4c0c883650122096c5d980aa837f063404a8c8081db0e4c07641b3812a228c0318890827b04f4519806313f506be1358c1a8353385412a8da88333033c7db4195a18e3fa425e41858c5a10da040c51f010106062ce8312829b1acc102413b857e06ca091c0151169045e10f86f505e5045613f84648217479c1504105870a08da076c5070455038e1b6875881bb172c7bb40a7849630ba027c0f50122018c0274091917624b2046c487065a13c2045c22505a1021e0e283c080fb27440058996807b319c8b14019836e018c1e1907d0f8e3a8c79688af1ef600640a8809507a23a2c5a24019800a0f0c04a854307a210fa003c5b7000e001404a817f00320f4437f87050e921c0c01e820f062a025400280070b6e05fc00c83d10dfe1c143a48703007a083c7be8715002201f464b8319035e01dc0cc913f0cee029a03ec17f0e2a0044085837d05ce0bd416581291bce381c6e98d63067a372a01ec17f0e2a004400a8ecd234e16fc085837d05ce10c417a82db244a0b2c14c8e3a8033130452181ae800f021c003803d00323df48a28e3f1d6d00f604a8007010e00443828165062201f200cc007010e004404a80190566199c01e8583106200541e887050e9e428c100914e807b1d0c01e407d81da379465d8cbd0dc232c201ec70501da379465d86e91961006604380190e0a037200cc087032a001c00a8005012a16dc03e808d1866022c686853f0a7a006430784a1007a0fc4265814703a102366f1808d02f21edc8624019810e065400283a91ac1001e1888723010e004404a801901220414008801502ca37ac00383af0292157c0c2802281231c8439180911c7e0c640bf906f04f20dfa048c7231daa3ab42064019810e025408a80190352415429880908033021c08a8693075200648a0812280330454071868d0e421c8c3488087002a02541e887050e9e1d2409f90a3022e481c00c4123844a14c40b4814511090456349811502ca0ea48a041178c221a948284115812a021c00881059d1603b46f280ef997a1b9465840ed800a018c1e7877914b1038e39080870b9e15142eb85dd0bbe0f4479e80e302ca2f0c5e0833f1759038e2eb85870b163b540cf888481bb05940ca4087812a0014107820d0b6e021c20f83d102fe1c5418c9184814f0014106817f041e165c2e685d90c1e094c05381292141029e5e986e517c9021e04a8005041e0c7c1068087002a07c41e883710e0a1d3c3a48369082604c414d80dd014e428c61840a7812a0014107831f041a021c2db80110b2a05e439680e3038e0b2c053847881bb004418f810501de0a6c04385b701ba1a940bc80ed01c60b2a082cbe10dca2f3a06ec0ef0d4a0e940ff82fd0e420372077cbe30dca2f42076c3a504e60bf2071c31f002a0afc84780e281cf16ac3c58e9b1a3502ae3098416813309646224091800a083c0ca408b800a058c1e783c70219021646380ab04c6356a008c6b70021020e17c9084803304c42098d2880230054008874d010602141608005012a006438a8bfd041a0262041c6b5037e045a00cc6b10d6a0f443a682af05820aec00a80950262104c11c83d30636020c00c808b0e4a16a42db8164811719cc33c82fc8107020c6c6834d1ad1020e1b083491c1500666708cc9069633fa008c08500220b0415d8015012a0f4464b80830122485c1988eed066600640a686f90ea2022c098841301ce335c5de8cfb0db23fac12e8cfc81cf350c1b08d0a8123020c16080150e9a0e8c04c4083810a024404140ab84d2231a048c005012a1d345fe820c81070f4464b8085055e0aec00a8005012a0cc477683330106004c00c814d0c5e18dc31d86f90ea2083c106808b08261b4c2db824107ce0bec17e91590155022e30881170d8a0452042c6b5002a08ec0428095087902163098011055e0b0415d8015000a02543a683d10d6a1ac411d808b01ce03c4076853b095202140f181e9037a079c04880ef066e18dc36382fd046a1cfc6af8de906ae373a077c3a30d6a312c1f74091800a10fc09283311fa5022e35a80150476001404a83d1087e1ac43a5874d00220b1415d8091222606040928331064a03ac0bd83e303d6022c2f0853f0a7616d41e98fae81d7001409280ef087d) (ReplayFast.packedGroup 6 0x39c402c8bfd246240f47de8b4907aa10b202cc6fd02b6435202bc06300ae1bf402c85990ee644c49478b4880b3008402b802b03ae018c5bc8a3500b22cac05ac0150b6e3df4381817f07f6001c87d4059a17e056c37e85f5036e1ee4420855908823d7407483c300b1015e010802b00c602b41e1805716f228d45fe812500b306dc4ec405782b60f0c301802b0bea018c2a185990ee61ef47518a37108a217c2db8f770c2e1104290850b0a3607445b985eb16c900ae2a681b703ae0084031818d02ae0834015804900b202b41e1918d00ae48dc0b2838907260d5c1ea8b0d195a1c9c1398fb924622602056c6b708ad01660eb818d041a05c40ab85f5036e018c37e89391d963f14420884b03a2019474287c31fda438c93f80cf015a04dc27e9043251e46da029c3eb0b661c9c394868f0e1e06d2024c02100c60c1c154402b8b3a055c0db802b0f8e1f247518e711dfa210c49c83531ebd00ae0ab81b70c16018c87183d500563a8c73882291086431c49c8731073e1d8c1e186fd1692256c5b2875708ae16cc79c8bfb080500ae255859d02ae06342fa854d0042018c42f802b04ea49cc0eb820d1306059465c402b82e21ebc090885f21c60084031802b03a24964033831d130100ae0c687af002a05c4090806510be3fb406790e303ae0084106802b09fa3c3c8db832b130100ae2d98137015a06dc2ce815724fe21bc3de8441108a3b0c49c85911f3900860ec80630bfa07fc015925b03a200840ad806316ee018c5b08f5515a200542d780690e0601243e587a700a62d1494784e506c603b458140538f8e3a8c0db80630792233c7ba849b16dd01262fe80690dfe001400a870307ee18d40318f5515a2496c2d7907d165205fc0b980ed06de10c2010c0630bfa00ac92d81d11eaa07fc80084fd03b216bc002860d0092014c0108ad116ee139486f8b6f01aa1aec7ee883f0f9e4a3c02c84e880433d5403185f50b36008439d801b0dfa15544208e85251e2db4566907d02e62c92010c59b0bea005400280b50f7a21140108554816b17d47aa8063016a3bfc55f40b58b3617d400a900109fa17f42d78005036e07340e780ad00d21bf437f87030aaa0fdc42088471d0a20b405a83f3018502d6344806b01023864220907b01d22432034c015085d014e30680050b5e07642fe900103fe00ac7aa806324b6074402484fd16ca2d845ae80e10bea437c5af80c10f723bfc9478b3e809313f4031804916ca2d8407081b706f61ee4742907d16462ff40b986fd084a44f41ea8571222d012605a85f7002a018c0248ad116ee06dc1bd87b90f7e3a143d3883520fa0d8c2038b29160605fc5fe87151efa48f490383f30dfe1c0c1c1836d02a9012605a85f710c6431c2218052805707fc2fe81d900c6080402481d1005602d4034813d145a218c0ca81b90d564994512406980923ad41048005024e00ac031804903a207641008165002a07fc002806916c22cfc2ce913100431bf40104069816a12ac031806900f22d141e485ac80573ad4024820900c6074401581d9040205940ff85af000a02f45198b7709ca2d8403485a321be4a3c5b78b451ba21aec401847303322ca205eceb50412001403180bd16ca2d74516928f0b3a2cfc40180d316463f0c02740bd802a16bc00280630b3602f451b8a2f21be28c435d928f144a0f24406913119ee286437e871500360fb439240bd8b363ad410485af000a018c03480bd21be034c5a081278e761012069c5f503720f248988f9b06ae331a05ed0010b36001403185390d6e4a3c22b86fd2262269c5a186b7000a005487d873907b61c4c22b870300d23ad410485af024e110407480c5019602f41f08fc3166e303203cc0b50a261b940ca404983b200ac00290011d6a04a40ff852d0b5e14140fe80d3112a018c0248a3316ee245c8eb8b44809307642d7850503fe40042968eb503fa034c002802b025204cc16382010276018c02482ff146101260ec85af0a0a07fc800852d1d6a07f40698005005604a409982c702ca080409d91a9025e0124168801500c604b44af859d0d6a06dc305800500c60fa43b182290f5e3d7c1c980ed02ce01e414e8af0827722540318b6d145e245c14b8b40805707640ff8e8f044208040b28eb520020014031802b03a2053c09d8eaf009e2fa405a80e916ba28bc57f890f02d60e4c34483bb04d908060318276829f005410040bd802a17f42d7800521f61adc94785df0e720db405e910107a603140a783e508ce0fc2015c0150056080611380ed8bfa16bc00283f308460082015d0010a5a16bc2828eb503fa034c00a85fd000a018c01086fd0dfe1c0c01583f702e21c4c396868701da2c0c51e8afe81db018c07683931edd03b65b780ed16c107fe2fe800504021a3c3458015084607fa100c3eb0bfa16bc00280150e5a1c9c387870307ed07fe2d780050036108422b41d9802a0f5a0c1cc610d96318a0bace571f3214945d0905c814f029c0ec40ff83a21cd44dc813f1db227441ea9289030616644cb80ff02b626840db8177113e076c43d83c321fe1bf469589ca81ff074409f807c81a312b421340918dfa05d475d406d8dfa2452027c04f012203fc068806300da26120f8c715149107ae12b8d4a83d307a46cb8249187907a6131824b184d029e0538daf04923192053c263014d)))) (q (q (q (ReplayFast.packedGroup 6 0x14075800501da03be55b8dda81db001408d40eb823a34f2073c2651c29039600280951c4e12cc0028e15049a10a457f40e1800a2e8400440c1800a34f2055c005049e286a042c005012a13b203dc00b0e6a414438186ff002a15a203cc0050011014e00283da8023115c002c00501a6025476c84111db20f540558011000a08340428e8b00a61de405580c104ee03ba029c005078601ec0868053246e001403c8b74818302540028b850015021605580c080ef01dc0704059810a0162071c3110515038689b80e1224a3072070c2631139030606085c902c9037e01a80a101e50376175840e81a7025400540d1800a07c485980ec819f0fcc1b440c7800a17f407140c181561d0a056c62f0c6e1a52055c095015a00541b880aa817b2a2453683e9149d02b62db8f65012a02ae002800a811719641c540898dbe01f63758dda80f70014234810c80f30f3c5754053800a014a03bd13704c2071202ccc5520c6307202bc057037201ea02bc16f149d014e51a83cf14150126018864f096e3a4a015c0c70115006636586d11b1d002e3b6800b0ee6001c544400f8026152c0a291ae80172a1c003c00b0042003c003810d003200443a384050375008e2db83f28033002c0108007021a008c01080630016003c3828b750dfa006451a893910961f0c2fa83d11e762d1a00cc00b0042018c007870516ea1c0c37f8b790c12001c086814b0b6e05ec00c8f7d07f600ac3a783d1168e06e4399840b078617d42a086131fa23cf42a988ae805706ec614875908024b9c0854019800e0084005810d00c6003c5bc80190047049c0dd4019824a05ec031870516ea056c2fa85410dfe1bf4304814b07a22d1c19981b90e663dec192880d101e204435c86d90da21b2c35d884510a237247068bd916e2156424e82b9062a1c8475e84411ac200aa007c0210016052c0318b79000e043400c800f17fa0494011845707a22d1c192880d0d721b6436586bb16e2068c015c0f120ca13dc27d81f503c20ed418a8461075a3722011c14b00220ca2007c02100c6002c003810d001e00440118127168d008e00883990375003e01080630016001c086814b0032008c5ba802b146a16740ab80490bee003c5bc860908ae0f440b28b4703721ccc0298057130609d468040538a8212dc25880dc804715142d491410c023a2c3d48023008a114c029801101d61d4c055836c80a7115c21087568057018c0058021146a0064024800f02962de4003810d0a9a055c01585b300a6015c35886b50811015e2d9861308ae0f440b280eb177e340c38a818721a61c92029c1570a8217dc30480630d56115c1e183d1168e06e439981d30f721ef4427884501a100ae031800b004228d40ab854d00320124003810d16c6260c0ca81ef00f21b9436e8b0d00fa0c7c0b28cdb1cd2336200cc0ad0042018c0058b79000e043494785630bce006420c80ea8033158c39b85e300c64a3c5a38011029616dc5fe817b024a0ccc40683250db21b443658e0d1b920fec15c865b10f1003e03180210016003c00c819b23a6058a00cc14b00a5003e00380210016043403180490a2203942818b6316e23bc42e885e307fa00443a9400b800e018c00581ca800f018c003800f0be21ddc3b985a90e0a45043008e8b12b6054400c8a370b4200ac30b851b0a2a2d9422480488057217c7518543078635341d84019800e003c3bb8e8b02a21804382877303ae018c1e5923102ee1cf4098832f1691003e003802100c62de45ba87050c02003c5b886bb00320f2c092880d0e7a2d1a00cc0630042001c8938b74801f0084031800716ea450474580450c021c142d485450296183c00780190046114c250910f0af205140c2837308c610d2011c601228216a43838d4d1d061c5439d80ea8033018c010800f146a001c5ba86010e0a16a40a58449009200641ea91b70e760f441ba40198bee3a2c0a887050b5221dc1e1845719a6100a007c60f0042018c0038b7522823a2c022815102960f2c0ae8981024a05dc007844908961174024911703a2129c06f802302fa1afc21a400f8042018c0038b75079604943828b79001e0064056400f8c02450438280e70cb61c9a003c02100c600ac02b804900b22de451a80bd0dfa1c0c0ad800f16e201dc5b190c710823a14003907d0249001e03181d7000e00241e48173168d01de307815b0a9a075c22e808902fe1c5403b8ebd21b2067c0d88309041d02260318b790bea2604092817720fa445c3e381d11ce202242ac84410611003e02c802100c602f40ad86fd005628d45bc80570092075c48586bb0a062d8c00780c10249003e0108703029605fc0318007001210ac1e485d5001e2d1a060c17707d241f443d87cb0ada21fa05ec0630056008402c8a3516f2015c0248bfd024a02f42b680c116e21aec2818fab107e1f3c83e40c180c600ac0108059146a02f42cd8b6300ae01245fe812502ee26042fa8b7902b6445c0e880890e1a06dc0ee907d06122c343e387c908820e1c7518e71100a43f42ac40bd80c6008402c8b79005628d45fe812521da008402b804900b2018c0158a3516f22ff4092870d02ee26042fa815b0aaa431c7bb911716c611040e8808906122dc435d880d168e0f440048353068e3c0483e405980ae012401581b700c614542cc8773213628dc42e885f1d0a) (ReplayFast.packedGroup 6 0x36ec15a8005004e38bc01b8e1d0066012e1728caa806f001401382e31c5d00ce0028d811c2a091c1b58d7b1aae0d5448483990f0233d2014c005004e0b7c7174027800a00dc7138027005201bc648804d0066041c6ed82a3012e0b846dd8e151c3a1a6404e829305ba1fac6d4829f22c900ce00280290066318404a8027005602e413d80a48067001401b8e27009636a4039800500520a8c0198dba80970014026804b05ba376a025c005009a01bc182804a809b00140378c91006e389c01380290d7200ac655809b09be03ec0788da900e2318402692611b760a8c039c6db1bb501c610c803904e20232037c00500520ad403e4037800a00dc03e404b85d20b3201bc029054600140148dbb006e09ec1378c61006636a201bc0050182009c01580090c32012c6308037003a463c4db404b800a00a415a8c91013a1a64013804b1b5219bc3c4916319561fac170829f1c3a01bc117404b800a00a435c802b0d4e133a01bc00500520ad4648803301ee36a416e8caa806700140138029056a258c04e8c90804f00140148037048600ac0138039006632ac10c80c100e601c40258051011e36a40d082db066901c60028033195600a41218037004e0ad4648807101f6389c06082a31b762fc43f6879f013601cc0eb80db09ba01fc0fc86d100ea38aa03fc005012a00e410c802b042214ec29e81a1022a01fc19a8e2b05b606a2039c027018200ac04a820f041216c40d08005005208645ee8bdf03e61b8c0424071800a03040158037004e02540198cab00520a8c6dd8bf10fda1e7c15a8c910136086435c8bdd17be01c406b81d7041e08242d881a116ae38ac32e90d1010901c60028033195600a401b82430056009c04a82a31b7603045f887ed0f320ad4648809b00721ae45ee8bdf00960004028808f016e36a40d081a700c60b6c8d7919903a1009e00280370052009c1518dba804f00140148037006632ac15a809518c2324401380f7009a00ac04f8bf124c21fac3f684dd09be1e3c3cc879f1c4e02ec06b84ab03ae14e42358071031a02b201bc0051bb600a401b8c611c2a099c2988e2a806f00140738dda80670014014803318c200dc0398ddb01560b32039c0050066318416e80ea806f001401b82b51bb500de00280e680670014014824300660ad46ed8073006e38aa039c00500e500de8738028806700a4019803705ba00146488029006600dc121802b054636ec04e8e270072467c02a809308d62f745ef91630fd6208c0d48e2b0912388c01884b30872194469e8e310342282201bc005192200ac121803900aa024c6ed82cd05d236a41288e2b0912388c26d80e4806700140158243005200e402a8093091a38ac01980731bb500ce16e80050052090c01580550072024c24681a91c5500a60028d81006600dc01480e118c2015407681e705a103b6002824313aa12d471540e1800a096c12480e08053001401b80331b0200a46ed82c905a203b46d4866f05da387449f8e2304461f443bf8dfb1c2903b6002802900660ba41644097800a19bc04b4029800a36040768c61006e00cc16e82d71b520b3c8ab87dd0fa600a2076c0050066015401b80ed1c560a044ea81e681db001435c8b5681c3376c04bc2dd1b5100de0028033012e318470a800500aa36044848355002a33d401b81490152037c1674097800a00cc6c080971bb60b746d48e150cde038432a86531c4638c448483550fbe33d2070c00504660dac55a40a5814a26b204bc005012d00ce01980b9800a01f2014c0050052088c71588491c45025e36d8e268067001404b8cab1b0200ac05c8c61006a0a946dd8bf10fd61f5414f86d71c4e03846d48a03228e38ac2428e150c96388c13080331c7903860028b5322b902e600280971956360400282a51b76027c5f887eb0fda1f543cf80291c5602e41118e231092389c26f8a06817300140794097800a32ac6c08c9105a20b3c05c809718c20254002804d01ee026c01582d31b5209248ae87e10f221e7c4a180d7031a075c056c2091a79025e00282d101c20b3c015848d0502025c19680ad052e21f419c89091c29038635c8005099d036623583a88173001435c80b90b71023604689b0817300140768c61005632ac6488e2701f606cc26f821d005e026c10986b905020b4c6d4805101b21e743cd88230f061e540708e2309b612cc4ef8447017202340a9803719e90386070913e81db00146558e27192203ec04d80051c4e03cc0028cab01da0b4c6d440f384be3852078c05112cd03b6028897080570c5401540eb8d0a36a2015c005005638bc03ec6d91bb501ce1338e14805700148b4802b1b5219fc039807d0cba021600280c7001101f60028e2b005636a406082eb059a04a403e8e2680e70014015889b1b5100ae002802b1a7901be1b58e14805700140768129192204bc63080271bb6093c0758cab01360b34168808500a203d4079807300de11ac0c68b69005638540c78cf501e20c3c3f7821502820582078c00501e103ce3c687910f2a1fdc22d829081df196408b40ed800a03ba042c0051a7a0014715808518c2376c09780ec81e310741778e1c810b00146ed80eb195618a43f0879f0f22094402880f500ca34f40788c9102720b4404d881f021e250c06b846b1c4606340eb8e950a660212078c005025203b63758e2681d7)) (q (ReplayFast.packedGroup 6 0x16bc03840d581aa0fd480481de81af03a406080d681d31d7c3ba800701d1051608c8eb48207051403840f581ea287207ec0f5020503ee07a80fc819303d407d401d819200720a3c31500390516299801c828714b400e412982520072099c1330039047e08f801c825704ac00e414183fa007209ec31f003901ee2198012801f01ec00740058c06001209dc46b089d04e623584548187120c0614137890a030a09ac477018504c634580c2825f1a3c061412d8902030a093c45f018503ce00a82f280c703cc0318a9881ff114407540f781ee018c53840d781ae018c53e40d1818614d400e406f802a0342022c52f018500ee2ca858501ea01bc022803b0bfa013c39280a98dfe025600a8084807703d402280fd0076067458440458b0a00ec32d80450efa4364800809501f901167458045033a3f2480080fc80df18ac037868b1cd23a6c745406f8b2a3552023c0470cd2086403740a180e602a407f403b80760284300812d0cca156c1588126825b004494d8485076e049e5d08070824b3ad40384121a00201c208ec0350bfa01c208dc52901850466101801c81330a6c015863b0c7e18d418d40598516008402c81af118e02646114113892e030a00bc9151d72005a07fc13507ba007600e8113205a03fc00ec06300e2007409f899e822b3f2c06140ed953e018c0764095812a408a02bc09500ad02f604a80bc800f025400340ff812a03fa089c09503a1044604a816c821f0254089410d812a09da085c09512f5042604a83de820f02541ec4103812a083a080c09511c103f604a821081f7025410440f7812a2cb2079c09516d903c604a8a8281db02545b940eb812a28da074c09514e5039e04a8a6c81cb025454040e1812a27ca06fc0951511036e04a8a4e81af02545a440d3881e0a1c01040cd91320082065c3110041030e06580c300c6030454840cb8eea030e04a8a7f000e030609f807081771a2428f91fc804301c404a80bb01821d7c01040c1812a02ec031813f160d02ee04a8a61027e1dd4534407b843208740054071812a034c94480bb00f6004435a8015047602540b2820d00e102ee06980950e2201ec7b440b986da00d205ac16500a902b605680b4800b001425240b5800a2d62056c00516ad02ae0028190814b001457e40a1800a479204bc00501d1021e00280868127001487d408f800a2cd2046c0050b75022e0029100811300141fc4085800a0fda03fc005070101f6002859e80f300148704073800a0b32038c005242901be00283a680b700141684055800a059a028c0051ad9013e0028d4c809b0014886404b800a42ca01fc005058d00e60028dfe806f00141934035800a1d5a019c0050eb100ae00282c880530014709401f800a0ee2009c0051899003e002836d06423d0a005c005001e4a3c00586b7059e032c06280c9059202543018aef0eb2374422b85df0bb61ce439b802b1c36395c0ba905d000e057c2d78703002a0bcc1e9831100b6004c1ef838d084a08f41fd8597009e06240c180c3083625ec42a4013800a005400f801319e1007e6c486cb0dba362c0458d8680270d6c1a78cea801f001494786b7012a180c57784570056003c79480b50825003e00286b700560b3c22b80950c061d6439b87390bb6177c0648eb50b5e1c0c104801503ca07cc179400b800a1adc16780cb001e004c0b4880900162a540e090e1079638fa005c00500261adc16780cb001e05a400a88090c06050c2d5814d06821c0400587350ad2104491283510ee1002e00286b7059e003c04a800b0196202409181688027001404a801315de002a009c005001e1adc16780cb02c225dc002800f0d6e0b3c06480950412048c0ea400f800a1adc167802b001e05d422b400f800a051c04a86b702920b2416780c90066003c00980290411004e2058fb705ba0de2007c0050d6e0b24188802b0066180c04a82cf0192051c0a490e1037e007c2a5860d030a003c0fc83d702c9003e3068145028e152c009820922aa104c2d8800f06061b1c0c48a3880673ad4015c00515de034a014cfd105b60462004c079001200ac04a813f038d009e0178fd6801300140048005006600a46ed9169004e38bc015803518c203f40818cab192224fc17b8da9007212ac01b86490ce619740634037800a00a46ed803518c203f46558027006e38ba01cc0050142033401f803785e20b2201ac005006600a46ed80271c5e00ac01b8035007214940d68a05156500e60028037006a00cc0149169004e38bc01580391956015406f912122aa06f429782f903da404a01cc005006e00cc0148ddb004e38bc01c84c91c460c2c3748e2b140a280c6c082c91b52088c17787d11c3a1dfc1168e148073001401980291bb600ac29c848d156500de00280291bb6009c7178c91059a03e41788caa8067001403c80271c5e00a46ed8e27020e32440808cab0212318469e82f9006a00ac89084ab0616022428f8e2b0066078c0f690130222122413f8e230fb23602019c005014245441788f99059212244da4029800a009c717804b000a00cc64880291b52009c71780fb01ee389c6308037054609ec5028e2b05c606a400280271c5e2814715866d1b7600e402882310fba3a5c1478399073635cc8cb8cf51c620d6470a4037800a009c71782d9059d00ce00280291b5200140138e2f05b2) (ReplayFast.packedGroup 6 0x106c033801c80571b4436581fb18e236fc20d8767073a019c06b92b701d5006642a86d10d9607dc00c4011804e0b7c17182d9014a029c008839d01ae01349324027816203740154007804a003403880d10196001a012c0250a8a00340388045229a004c06880c3025a00142a58589003e1c9474680aa804b198400680c3026e04b400280250622017488e809907cd0096038813f0cc2004c00680d10236011430680c3026a04dc09680050042009406b86b11d6a0324013802d01a60a9c008839d014e0794171859710aa0f4c0cb80e8805b3ad435886610c1a086c1f3803b0d05009e010800d018604dc002808e804b01c4009800d01a2007e75a92710191004e038800d025a3c7403886190026008400680c3026e001400f804f00ee086c0428681229d007e0388619001a0114002863b0c8618dc31780c706da022401a914d022e0152009c00d018604dc00280e2802307a460c81eb1ab1001e002807f000d0036006807080170394005400d801a00240278a16801b0024006804f07ae04ea003c05b0056010405140058012011a001c00f072a03fa000c013000600440028c5b003e0adc15182b518ae30dc5f6864d0d2e02740038c51068e311c0128001005a02cc60186ad10ca0e5c3bf8c67048609f4137829518aa30ac1cc8fbf06ce3bb2012c00518b6004400f82b718ae0a8c61b82b517da193434b809d000e314434b804709561ab443480be803f004c0028c5b06ba3072002c011000a315400f82a7056e197c35882bd186e30745f686d118b201ec08b867f185601dc01387d105ca164c5fb401f98ae001436e8c54800b01c432c8011000a007c15382bd056e1ac461b8bed0106027462c8025007a204a012cc1d002603141cc807b06b61e04601401f8bfa00cc44686a30e6e19cc07940058cb2009400f85fd0022000c5ce80131736106c62787230dfe0b8400a8005010a03d4339867703e613ec1bb82d50bca311c03c80fc804b17f432c86ff0262025200fc5fd000603bc6294011804a31543748c3e8007000c61b801f0022315c1568059003e009661f80250db23162008c01f002230fa00fc01f18a604cc609401f800630dc1538c570d9a1b7c62c80df18a9004636786e118b2009462a40038006051c0128059005e007c1618010803f000c0a38025003e22641448020803f0a340a38003004a0164039802f18b6004c00f803106be300a018c043029247bc0b085ab0d6e011c740401f80060a34009801f188d00be14681470006009402c8219173a004c5cd8667005e0894144867f006201cc34d80f3022e1bc43798c470742035c01b80870386018402f83450b2e300c2ae81688063051c001802500b2315461f82c30dc2315a017c02f18ae197c001869b028e009400982c309822fb4601809d03921e4c63380cd00260bdc33f8bf7022e0234147402f828e0a34355807c803f0e8406b82f5003d000e62c800301f2314a001cc59005e026c61f828d17da00fc04e91630fda1e6405b8003006212ac62889dd0daa3152017cc59051a047c0958bf700922fb404f87ed0f3202dc001802f006212ac60e8c51056e277462b86c918a903e60a386db187d020e339808281df147c08a40df85b20092041cc1d00260d7403d80ef18b5009601281010106037c4248c51183a30fc18582230fa2319c61f830b0026008414182f505ee0bac6278bf7186e0e7414740df804a040404dc1291825020e61f80250586020a046c3a1188d009661f802501071b9462b4025804a020c5fb4025820230fc5f680f9020630fc5f6802501f2000c3c98c670f2e208c14f809b0202195c046867301be30dc01f89dd052631443128627006210e40d2824304e6456c61540df8ce6195c34d82f301be004a012c1010ce6023432b869b05e6004c0418bf7004a037e1568c1d06ba1bfc62d4025987e2fb425580250f26319c39b8013186e085c1d08c470dea0472041c65702021a6c04686730105009607d80df18a200947e4410198a61bb461f40fd829630da07dc03101bd01265fb8c3717e23162003c007009102f600380bc81e3001c08840e9800e042a05fc007017d039e003810881cb001c08340e1800e47a206fc0070fd1036e003844481b3001c08040c5800e0f3205bc007016d000e0038002816b001c07840a1800e039a04bc0071545024e00380e480a3001c42b401d800e0382007c00701bd002e00380da80130484002c00500160024155801c8013024c0ab81510d6e1c1411c8703001e05942db800915861b2c0284029878a00a2049c15100a9002600480931ad60cec6ba409380120d3c1a18df68017055c381815104721c14005800f004602d2005c103000a0aac04b8225000a0aac0ab866705461adc049800b1d1604e2005c045025a04dc00580a101fa05ec61840a1a0ce06ac0bc80a08127055c06c812d02a6024a005c0fb0249001635b8011001600148d9801d872e025a002c0e90016199c09e8155044a04e400e81510472089433386b7002a024c0078023000a1a3438980c5056a02c41f0814c82af1adc008413d8d6e1c14008401d8d6e007409e807282ab01140384153802a1ce4067415180e21adc008860d0c0600549478093011616bc3818c971d1a0db438a8dee800f01c409f8006829f046479b414d819204920a5c3a101ad028e051915e81d3))) (q (q (ReplayFast.packedGroup 4 0x17cc00a80a100260034048801a80270364038875f07ae014400a80a10e1a004c72490a50301005600485af0bfa01bc38a802100ce0e4c0ac8fff0f5e0064738806d0e49002601580088003005403885fd002e000401380330e72008c0294027802a01c400b80010d6216c40678068802f01c409f8021000216c418685fd0246400475a801509fa00140fc838f00561dd404b810f003e046c00c801701da3df403282452259007e344806b0b36110c95690cf01020d8441787e504d9005e00b8019804e04bc09880b8802f0064089400180060004343807101821dd40c985af0bfa40041eb8005012e007c00c811300ca025c0168fa3002d007e968802a803339e4093870301510006000801f00e1000e06080ae800301c43ba8001004204fc07f8193005a17f41eb900100de025c00280e102ca03dc00c85f3078a0414192803880031dd4038813f000603fc03890011d6a090c0008075005100ae015807080130024049402d8012018a015c009027e1dd4031402780961bfc098808480030e54033800080170e64005401f803e035a012c39900ad00661cc808a80270e64073401198da035a006c73b01ad001e1ff80d6800b0094009800d00e203440618137000a001c013801100320b6c16980ad005600b436e8c7504c6364a016ce3518e6) (ReplayFast.packedGroup 3 0x1e0388007027e003a003c07100260074003875f0b62005475a81f901b6002c0128973016a004481d81db014215c42bb8d35001a01bc08d882901760082008c7c7001b00247388f2d002a001c75a8013003a036c4b980b503f200943af800b0b6203643998d3507ae046c02890c712ca0d341af83aa800f049400480130ebe007406c80710022046406d85b11a6a00342fe8123006600d402884930d621bfc04283d3004600841858007014202f407880d5003e046c05a4007800e08f48d640158026051400e4013801206343af80d900e240041eb80510026050c06880e9016a04349434013801201c406c83d700a2)) (q (ReplayFast.packedGroup 1 0xc0039001027e001408791410012025a003c0710002050475a400380e200042fe814f0005000600080068007000c0034009800e062c004400b8eea) (ReplayFast.packedGroup 0 0x484001807100020342001c00b00e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26657 : (runProg 6 (evenMask 217) (s26657,get4 s26657 0) p26657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h86 h87 h90 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z820,Z4927,Z820,Z820⟩,⟨Z1610,Z6753,Z1610,Z1610⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7699,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z178,Z3883,Z178,Z178⟩,⟨Z1034,(R Z5149 u78 78),Z1034,Z1034⟩,⟨Z1874,Z6911,Z1874,Z1874⟩,(R u113 Z2616 113)⟩,⟨⟨Z363,Z4212,Z363,Z363⟩,⟨(R u87 Z1198 87),Z5375,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2051,Z7274,Z2051,Z2051⟩,(R u126 Z2978 126)⟩,⟨⟨(R u107 Z551 107),Z4692,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1411 u92 92),Z5796,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),Z7457,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4997,Z883,Z883⟩,⟨(R u64 Z1634 64),Z6785,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2485 u128 128),Z7776,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1083 87),(R Z5178 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1918 109),Z7109,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z390,Z4310,Z390,Z390⟩,⟨(R u86 Z1241 86),Z5662,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u56 Z2069 56),(R Z7339 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u124 Z3080 124)⟩,⟨⟨Z596,Z4774,Z596,Z596⟩,⟨Z1471,Z6008,Z1471,Z1471⟩,⟨(R u43 Z2249 43),(R Z7526 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,Z5035,Z986,Z986⟩,⟨Z1731,Z6820,Z1731,Z1731⟩,(R u113 Z2518 113)⟩,⟨⟨(R Z273 u22 22),Z4082,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u86 Z1139 86),Z5259,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1969,(R Z7186 u16 16),Z1969,Z1969⟩,(R u87 Z2831 87)⟩,⟨⟨Z406,Z4536,Z406,Z406⟩,⟨(R u26 Z1311 26),Z5709,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7368 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z660 109),Z4849,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1517,(R Z6250 u16 16),Z1517,Z1517⟩,⟨(R u45 Z2306 45),(R Z7633 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,(R Z5078 u78 78),Z1004,Z1004⟩,⟨(R u107 Z1819 107),Z6852,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2554 113)⟩,⟨⟨Z331,(R Z4150 u78 78),Z331,Z331⟩,⟨(R u87 Z1182 87),Z5287,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2017,Z7240,Z2017,Z2017⟩,(R u56 Z2853 56)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4596,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1327 26),Z5755,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2201,Z7429,Z2201,Z2201⟩,(R u64 Z3213 64)⟩,⟨⟨Z750,Z4878,Z750,Z750⟩,⟨Z1582,Z6614,Z1582,Z1582⟩,⟨(R u109 Z2324 109),Z7662,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z824 u78 78),Z4931,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1614,Z6758,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7708,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z185,Z3890,Z185,Z185⟩,⟨(R Z1040 u92 92),(R Z5156 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1879,Z6973,Z1879,Z1879⟩,(R u56 Z2647 56)⟩,⟨⟨Z372,Z4224,Z372,Z372⟩,⟨(R u56 Z1219 56),Z5384,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2056,(R Z7298 u16 16),Z2056,Z2056⟩,(R u126 Z2989 126)⟩,⟨⟨(R u107 Z558 107),Z4741,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1416 26),Z5810,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2233 107),Z7464,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u90 90),Z5007,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u64 Z1643 64),Z6794,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2497 49),Z7784,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4020,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1126 86),Z5202,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1939,Z7139,Z1939,Z1939⟩,Z2731⟩,⟨⟨Z394,Z4476,Z394,Z394⟩,⟨Z1292,Z5666,Z1292,Z1292⟩,⟨Z2080,(R Z7345 u16 16),Z2080,Z2080⟩,(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩,⟨⟨(R Z612 u92 92),Z4779,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1488,(R Z6130 u92 92),Z1488,Z1488⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7535,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3399⟩⟩,⟨⟨⟨Z87,Z3713,Z87,Z87⟩,⟨Z992,Z5046,Z992,Z992⟩,⟨Z1768,Z6830,Z1768,Z1768⟩,(R u49 Z2525 49)⟩,⟨⟨(R u86 Z289 86),Z4096,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1143 86),Z5267,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1982,Z7194,Z1982,Z1982⟩,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z440 65),Z4558,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1315 26),Z5716,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7392 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 Z3191 126)⟩,⟨⟨Z688,Z4859,Z688,Z688⟩,⟨(R u26 Z1525 26),Z6326,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u45 Z2311 45),Z7639,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3463⟩⟩,⟨⟨⟨Z159,Z3816,Z159,Z159⟩,⟨Z1008,(R Z5087 u78 78),Z1008,Z1008⟩,⟨Z1833,Z6864,Z1833,Z1833⟩,(R u113 Z2558 113)⟩,⟨⟨Z335,(R Z4160 u78 78),Z335,Z335⟩,⟨(R u87 Z1186 87),Z5297,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2022,(R Z7248 u92 92),Z2022,Z2022⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4626,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1362,Z5762,Z1362,Z1362⟩,⟨(R u43 Z2210 43),Z7436,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3237⟩,⟨⟨Z764,Z4897,Z764,Z764⟩,⟨Z1591,Z6714,Z1591,Z1591⟩,⟨(R u109 Z2328 109),Z7676,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z829 u78 78),Z4942,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u87 Z1618 87),(R Z6768 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7735 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z189,(R Z3979 u78 78),Z189,Z189⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5164 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1884,Z7005,Z1884,Z1884⟩,(R u124 Z2669 124)⟩,⟨⟨Z380,Z4234,Z380,Z380⟩,⟨(R u87 (R u86 Z1228 86) 87),Z5397,(R u87 (R u86 Z1228 86) 87),(R u87 (R u86 Z1228 86) 87)⟩,⟨(R u56 Z2061 56),(R Z7308 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R Z586 u16 16),(R Z4752 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1425 26),Z5827,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2238 107),Z7480,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z959 u23 23),Z5014,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1673 u92 92) u128 128),Z6800,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2509 113),Z7792,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z258,Z4030,Z258,Z258⟩,⟨(R u86 Z1131 86),Z5248,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1953,(R Z7176 u16 16),Z1953,Z1953⟩,(R u126 (R u86 Z2769 86) 126)⟩,⟨⟨Z398,Z4510,Z398,Z398⟩,⟨(R Z1301 u90 90),Z5681,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2088,(R (R Z7356 u16 16) u92 92),Z2088,Z2088⟩,Z3105⟩,⟨⟨(R Z616 u92 92),Z4792,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1498,Z6176,Z1498,Z1498⟩,⟨(R u107 Z2275 107),Z7557,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z996,(R Z5064 u78 78),Z996,Z996⟩,⟨Z1779,(R Z6841 u92 92),Z1779,Z1779⟩,(R u49 Z2530 49)⟩,⟨⟨Z304,Z4120,Z304,Z304⟩,⟨(R u86 Z1147 86),Z5271,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1989,Z7227,Z1989,Z1989⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨Z459,Z4566,Z459,Z459⟩,⟨(R u26 Z1319 26),Z5727,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2176,Z7402,Z2176,Z2176⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z695 u16 16),Z4863,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u126 (R u86 Z1554 86) 126),Z6464,(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u109 Z2315 109),(R Z7647 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488⟩⟩,⟨⟨⟨Z163,Z3832,Z163,Z163⟩,⟨Z1018,(R Z5137 u78 78),Z1018,Z1018⟩,⟨Z1859,Z6874,Z1859,Z1859⟩,(R u49 Z2591 49)⟩,⟨⟨(R u87 Z346 87),(R Z4168 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1190 87),Z5353,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2038,Z7257,Z2038,Z2038⟩,(R u113 Z2921 113)⟩,⟨⟨(R u43 Z519 43),Z4648,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1382,Z5769,Z1382,Z1382⟩,⟨(R u43 Z2214 43),(R Z7444 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3262 u128 128)⟩,⟨⟨Z775,(R Z4910 u78 78),Z775,Z775⟩,⟨Z1602,Z6725,Z1602,Z1602⟩,⟨(R u45 Z2333 45),(R Z7688 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4992,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1627,Z6780,Z1627,Z1627⟩,⟨Z2476,(R Z7739 u92 92),Z2476,Z2476⟩⟩,⟨⟨Z193,Z3988,Z193,Z193⟩,⟨(R u87 (R u86 Z1071 86) 87),(R Z5171 u78 78),(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z1888,(R Z7056 u16 16),Z1888,Z1888⟩,(R u49 Z2694 49)⟩,⟨⟨Z386,Z4274,Z386,Z386⟩,⟨(R u87 Z1233 87),Z5653,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u56 Z2065 56),(R Z7334 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z590 u16 16),(R Z4759 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1466,Z5856,Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R Z7502 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z969 87),Z5023,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6809,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),Z7843,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z269,(R Z4052 u78 78),Z269,Z269⟩,⟨(R u86 Z1135 86),Z5252,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1964,(R Z7181 u16 16),Z1964,Z1964⟩,Z2787⟩,⟨⟨Z402,Z4520,Z402,Z402⟩,⟨Z1306,Z5693,Z1306,Z1306⟩,⟨(R Z2098 u120 120),(R Z7364 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u45 Z628 45),Z4839,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1513,Z6198,Z1513,Z1513⟩,⟨(R u45 Z2297 45),Z7599,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1000,(R Z5068 u78 78),Z1000,Z1000⟩,⟨Z1784,(R Z6845 u92 92),Z1784,Z1784⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z323 u23 23),(R Z4142 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1178 87),Z5279,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1994,Z7231,Z1994,Z1994⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨(R u26 Z475 26),Z4585,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1323 26),Z5742,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2180,Z7418,Z2180,Z2180⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R Z746 u16 16),Z4870,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1575,Z6518,Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z7655,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3496⟩⟩,⟨⟨⟨Z173,Z3868,Z173,Z173⟩,⟨Z1025,(R Z5142 u78 78),Z1025,Z1025⟩,⟨Z1866,Z6892,Z1866,Z1866⟩,(R u113 Z2605 113)⟩,⟨⟨Z356,(R Z4188 u78 78),Z356,Z356⟩,⟨(R u87 Z1194 87),Z5368,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2047,Z7263,Z2047,Z2047⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z542 107),Z4672,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1407 u92 92),Z5782,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2224 43),(R Z7451 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z810,(R Z4914 u78 78),Z810,Z810⟩,⟨(R u87 Z1606 87),Z6739,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2356 109),(R Z7694 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z821,Z4928,Z821,Z821⟩,⟨Z1611,(R Z6754 u92 92),Z1611,Z1611⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7701,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z179,Z3884,Z179,Z179⟩,⟨(R Z1036 u92 92),(R Z5150 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1875,(R Z6920 u16 16),Z1875,Z1875⟩,(R u113 Z2617 113)⟩,⟨⟨Z365,Z4214,Z365,Z365⟩,⟨(R u87 Z1200 87),Z5376,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u56 Z2052 56),Z7279,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨(R u107 Z554 107),Z4706,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,Z5797,Z1412,Z1412⟩,⟨(R u107 Z2229 107),Z7458,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z906 u22 22),Z5001,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1636,Z6788,Z1636,Z1636⟩,⟨(R Z2486 u128 128),Z7778,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z4011,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1122 86),(R Z5182 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u109 Z1924 109),Z7110,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2718 113)⟩,⟨⟨Z391,Z4312,Z391,Z391⟩,⟨Z1254,Z5663,Z1254,Z1254⟩,⟨Z2076,(R Z7340 u16 16),Z2076,Z2076⟩,(R u124 Z3092 124)⟩,⟨⟨Z602,Z4775,Z602,Z602⟩,⟨Z1477,Z6042,Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z7532,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z5036,Z989,Z989⟩,⟨Z1742,Z6823,Z1742,Z1742⟩,(R u113 Z2519 113)⟩,⟨⟨(R u86 Z276 86),Z4084,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1140 86),Z5260,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1972,Z7191,Z1972,Z1972⟩,(R u87 Z2832 87)⟩,⟨⟨Z429,Z4552,Z429,Z429⟩,⟨(R u26 Z1312 26),Z5710,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7375 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z663 109),Z4853,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1519,(R (R Z6254 u16 16) u92 92),Z1519,Z1519⟩,⟨(R u45 Z2308 45),Z7634,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3458⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨Z1005,(R Z5079 u78 78),Z1005,Z1005⟩,⟨(R u107 Z1827 107),Z6853,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u87 Z332 87),(R Z4152 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1183 87),Z5291,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2018,Z7244,Z2018,Z2018⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨(R Z507 u78 78),Z4600,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1330 26),Z5756,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2202,Z7431,Z2202,Z2202⟩,(R u64 Z3215 64)⟩,⟨⟨Z752,Z4884,Z752,Z752⟩,⟨Z1584,Z6616,Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z7663,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z825 u78 78),Z4932,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u87 Z1615 87),Z6759,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7710,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z186,Z3892,Z186,Z186⟩,⟨(R Z1041 u92 92),(R Z5157 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1880,Z6986,Z1880,Z1880⟩,(R u124 Z2662 124)⟩,⟨⟨(R Z377 u16 16),Z4228,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1220 56),Z5385,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2057 56),(R Z7299 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2999⟩,⟨⟨Z559,Z4745,Z559,Z559⟩,⟨Z1419,Z5817,Z1419,Z1419⟩,⟨(R u107 Z2234 107),Z7465,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,Z5011,Z936,Z936⟩,⟨(R Z1646 u16 16),(R Z6796 u92 92),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2506 113),Z7787,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4024,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1127 86),Z5203,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1943,Z7141,Z1943,Z1943⟩,Z2734⟩,⟨⟨Z395,Z4488,Z395,Z395⟩,⟨Z1293,Z5667,Z1293,Z1293⟩,⟨Z2082,(R Z7347 u16 16),Z2082,Z2082⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨Z613,Z4783,Z613,Z613⟩,⟨Z1489,(R Z6132 u92 92),Z1489,Z1489⟩,⟨(R u107 Z2272 107),Z7536,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3403⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨Z993,Z5050,Z993,Z993⟩,⟨Z1771,Z6833,Z1771,Z1771⟩,(R u49 Z2526 49)⟩,⟨⟨(R u86 Z292 86),Z4098,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1144 86),Z5268,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1984,Z7200,Z1984,Z1984⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨(R u65 Z446 65),Z4560,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1316 26),Z5719,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7398,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 Z3193 126)⟩,⟨⟨(R Z692 u16 16),Z4860,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u26 Z1531 26),Z6328,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u45 Z2312 45),Z7640,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3464⟩⟩,⟨⟨⟨Z160,Z3823,Z160,Z160⟩,⟨Z1009,(R Z5127 u78 78),Z1009,Z1009⟩,⟨Z1837,Z6869,Z1837,Z1837⟩,Z2574⟩,⟨⟨(R u87 Z336 87),(R Z4162 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),Z5298,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2025,(R Z7249 u92 92),Z2025,Z2025⟩,(R u56 Z2859 56)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4628,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1365,Z5763,Z1365,Z1365⟩,⟨(R u43 Z2211 43),Z7440,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R Z3258 u128 128)⟩,⟨⟨Z772,(R Z4904 u78 78),Z772,Z772⟩,⟨Z1599,(R Z6715 u16 16),Z1599,Z1599⟩,⟨Z2329,Z7678,Z2329,Z2329⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4946,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1621,(R (R Z6769 u16 16) u92 92),Z1621,Z1621⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7736 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z190,(R Z3980 u78 78),Z190,Z190⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5165 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1885,Z7007,Z1885,Z1885⟩,(R u124 Z2674 124)⟩,⟨⟨Z381,Z4236,Z381,Z381⟩,⟨(R u87 (R u86 Z1229 86) 87),Z5403,(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨Z2062,(R Z7311 u16 16),Z2062,Z2062⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R Z587 u16 16),(R Z4756 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1427 26),Z5831,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2239 107),Z7483,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,Z5015,Z960,Z960⟩,⟨(R (R Z1674 u92 92) u128 128),Z6801,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2510 113),Z7808,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z260,Z4032,Z260,Z260⟩,⟨(R u86 Z1132 86),Z5249,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1956,(R Z7177 u16 16),Z1956,Z1956⟩,(R u126 Z2777 126)⟩,⟨⟨Z399,Z4512,Z399,Z399⟩,⟨(R Z1302 u90 90),Z5686,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2090,(R (R Z7360 u16 16) u92 92),Z2090,Z2090⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z617 u92 92),Z4793,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1503,Z6186,Z1503,Z1503⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7558,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z997,(R Z5065 u78 78),Z997,Z997⟩,⟨Z1780,(R Z6842 u92 92),Z1780,Z1780⟩,(R u49 Z2531 49)⟩,⟨⟨Z307,(R Z4122 u78 78),Z307,Z307⟩,⟨(R u87 Z1175 87),Z5272,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1990,(R Z7228 u92 92),Z1990,Z1990⟩,(R u56 Z2846 56)⟩,⟨⟨Z466,Z4568,Z466,Z466⟩,⟨(R u26 Z1320 26),Z5731,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2177,Z7403,Z2177,Z2177⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨Z696,Z4867,Z696,Z696⟩,⟨(R u126 (R u86 Z1560 86) 126),Z6472,(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u109 Z2316 109),(R Z7649 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3489⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,⟨Z1019,(R Z5138 u78 78),Z1019,Z1019⟩,⟨Z1862,Z6875,Z1862,Z1862⟩,(R u113 Z2602 113)⟩,⟨⟨Z348,(R Z4170 u78 78),Z348,Z348⟩,⟨(R u87 Z1191 87),Z5358,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2043,Z7259,Z2043,Z2043⟩,(R u113 Z2924 113)⟩,⟨⟨(R u43 Z521 43),Z4650,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1383,Z5773,Z1383,Z1383⟩,⟨(R u43 Z2216 43),(R Z7448 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z776,(R Z4911 u78 78),Z776,Z776⟩,⟨(R u87 Z1603 87),Z6726,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2334 45),(R Z7689 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4993,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1629 64),Z6781,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2482 u128 128),(R Z7764 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z4002,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 (R u86 Z1072 86) 87),(R Z5172 u78 78),(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z1889,(R Z7059 u16 16),Z1889,Z1889⟩,(R u113 Z2708 113)⟩,⟨⟨Z387,Z4276,Z387,Z387⟩,⟨(R u87 Z1235 87),Z5655,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2066 56),(R Z7335 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z591 u16 16),(R Z4762 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1467,(R Z5990 u92 92),Z1467,Z1467⟩,⟨(R u43 Z2244 43),Z7503,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z979 87),Z5024,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6812,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2515 113)⟩,⟨⟨(R Z270 u22 22),Z4056,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1136 86),Z5253,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1965,(R Z7183 u16 16),Z1965,Z1965⟩,(R u56 Z2795 56)⟩,⟨⟨Z403,Z4524,Z403,Z403⟩,⟨(R u26 Z1308 26),Z5697,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2099 u120 120),(R Z7365 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u45 Z634 45),Z4843,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1514,Z6200,Z1514,Z1514⟩,⟨(R u45 Z2299 45),Z7601,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,(R Z5072 u78 78),Z1001,Z1001⟩,⟨(R u43 Z1789 43),(R Z6846 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z326 u23 23),(R Z4144 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1179 87),Z5280,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1995,Z7233,Z1995,Z1995⟩,(R u56 Z2850 56)⟩,⟨⟨(R u26 Z478 26),Z4586,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1324 26),Z5746,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2195,(R Z7424 u92 92),Z2195,Z2195⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z747 u16 16),Z4871,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1576,(R Z6534 u92 92),Z1576,Z1576⟩,⟨(R u109 Z2320 109),Z7656,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3498⟩⟩,⟨⟨⟨Z174,Z3875,Z174,Z174⟩,⟨Z1027,(R Z5143 u78 78),Z1027,Z1027⟩,⟨Z1869,Z6902,Z1869,Z1869⟩,(R u113 Z2612 113)⟩,⟨⟨Z357,Z4206,Z357,Z357⟩,⟨(R u87 Z1195 87),Z5372,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2048,Z7266,Z2048,Z2048⟩,Z2942⟩,⟨⟨(R u107 Z545 107),Z4674,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1408 u92 92),Z5789,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),Z7453,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (R (R Z3287 u60 60) u62 62) 64)⟩,⟨⟨Z811,(R Z4915 u78 78),Z811,Z811⟩,⟨(R u87 Z1607 87),Z6742,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2357 109),(R Z7695 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z822,Z4929,Z822,Z822⟩,⟨(R u87 Z1612 87),Z6755,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7702,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z180,Z3885,Z180,Z180⟩,⟨(R Z1037 u92 92),(R Z5151 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1876,Z6937,Z1876,Z1876⟩,Z2626⟩,⟨⟨Z366,Z4216,Z366,Z366⟩,⟨Z1201,Z5377,Z1201,Z1201⟩,⟨Z2053,(R Z7296 u16 16),Z2053,Z2053⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R u107 Z556 107),Z4708,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1414 26),Z5802,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2230 107),Z7459,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3322⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨(R u86 Z921 86),Z5002,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u64 Z1638 64),Z6790,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2491 49),Z7782,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4012,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1124 86),(R Z5186 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u109 Z1930 109),Z7122,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z392,Z4472,Z392,Z392⟩,⟨(R u26 Z1255 26),Z5664,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2077,(R (R Z7343 u16 16) u92 92),Z2077,Z2077⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z606,Z4776,Z606,Z606⟩,⟨Z1479,Z6058,Z1479,Z1479⟩,⟨(R u107 Z2269 107),Z7533,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,Z5041,Z990,Z990⟩,⟨Z1754,Z6824,Z1754,Z1754⟩,(R u113 Z2520 113)⟩,⟨⟨(R u86 Z283 86),Z4088,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1141 86),Z5262,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1975,(R Z7192 u92 92),Z1975,Z1975⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z434 65),Z4554,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1313 26),Z5711,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z664 109),Z4854,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1520 26),Z6306,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2309 45),Z7637,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨Z1006,(R Z5082 u78 78),Z1006,Z1006⟩,⟨(R u107 Z1828 107),Z6858,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2556 113)⟩,⟨⟨Z333,(R Z4156 u78 78),Z333,Z333⟩,⟨(R u87 Z1184 87),Z5292,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2020,Z7245,Z2020,Z2020⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4620,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1331 26),Z5760,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2203,(R Z7434 u92 92),Z2203,Z2203⟩,(R u64 Z3218 64)⟩,⟨⟨Z756,Z4889,Z756,Z756⟩,⟨Z1585,Z6660,Z1585,Z1585⟩,⟨(R u109 Z2326 109),Z7664,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z826 u78 78),Z4936,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u87 Z1616 87),Z6761,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7723,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z187,Z3976,Z187,Z187⟩,⟨Z1042,(R Z5159 u78 78),Z1042,Z1042⟩,⟨Z1882,Z7002,Z1882,Z1882⟩,(R u124 Z2663 124)⟩,⟨⟨(R Z378 u16 16),Z4230,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1221 56),Z5391,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2059 56),(R Z7301 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u43 Z3018 43)⟩,⟨⟨Z565,Z4750,Z565,Z565⟩,⟨Z1421,Z5818,Z1421,Z1421⟩,⟨(R u107 Z2235 107),Z7466,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z957 u23 23),Z5012,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1654,Z6797,Z1654,Z1654⟩,⟨(R u113 Z2507 113),Z7788,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z4026,Z247,Z247⟩,⟨(R u86 Z1128 86),Z5207,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1949,(R Z7173 u16 16),Z1949,Z1949⟩,(R (R Z2759 u22 22) u62 62)⟩,⟨⟨Z396,Z4490,Z396,Z396⟩,⟨Z1296,Z5671,Z1296,Z1296⟩,⟨Z2084,(R (R Z7353 u16 16) u92 92),Z2084,Z2084⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩,⟨⟨(R Z614 u92 92),Z4789,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1493,(R Z6170 u16 16),Z1493,Z1493⟩,⟨(R u107 Z2273 107),Z7537,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z994,(R Z5057 u78 78),Z994,Z994⟩,⟨Z1774,(R Z6839 u92 92),Z1774,Z1774⟩,(R u49 Z2527 49)⟩,⟨⟨(R Z295 u78 78),Z4100,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1145 86),Z5269,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1985,Z7206,Z1985,Z1985⟩,(R u56 Z2843 56)⟩,⟨⟨(R u65 Z449 65),Z4562,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1317 26),Z5720,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2155,Z7399,Z2155,Z2155⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z693 u16 16),Z4861,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1543 u22 22) u62 62),Z6366,(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨(R u109 Z2313 109),(R Z7643 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3465⟩⟩,⟨⟨⟨Z161,Z3829,Z161,Z161⟩,⟨Z1015,(R Z5128 u78 78),Z1015,Z1015⟩,⟨Z1853,Z6870,Z1853,Z1853⟩,(R u49 Z2579 49)⟩,⟨⟨(R u87 Z340 87),(R Z4164 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),Z5302,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2028,(R Z7254 u92 92),Z2028,Z2028⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨Z512,Z4630,Z512,Z512⟩,⟨Z1371,Z5767,Z1371,Z1371⟩,⟨(R u43 Z2212 43),Z7441,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3260 u128 128)⟩,⟨⟨Z773,(R Z4905 u78 78),Z773,Z773⟩,⟨(R u87 Z1600 87),(R Z6721 u92 92),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2330 45),Z7679,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4947,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R Z6770 u16 16),Z1625,Z1625⟩,⟨Z2435,(R Z7737 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z191,Z3982,Z191,Z191⟩,⟨(R Z1067 u22 22),(R Z5166 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1886,Z7044,Z1886,Z1886⟩,(R Z2677 u120 120)⟩,⟨⟨Z383,Z4250,Z383,Z383⟩,⟨(R u87 (R u86 Z1230 86) 87),Z5407,(R u87 (R u86 Z1230 86) 87),(R u87 (R u86 Z1230 86) 87)⟩,⟨(R u56 Z2063 56),(R Z7332 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z588 u16 16),(R Z4757 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,Z5838,Z1430,Z1430⟩,⟨(R u107 Z2240 107),Z7484,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z967 87),Z5016,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1676 u92 92) u128 128),Z6803,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2511 113),Z7809,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z4048,Z262,Z262⟩,⟨(R u86 Z1133 86),Z5250,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1959,(R (R Z7178 u16 16) u92 92),Z1959,Z1959⟩,(R u126 (R u86 Z2778 86) 126)⟩,⟨⟨Z400,Z4514,Z400,Z400⟩,⟨(R Z1304 u90 90),Z5688,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2093,(R Z7362 u16 16),Z2093,Z2093⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z618,Z4794,Z618,Z618⟩,⟨Z1509,Z6190,Z1509,Z1509⟩,⟨(R u107 Z2277 107),Z7569,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z998,(R Z5066 u78 78),Z998,Z998⟩,⟨Z1781,(R Z6843 u92 92),Z1781,Z1781⟩,(R u49 Z2532 49)⟩,⟨⟨Z309,(R Z4124 u78 78),Z309,Z309⟩,⟨(R u87 Z1176 87),Z5276,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1991,Z7229,Z1991,Z1991⟩,(R u56 Z2847 56)⟩,⟨⟨(R u26 Z471 26),Z4570,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1321 26),Z5732,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2178,Z7406,Z2178,Z2178⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R Z697 u16 16),Z4868,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1572,Z6498,Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z7653,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3491⟩⟩,⟨⟨⟨Z165,Z3861,Z165,Z165⟩,⟨Z1021,(R Z5139 u78 78),Z1021,Z1021⟩,⟨Z1863,Z6878,Z1863,Z1863⟩,(R u113 Z2603 113)⟩,⟨⟨Z353,(R Z4172 u78 78),Z353,Z353⟩,⟨(R u87 Z1192 87),Z5362,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2044,Z7261,Z2044,Z2044⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z522 43),Z4652,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,Z5774,Z1385,Z1385⟩,⟨(R u43 Z2222 43),(R Z7449 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z808,(R Z4912 u78 78),Z808,Z808⟩,⟨Z1604,(R Z6732 u16 16),Z1604,Z1604⟩,⟨(R u45 Z2336 45),(R Z7691 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4994,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,(R Z6783 u92 92),Z1630,Z1630⟩,⟨Z2483,Z7772,Z2483,Z2483⟩⟩,⟨⟨(R u1 Z200 1),Z4004,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1076 86),(R Z5173 u78 78),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1890,Z7073,Z1890,Z1890⟩,(R u113 Z2712 113)⟩,⟨⟨Z388,Z4294,Z388,Z388⟩,⟨(R u86 Z1238 86),Z5657,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2067,(R Z7337 u16 16),Z2067,Z2067⟩,(R u107 Z3044 107)⟩,⟨⟨Z592,(R Z4763 u78 78),Z592,Z592⟩,⟨Z1468,(R Z5992 u92 92),Z1468,Z1468⟩,⟨(R u43 Z2246 43),Z7507,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z980 87),Z5028,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6813,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2516 113)⟩,⟨⟨(R Z271 u22 22),Z4076,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u86 Z1137 86),Z5257,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1966,(R Z7184 u16 16),Z1966,Z1966⟩,(R u87 Z2828 87)⟩,⟨⟨Z404,Z4528,Z404,Z404⟩,⟨(R u26 Z1309 26),Z5701,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2100 u120 120),(R Z7366 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z657 109),Z4844,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1515,Z6204,Z1515,Z1515⟩,⟨(R u45 Z2300 45),Z7608,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1002,(R Z5076 u78 78),Z1002,Z1002⟩,⟨(R u107 Z1815 107),Z6850,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2552 113)⟩,⟨⟨Z328,(R Z4146 u78 78),Z328,Z328⟩,⟨(R u87 Z1180 87),Z5284,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1996,(R Z7238 u92 92),Z1996,Z1996⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨Z489,Z4587,Z489,Z489⟩,⟨(R u26 Z1325 26),Z5753,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2197,Z7425,Z2197,Z2197⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R Z748 u16 16),Z4875,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1578,Z6586,Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z7657,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1028,(R Z5147 u78 78),Z1028,Z1028⟩,⟨Z1870,Z6906,Z1870,Z1870⟩,(R u113 Z2613 113)⟩,⟨⟨Z359,Z4208,Z359,Z359⟩,⟨(R u87 Z1196 87),Z5373,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2049,Z7269,Z2049,Z2049⟩,Z2946⟩,⟨⟨(R u107 Z547 107),Z4676,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1409 u92 92),Z5790,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),Z7455,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3317⟩,⟨⟨Z812,(R Z4916 u78 78),Z812,Z812⟩,⟨Z1608,Z6745,Z1608,Z1608⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7697,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z823,Z4930,Z823,Z823⟩,⟨(R u87 Z1613 87),Z6757,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7703,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z184,Z3886,Z184,Z184⟩,⟨Z1038,(R Z5152 u78 78),Z1038,Z1038⟩,⟨Z1877,Z6950,Z1877,Z1877⟩,Z2628⟩,⟨⟨Z369,Z4220,Z369,Z369⟩,⟨Z1218,Z5381,Z1218,Z1218⟩,⟨(R u56 Z2055 56),(R (R Z7297 u16 16) u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u107 Z557 107),(R Z4733 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1415 26),Z5806,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2232 107),Z7463,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z922 86),Z5006,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u64 Z1640 64),Z6793,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2495 49),Z7783,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4016,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z1125 86),Z5198,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u109 Z1931 109),(R Z7128 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z393,Z4474,Z393,Z393⟩,⟨(R u26 Z1260 26),Z5665,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2079,(R Z7344 u16 16),Z2079,Z2079⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩,⟨⟨Z609,Z4778,Z609,Z609⟩,⟨Z1487,(R Z6062 u92 92),Z1487,Z1487⟩,⟨(R u107 Z2270 107),Z7534,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z991,Z5042,Z991,Z991⟩,⟨Z1756,(R Z6829 u92 92),Z1756,Z1756⟩,(R u113 Z2521 113)⟩,⟨⟨(R u86 Z285 86),Z4092,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1142 86),Z5263,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1981,Z7193,Z1981,Z1981⟩,(R Z2834 u120 120)⟩,⟨⟨(R u65 Z437 65),Z4556,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1314 26),Z5712,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7389 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z665 u78 78),Z4858,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1522,Z6314,Z1522,Z1522⟩,⟨(R u45 Z2310 45),Z7638,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3462⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨Z1007,(R Z5083 u78 78),Z1007,Z1007⟩,⟨(R u107 Z1830 107),Z6863,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u87 Z334 87),(R Z4158 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1185 87),Z5293,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2021,Z7246,Z2021,Z2021⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨(R Z509 u90 90),Z4624,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1360,Z5761,Z1360,Z1360⟩,⟨Z2204,Z7435,Z2204,Z2204⟩,(R u64 Z3220 64)⟩,⟨⟨Z761,Z4893,Z761,Z761⟩,⟨Z1588,Z6666,Z1588,Z1588⟩,⟨(R u109 Z2327 109),Z7674,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z827 u78 78),Z4940,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1617,(R Z6767 u16 16),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7733 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z188,(R Z3978 u78 78),Z188,Z188⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5160 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1883,Z7003,Z1883,Z1883⟩,(R u124 Z2668 124)⟩,⟨⟨(R Z379 u16 16),Z4232,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1222 u22 22) u23 23),Z5392,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2060,(R Z7305 u16 16),Z2060,Z2060⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z579,(R Z4751 u78 78),Z579,Z579⟩,⟨(R u26 Z1424 26),Z5823,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2236 107),Z7479,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3660,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z958 u23 23),Z5013,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1672 u92 92),Z6798,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2508 113),Z7791,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z249,Z4028,Z249,Z249⟩,⟨(R u86 Z1130 86),Z5247,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1950,(R Z7174 u16 16),Z1950,Z1950⟩,(R u126 Z2768 126)⟩,⟨⟨Z397,Z4496,Z397,Z397⟩,⟨Z1299,Z5679,Z1299,Z1299⟩,⟨Z2086,(R (R Z7354 u16 16) u92 92),Z2086,Z2086⟩,(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩,⟨⟨(R Z615 u92 92),Z4791,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1497,Z6174,Z1497,Z1497⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7541,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,(R Z5063 u78 78),Z995,Z995⟩,⟨Z1778,(R Z6840 u92 92),Z1778,Z1778⟩,(R u49 Z2528 49)⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,⟨(R u86 Z1146 86),Z5270,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1986,Z7218,Z1986,Z1986⟩,(R u56 Z2844 56)⟩,⟨⟨Z455,Z4564,Z455,Z455⟩,⟨(R u26 Z1318 26),Z5726,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2175,(R Z7401 u92 92),Z2175,Z2175⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z694 u16 16),Z4862,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u126 Z1549 126),Z6462,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 Z2314 109),(R Z7646 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3467⟩⟩,⟨⟨⟨Z162,Z3830,Z162,Z162⟩,⟨Z1016,(R Z5133 u78 78),Z1016,Z1016⟩,⟨Z1858,Z6872,Z1858,Z1858⟩,(R u49 Z2588 49)⟩,⟨⟨(R u87 Z343 87),(R Z4166 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1189 87),Z5306,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,(R Z7255 u92 92),Z2032,Z2032⟩,(R u56 Z2863 56)⟩,⟨⟨(R u43 Z516 43),Z4632,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1381,Z5768,Z1381,Z1381⟩,⟨(R u43 Z2213 43),Z7442,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z774,(R Z4909 u78 78),Z774,Z774⟩,⟨Z1601,Z6722,Z1601,Z1601⟩,⟨(R u45 Z2331 45),Z7682,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4951,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1626,Z6779,Z1626,Z1626⟩,⟨(R Z2457 u16 16),(R Z7738 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z192,Z3984,Z192,Z192⟩,⟨(R u87 (R u86 Z1070 86) 87),(R Z5167 u78 78),(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z1887,Z7050,Z1887,Z1887⟩,(R u49 Z2688 49)⟩,⟨⟨Z385,Z4252,Z385,Z385⟩,⟨(R u87 Z1232 87),Z5411,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2064,(R (R Z7333 u16 16) u92 92),Z2064,Z2064⟩,(R u107 Z3037 107)⟩,⟨⟨Z589,(R Z4758 u78 78),Z589,Z589⟩,⟨(R Z1438 u60 60),Z5842,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2241 107),Z7496,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z968 87),Z5020,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z6808 u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2512 113),Z7837,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4050 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1134 86),Z5251,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1962,(R Z7179 u16 16),Z1962,Z1962⟩,(R u126 (R u86 Z2780 86) 126)⟩,⟨⟨Z401,Z4516,Z401,Z401⟩,⟨(R Z1305 u90 90),Z5692,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2096 u120 120),(R Z7363 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u45 Z622 45),Z4798,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1510,(R Z6196 u92 92),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7584,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,(R Z5067 u78 78),Z999,Z999⟩,⟨Z1782,(R Z6844 u92 92),Z1782,Z1782⟩,(R u113 Z2549 113)⟩,⟨⟨(R Z321 u23 23),(R Z4128 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1177 87),Z5278,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1993,Z7230,Z1993,Z1993⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨Z472,Z4572,Z472,Z472⟩,⟨(R u26 Z1322 26),Z5738,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2179,Z7408,Z2179,Z2179⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z724,Z4869,Z724,Z724⟩,⟨Z1573,Z6510,Z1573,Z1573⟩,⟨(R u109 Z2318 109),Z7654,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3495⟩⟩,⟨⟨⟨Z172,Z3866,Z172,Z172⟩,⟨Z1022,(R Z5140 u78 78),Z1022,Z1022⟩,⟨Z1864,(R Z6885 u16 16),Z1864,Z1864⟩,(R u113 Z2604 113)⟩,⟨⟨Z354,(R Z4186 u78 78),Z354,Z354⟩,⟨(R u87 Z1193 87),Z5363,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2046,Z7262,Z2046,Z2046⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 Z531 43),Z4656,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1398,Z5778,Z1398,Z1398⟩,⟨(R u43 Z2223 43),(R Z7450 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3274 64)⟩,⟨⟨Z809,(R Z4913 u78 78),Z809,Z809⟩,⟨Z1605,(R Z6738 u92 92),Z1605,Z1605⟩,⟨(R u45 Z2338 45),(R Z7693 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4996,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1632 64),Z6784,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2484 u128 128),Z7774,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z4008,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1077 86),(R Z5177 u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R u45 Z1892 45),Z7086,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2713 113)⟩,⟨⟨Z389,Z4296,Z389,Z389⟩,⟨(R u86 Z1239 86),Z5658,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u56 Z2068 56),(R Z7338 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u107 Z3045 107)⟩,⟨⟨Z593,(R Z4767 u78 78),Z593,Z593⟩,⟨Z1470,Z6006,Z1470,Z1470⟩,⟨(R u43 Z2247 43),(R Z7522 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z5030,Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6819 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2517 113)⟩,⟨⟨(R Z272 u22 22),Z4080,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1138 86),Z5258,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1967,(R Z7185 u16 16),Z1967,Z1967⟩,(R u87 Z2829 87)⟩,⟨⟨Z405,Z4532,Z405,Z405⟩,⟨(R u26 Z1310 26),Z5708,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2101 u120 120),(R Z7367 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z659 109),Z4848,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1516,Z6218,Z1516,Z1516⟩,⟨(R u45 Z2301 45),Z7623,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,(R Z5077 u78 78),Z1003,Z1003⟩,⟨(R u107 Z1818 107),Z6851,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2553 113)⟩,⟨⟨Z330,(R Z4148 u78 78),Z330,Z330⟩,⟨(R u87 Z1181 87),Z5286,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2006,Z7239,Z2006,Z2006⟩,(R u56 Z2852 56)⟩,⟨⟨Z500,Z4588,Z500,Z500⟩,⟨(R u26 Z1326 26),Z5754,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2200,Z7428,Z2200,Z2200⟩,Z3211⟩,⟨⟨(R Z749 u16 16),Z4876,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1579,Z6588,Z1579,Z1579⟩,⟨(R u109 Z2323 109),Z7658,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3501⟩⟩,⟨⟨⟨Z176,Z3882,Z176,Z176⟩,⟨Z1031,(R Z5148 u78 78),Z1031,Z1031⟩,⟨Z1873,Z6908,Z1873,Z1873⟩,(R u113 Z2614 113)⟩,⟨⟨Z360,Z4210,Z360,Z360⟩,⟨(R u87 Z1197 87),Z5374,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2050,Z7270,Z2050,Z2050⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R u107 Z548 107),Z4690,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1410 u92 92),Z5791,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2227 107),Z7456,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3318⟩,⟨⟨Z813,(R Z4920 u78 78),Z813,Z813⟩,⟨(R u87 Z1609 87),Z6749,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2360 109),Z7698,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26657 ok26657)
