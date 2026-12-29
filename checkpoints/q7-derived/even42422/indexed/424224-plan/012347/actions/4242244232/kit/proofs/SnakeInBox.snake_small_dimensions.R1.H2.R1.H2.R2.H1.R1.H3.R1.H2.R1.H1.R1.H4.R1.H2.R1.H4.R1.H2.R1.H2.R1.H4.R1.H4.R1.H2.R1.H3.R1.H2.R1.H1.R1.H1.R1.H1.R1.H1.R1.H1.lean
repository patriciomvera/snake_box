import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27626 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 12528860032016) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 15418974878872) (lf 24200636446) (lf 15418974878872) (lf 15418974878872)) (node (lf 101959) (lf 14519709476872) (lf 101959) (lf 101959)) (node (lf 61196965) (lf 27960320036) (lf 61196965) (lf 61196965))) (node (node (lf 22722978441) (lf 54101582) (lf 22722978441) (lf 22722978441)) (node (lf 15966585309320) (lf 45636652) (lf 15966585309320) (lf 15966585309320)) (node (lf 8318658068976780) (lf 5851894024521736) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 17486885526702) (lf 31722100786) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 10876100109) (lf 14038133151760) (lf 10876100109) (lf 10876100109)) (node (lf 25950510761) (lf 30112006196) (lf 25950510761) (lf 25950510761)) (node (lf 7755433910044820) (lf 8175025209238540) (lf 7755433910044820) (lf 7755433910044820)) (lf 197891)) (node (node (lf 40185491) (lf 28494047256) (lf 40185491) (lf 40185491)) (node (lf 25416259227) (lf 14182013508672) (lf 25416259227) (lf 25416259227)) (node (lf 108187) (lf 16792824113172) (lf 108187) (lf 108187)) (lf 222127))) (node (node (node (lf 68101) (lf 11979107884062) (lf 68101) (lf 68101)) (node (lf 30780246661) (lf 8949633572697118) (lf 30780246661) (lf 30780246661)) (node (lf 5912387943877872708) (lf 55388180) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62770855) (lf 49368102) (lf 62770855) (lf 62770855))) (node (node (lf 44899979) (lf 42793080) (lf 44899979) (lf 44899979)) (node (lf 6051088909) (lf 6556823522405422) (lf 6051088909) (lf 6051088909)) (node (lf 32132402831) (lf 31174217736) (lf 32132402831) (lf 32132402831)) (node (lf 32946899124) (lf 31189946436) (lf 32946899124) (lf 32946899124))) (node (node (lf 23794622089) (lf 6414433812757528) (lf 23794622089) (lf 23794622089)) (node (lf 32662973107) (lf 26891292726) (lf 32662973107) (lf 32662973107)) (node (lf 111255) (lf 8317824282959884) (lf 111255) (lf 111255)) (lf 220433)) (node (node (lf 19253271209992) (lf 21238922268) (lf 19253271209992) (lf 19253271209992)) (node (lf 8740697631) (lf 14183088299080) (lf 8740697631) (lf 8740697631)) (node (lf 59095757) (lf 44646442) (lf 59095757) (lf 59095757)) (lf 210255))) (node (node (node (lf 51718789) (lf 13770115026996) (lf 51718789) (lf 51718789)) (node (lf 31052357287) (lf 14177451154462) (lf 31052357287) (lf 31052357287)) (node (lf 54368971) (lf 55399466) (lf 54368971) (lf 54368971)) (node (lf 29152811) (lf 8597104265027626) (lf 29152811) (lf 29152811))) (node (node (lf 19364385924) (lf 10877036149776) (lf 19364385924) (lf 19364385924)) (node (lf 8468059687) (lf 14591914453038) (lf 8468059687) (lf 8468059687)) (node (lf 13040390673) (lf 8172963624921100) (lf 13040390673) (lf 13040390673)) (node (lf 13237654830239832) (lf 16248984361064) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 7330463521249416) (lf 6767789364766744) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 24340417173) (lf 17479207809078) (lf 24340417173) (lf 24340417173)) (node (lf 31769177) (lf 15968188813326) (lf 31769177) (lf 31769177)) (lf 215327)) (node (node (lf 12803069781130) (lf 14594320924700) (lf 12803069781130) (lf 12803069781130)) (node (lf 17062190623) (lf 15420574711884) (lf 17062190623) (lf 17062190623)) (node (lf 15491736383696) (lf 61948012) (lf 15491736383696) (lf 15491736383696)) (lf 212315))) (node (node (node (lf 70153) (lf 13770118172736) (lf 70153) (lf 70153)) (node (lf 14103628297) (lf 24203257896) (lf 14103628297) (lf 14103628297)) (node (lf 5984586550283110412) (lf 31730792556) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62248140) (lf 46169136) (lf 62248140) (lf 62248140))) (node (node (lf 27824824975) (lf 24465402896) (lf 27824824975) (lf 27824824975)) (node (lf 32123999911) (lf 13218330214452) (lf 32123999911) (lf 32123999911)) (node (lf 58963) (lf 12941310052364) (lf 58963) (lf 58963)) (lf 34291445487)) (node (node (lf 28628560531) (lf 13214572118040) (lf 28628560531) (lf 28628560531)) (node (lf 10915272581729302) (lf 15418158792762) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 48667) (lf 8596688995374100) (lf 48667) (lf 48667)) (lf 197939)) (node (node (lf 15277240431766) (lf 30097326108) (lf 15277240431766) (lf 15277240431766)) (node (lf 100933) (lf 30120394836) (lf 100933) (lf 100933)) (node (lf 120515) (lf 22860026916) (lf 120515) (lf 120515)) (lf 209263)))) (node (node (node (node (lf 83589) (lf 51191824) (lf 83589) (lf 83589)) (node (lf 20003) (lf 6556821374921758) (lf 20003) (lf 20003)) (node (lf 52792967) (lf 55382024) (lf 52792967) (lf 52792967)) (node (lf 64342725) (lf 25275956260) (lf 64342725) (lf 64342725))) (node (node (lf 5921439234722948) (lf 17483252431956) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 5372023466279846922) (lf 52465708) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 10892383759) (lf 8174062599686152) (lf 10892383759) (lf 10892383759)) (node (lf 65924851) (lf 15968198250546) (lf 65924851) (lf 65924851))) (node (node (lf 6581131785) (lf 14587887921168) (lf 6581131785) (lf 6581131785)) (node (lf 25816292520) (lf 34138553396) (lf 25816292520) (lf 25816292520)) (node (lf 48729) (lf 31175266316) (lf 48729) (lf 48729)) (lf 208131)) (node (node (lf 41758355) (lf 15413595389976) (lf 41758355) (lf 41758355)) (node (lf 17205151229098) (lf 14594331420736) (lf 17205151229098) (lf 17205151229098)) (node (lf 8811378329097370) (lf 11429486808100) (lf 8811378329097370) (lf 8811378329097370)) (lf 204101))) (node (node (node (lf 9705989) (lf 21918971934) (lf 9705989) (lf 9705989)) (node (lf 15690632610948) (lf 13215378472990) (lf 15690632610948) (lf 15690632610948)) (node (lf 31327621829) (lf 28363538470) (lf 31327621829) (lf 31327621829)) (node (lf 119401) (lf 13494293923878) (lf 119401) (lf 119401))) (node (node (lf 7118946179815563) (lf 20438855696) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14642600485) (lf 7261198164197422) (lf 14642600485) (lf 14642600485)) (node (lf 8389164252630158) (lf 14318919786504) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 126583) (lf 26355992638) (lf 126583) (lf 126583))) (node (node (lf 28097979023) (lf 7892177451498520) (lf 28097979023) (lf 28097979023)) (node (lf 8527149196461202) (lf 27696602166) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 114375) (lf 12116139991054) (lf 114375) (lf 114375)) (lf 213273)) (node (node (lf 14864921996436) (lf 45636636) (lf 14864921996436) (lf 14864921996436)) (node (lf 17062723127) (lf 15420037840968) (lf 17062723127) (lf 17062723127)) (node (lf 48719) (lf 46219312) (lf 48719) (lf 48719)) (lf 221519))) (node (node (node (lf 3936775) (lf 26219706420) (lf 3936775) (lf 3936775)) (node (lf 8104385361822854) (lf 14589768017950) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8247326714725514) (lf 16795918460976) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62248619) (lf 31720003626) (lf 62248619) (lf 62248619))) (node (node (lf 27417449604) (lf 7470651104317456) (lf 27417449604) (lf 27417449604)) (node (lf 14914706987) (lf 15416549228590) (lf 14914706987) (lf 14914706987)) (node (lf 30253883081) (lf 11428944694284) (lf 30253883081) (lf 30253883081)) (lf 33355323)) (node (node (lf 40708755) (lf 12389938391064) (lf 40708755) (lf 40708755)) (node (lf 32932981413) (lf 8950049647657018) (lf 32932981413) (lf 32932981413)) (node (lf 31765017) (lf 42018836) (lf 31765017) (lf 31765017)) (lf 198949)) (node (node (lf 19528687039500) (lf 25802342428) (lf 19528687039500) (lf 19528687039500)) (node (lf 25953657505) (lf 34144844876) (lf 25953657505) (lf 25953657505)) (node (lf 15491735330976) (lf 31724748908) (lf 15491735330976) (lf 15491735330976)) (lf 213345))) (node (node (node (lf 9808654857) (lf 50415168) (lf 9808654857) (lf 9808654857)) (node (lf 31317118629) (lf 25813876776) (lf 31317118629) (lf 31317118629)) (node (lf 31863445133) (lf 11013942417416) (lf 31863445133) (lf 31863445133)) (node (lf 17074789935) (lf 31721576496) (lf 17074789935) (lf 17074789935))) (node (node (lf 27829018251) (lf 12801181512720) (lf 27829018251) (lf 27829018251)) (node (lf 16378903745702) (lf 13768087081012) (lf 16378903745702) (lf 16378903745702)) (node (lf 124627) (lf 6204150601765900) (lf 124627) (lf 124627)) (lf 34290130142)) (node (node (lf 28635902613) (lf 7472851201331224) (lf 28635902613) (lf 28635902613)) (node (lf 33065624726) (lf 48822330) (lf 33065624726) (lf 33065624726)) (node (lf 38427) (lf 8597101312237588) (lf 38427) (lf 38427)) (lf 210231)) (node (node (lf 21650813585) (lf 32567324) (lf 21650813585) (lf 21650813585)) (node (lf 5840189336935760900) (lf 55638100) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 100003) (lf 8596691142857764) (lf 100003) (lf 100003)) (lf 213369)))) (node (node (node (node (lf 83591) (lf 13426107645976) (lf 83591) (lf 83591)) (node (lf 85667) (lf 12528183700510) (lf 85667) (lf 85667)) (node (lf 102985) (lf 15971274248200) (lf 102985) (lf 102985)) (node (lf 29151847) (lf 16243072489508) (lf 29151847) (lf 29151847))) (node (node (lf 7048439728771716) (lf 30115950688) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 12805221467274) (lf 58769452) (lf 12805221467274) (lf 12805221467274)) (node (lf 6020685853485732878) (lf 8174200038640648) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 125557) (lf 51476548) (lf 125557) (lf 125557))) (node (node (lf 9575653213215756) (lf 34129116176) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 25816289424) (lf 25012237366) (lf 25816289424) (lf 25816289424)) (node (lf 42567) (lf 13494287108108) (lf 42567) (lf 42567)) (lf 208137)) (node (node (lf 48049799) (lf 34131213336) (lf 48049799) (lf 48049799)) (node (lf 17205014647962) (lf 50393152) (lf 17205014647962) (lf 17205014647962)) (node (lf 25475613) (lf 25276006436) (lf 25475613) (lf 25475613)) (lf 211273))) (node (node (node (lf 37032581) (lf 51204136) (lf 37032581) (lf 37032581)) (node (lf 7394316839) (lf 13765134290974) (lf 7394316839) (lf 7394316839)) (node (lf 8177645701663940) (lf 31193907304) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 31333388969) (lf 16380511968294) (lf 31333388969) (lf 31333388969))) (node (node (lf 10346568203) (lf 11976528377872) (lf 10346568203) (lf 10346568203)) (node (lf 89647) (lf 13217525956654) (lf 89647) (lf 89647)) (node (lf 13040393805) (lf 16792820967432) (lf 13040393805) (lf 13040393805)) (node (lf 66973427) (lf 31993158718) (lf 66973427) (lf 66973427))) (node (node (lf 23798817421) (lf 7470652178059288) (lf 23798817421) (lf 23798817421)) (node (lf 7126927893) (lf 30112530486) (lf 7126927893) (lf 7126927893)) (node (lf 126615) (lf 12941579013134) (lf 126615) (lf 126615)) (lf 211229)) (node (node (lf 8141339) (lf 24191723548) (lf 8141339) (lf 8141339)) (node (lf 8471211551) (lf 26876112968) (lf 8471211551) (lf 8471211551)) (node (lf 114383) (lf 25279676466) (lf 114383) (lf 114383)) (lf 217429))) (node (node (node (lf 39654023) (lf 47793718) (lf 39654023) (lf 39654023)) (node (lf 6587436581) (lf 41480222) (lf 6587436581) (lf 6587436581)) (node (lf 10891856397) (lf 55412804) (lf 10891856397) (lf 10891856397)) (node (lf 65918635) (lf 14318928699434) (lf 65918635) (lf 65918635))) (node (node (lf 10611335695) (lf 37771280) (lf 10611335695) (lf 10611335695)) (node (lf 14910508559) (lf 34136980526) (lf 14910508559) (lf 14910508559)) (node (lf 28105347729) (lf 25274947596) (lf 28105347729) (lf 28105347729)) (lf 65918651)) (node (node (lf 76309) (lf 24467500056) (lf 76309) (lf 76309)) (node (lf 16792832795812) (lf 8950599403475002) (lf 16792832795812) (lf 16792832795812)) (node (lf 59093705) (lf 5992633124538388) (lf 59093705) (lf 59093705)) (lf 208165)) (node (node (lf 10069194215795726) (lf 53516316) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25953394848) (lf 28508203086) (lf 25953394848) (lf 25953394848)) (node (lf 124645) (lf 16793901000772) (lf 124645) (lf 124645)) (lf 197987))) (node (node (node (lf 22720877191) (lf 14595423774792) (lf 22720877191) (lf 22720877191)) (node (lf 31319216805) (lf 27692932136) (lf 31319216805) (lf 31319216805)) (node (lf 29717011085) (lf 12938356202504) (lf 29717011085) (lf 29717011085)) (node (lf 32139746991) (lf 15968197726256) (lf 32139746991) (lf 32139746991))) (node (node (lf 6132957785691270) (lf 25807585296) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 90673) (lf 14042964990004) (lf 90673) (lf 90673)) (node (lf 6128983214411523140) (lf 8315212942824460) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33356353)) (node (node (lf 14592728181394) (lf 13764328984600) (lf 14592728181394) (lf 14592728181394)) (node (lf 95803) (lf 17479744682042) (lf 95803) (lf 95803)) (node (lf 113363) (lf 49358868) (lf 113363) (lf 113363)) (lf 210235)) (node (node (lf 30241275537) (lf 6415534129699870) (lf 30241275537) (lf 30241275537)) (node (lf 30788651653) (lf 58783840) (lf 30788651653) (lf 30788651653)) (node (lf 27576901) (lf 8174890991509540) (lf 27576901) (lf 27576901)) (lf 201607)))) (node (node (node (node (lf 99979) (lf 51195928) (lf 99979) (lf 99979)) (node (lf 5263725831013024772) (lf 7894102402167838) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 14114132549) (lf 28369295372) (lf 14114132549) (lf 14114132549)) (node (lf 64869095) (lf 12942122177574) (lf 64869095) (lf 64869095))) (node (node (lf 40704651) (lf 99960) (lf 40704651) (lf 40704651)) (node (lf 8245948290253962) (lf 6415948594047022) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 28105870991) (lf 8174887233413128) (lf 28105870991) (lf 28105870991)) (node (lf 16807930421) (lf 62486638) (lf 16807930421) (lf 16807930421))) (node (node (lf 21647138445) (lf 13214557419544) (lf 21647138445) (lf 21647138445)) (node (lf 15449482771) (lf 25817546806) (lf 15449482771) (lf 15449482771)) (node (lf 6165082517612825622) (lf 16380505152524) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 200975)) (node (node (lf 9857674860046344) (lf 12803044293660) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 49640628) (lf 17480549986368) (lf 49640628) (lf 49640628)) (node (lf 32815693) (lf 43597862) (lf 32815693) (lf 32815693)) (lf 212301))) (node (node (node (lf 39131781) (lf 12530341407790) (lf 39131781) (lf 39131781)) (node (lf 23532490375) (lf 14040012199966) (lf 23532490375) (lf 23532490375)) (node (lf 8177645701663880) (lf 55396388) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 31333126312) (lf 23666909226) (lf 31333126312) (lf 31333126312))) (node (node (lf 10346576397) (lf 19358824464) (lf 10346576397) (lf 10346576397)) (node (lf 6589009423) (lf 27426068526) (lf 6589009423) (lf 6589009423)) (node (lf 13040393745) (lf 6202638773266444) (lf 13040393745) (lf 13040393745)) (node (lf 64868023) (lf 16244152522820) (lf 64868023) (lf 64868023))) (node (node (lf 28097979017) (lf 7893276963134488) (lf 28097979017) (lf 28097979017)) (node (lf 21181182010388) (lf 47771702) (lf 21181182010388) (lf 21181182010388)) (node (lf 23374409) (lf 27954552846) (lf 23374409) (lf 23374409)) (lf 218397)) (node (node (lf 41760395) (lf 14593515615260) (lf 41760395) (lf 41760395)) (node (lf 17062196767) (lf 28507678796) (lf 17062196767) (lf 17062196767)) (node (lf 12391577405141072) (lf 81982) (lf 12391577405141072) (lf 12391577405141072)) (lf 214359))) (node (node (node (lf 52240007) (lf 15419384053818) (lf 52240007) (lf 52240007)) (node (lf 14105727527) (lf 17475986583582) (lf 14105727527) (lf 14105727527)) (node (lf 5984022775292528652) (lf 64077428) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 16805829165) (lf 16792829880362) (lf 16805829165) (lf 16805829165))) (node (node (lf 21378702987) (lf 11976548834320) (lf 21378702987) (lf 21378702987)) (node (lf 32124526251) (lf 25011713076) (lf 32124526251) (lf 32124526251)) (node (lf 15421268400272) (lf 16789063919628) (lf 15421268400272) (lf 15421268400272)) (lf 13378667733375068)) (node (node (lf 11422413333) (lf 25004373016) (lf 11422413333) (lf 11422413333)) (node (lf 16792832788628) (lf 14181209250874) (lf 16792832788628) (lf 16792832788628)) (node (lf 48733) (lf 8314801699702804) (lf 48733) (lf 48733)) (lf 197931)) (node (node (lf 5155429569463331854) (lf 27681397788) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 36419) (lf 54065230) (lf 36419) (lf 36419)) (node (lf 124647) (lf 22323153956) (lf 124647) (lf 124647)) (lf 209257))) (node (node (node (lf 22720877189) (lf 27431596108) (lf 22720877189) (lf 22720877189)) (node (lf 15966585310372) (lf 44103720) (lf 15966585310372) (lf 15966585310372)) (node (lf 31867640461) (lf 11428943645704) (lf 31867640461) (lf 31867640461)) (node (lf 17486886587598) (lf 8601228238968880) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 7259959083474566) (lf 26881331216) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8737020457) (lf 14180403944500) (lf 8737020457) (lf 8737020457)) (node (lf 32941386437) (lf 12113434664972) (lf 32941386437) (lf 32941386437)) (lf 32830049)) (node (node (lf 77335) (lf 8950869717981208) (lf 77335) (lf 77335)) (node (lf 11056284949046298) (lf 27430787136) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 114387) (lf 32787982356) (lf 114387) (lf 114387)) (lf 211265)) (node (node (lf 30249665177) (lf 11978426833950) (lf 30249665177) (lf 30249665177)) (node (lf 7473132551373956) (lf 63608) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 26511909) (lf 12943195399204) (lf 26511909) (lf 26511909)) (lf 215421))))) (node (node (node (node (node (lf 69253) (lf 13426105548816) (lf 69253) (lf 69253)) (node (lf 15418974878864) (lf 12390743697438) (lf 15418974878864) (lf 15418974878864)) (node (lf 20746823) (lf 28361953288) (lf 20746823) (lf 20746823)) (node (lf 64346853) (lf 31181557796) (lf 64346853) (lf 64346853))) (node (node (lf 27017945737) (lf 27691642958) (lf 27017945737) (lf 27017945737)) (node (lf 87595) (lf 47737900) (lf 87595) (lf 87595)) (node (lf 8318657665534092) (lf 6203737748031496) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 30729779) (lf 32795846706) (lf 30729779) (lf 30729779))) (node (node (lf 6581132809) (lf 27686640656) (lf 6581132809) (lf 6581132809)) (node (lf 23802499729) (lf 15417353486388) (lf 23802499729) (lf 23802499729)) (node (lf 8600134121530516) (lf 49354764) (lf 8600134121530516) (lf 8600134121530516)) (lf 199555)) (node (node (lf 41759383) (lf 14588961663000) (lf 41759383) (lf 41759383)) (node (lf 33738290859) (lf 14182014557248) (lf 33738290859) (lf 33738290859)) (node (lf 128715) (lf 16787446987796) (lf 128715) (lf 128715)) (lf 198981))) (node (node (node (lf 3412485) (lf 12528863702046) (lf 3412485) (lf 3412485)) (node (lf 30783392389) (lf 7261196016713758) (lf 30783392389) (lf 30783392389)) (node (lf 5911824443228325896) (lf 28369299476) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64868007) (lf 31182082086) (lf 64868007) (lf 64868007))) (node (node (lf 53288587) (lf 51181688) (lf 53288587) (lf 53288587)) (node (lf 14641550885) (lf 24473267246) (lf 14641550885) (lf 14641550885)) (node (lf 8389164252632262) (lf 32784836616) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32946890932) (lf 31729965136) (lf 32946890932) (lf 32946890932))) (node (node (lf 28089589385) (lf 6766277536267288) (lf 28089589385) (lf 28089589385)) (node (lf 25146254995) (lf 8950598866604086) (lf 25146254995) (lf 25146254995)) (node (lf 108231) (lf 8601223407130636) (lf 108231) (lf 108231)) (lf 210195)) (node (node (lf 21649239701) (lf 44060700) (lf 21649239701) (lf 21649239701)) (node (lf 17062723131) (lf 28506630216) (lf 17062723131) (lf 17062723131)) (node (lf 58043085) (lf 25277579306) (lf 58043085) (lf 58043085)) (lf 213327))) (node (node (node (lf 51726981) (lf 14044992935988) (lf 51726981) (lf 51726981)) (node (lf 31052353159) (lf 7895889108576286) (lf 31052353159) (lf 31052353159)) (node (lf 61709003) (lf 55402544) (lf 61709003) (lf 61709003)) (node (lf 62773995) (lf 12943196972074) (lf 62773995) (lf 62773995))) (node (node (lf 14038137640068) (lf 10877037198352) (lf 14038137640068) (lf 14038137640068)) (node (lf 6319525391) (lf 14591915501614) (lf 6319525391) (lf 6319525391)) (node (lf 28105874121) (lf 8313701114325004) (lf 28105874121) (lf 28105874121)) (node (lf 128635) (lf 16798740179048) (lf 128635) (lf 128635))) (node (node (lf 13380115) (lf 7190001832978456) (lf 13380115) (lf 13380115)) (node (lf 32930883237) (lf 17479207811126) (lf 32930883237) (lf 32930883237)) (node (lf 25473561) (lf 16243066722318) (lf 25473561) (lf 25473561)) (lf 217375)) (node (node (lf 19520230533132) (lf 15418957791260) (lf 19520230533132) (lf 19520230533132)) (node (lf 98881) (lf 15420575760460) (lf 98881) (lf 98881)) (node (lf 7931769028452512) (lf 64045172) (lf 7931769028452512) (lf 7931769028452512)) (lf 221531))) (node (node (node (lf 5509489161) (lf 14594751899712) (lf 5509489161) (lf 5509489161)) (node (lf 14105727497) (lf 24471694376) (lf 14105727497) (lf 14105727497)) (node (lf 31864494795) (lf 32804534388) (lf 31864494795) (lf 31864494795)) (node (lf 31871060172) (lf 26352846896) (lf 31871060172) (lf 31871060172))) (node (node (lf 27829019279) (lf 12526304652304) (lf 27829019279) (lf 27829019279)) (node (lf 32123999887) (lf 13218331263028) (lf 32123999887) (lf 32123999887)) (node (lf 42515) (lf 11288800937996) (lf 42515) (lf 42515)) (lf 17557085609182)) (node (node (lf 28635900563) (lf 13214573166616) (lf 28635900563) (lf 28635900563)) (node (lf 33199842983) (lf 15418159841338) (lf 33199842983) (lf 33199842983)) (node (lf 42571) (lf 23661142036) (lf 42571) (lf 42571)) (lf 212277)) (node (node (lf 15277240431758) (lf 61468) (lf 15277240431758) (lf 15277240431758)) (node (lf 11428729413) (lf 15421648453716) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 12942121653284) (lf 120483) (lf 120483)) (lf 218023)))) (node (node (node (node (lf 99973) (lf 26210269200) (lf 99973) (lf 99973)) (node (lf 22051) (lf 6767927609027614) (lf 22051) (lf 22051)) (node (lf 60661447) (lf 25268626952) (lf 60661447) (lf 60661447)) (node (lf 64342693) (lf 13494293399588) (lf 64342693) (lf 64342693))) (node (node (lf 7047339141565572) (lf 58803808) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 5372024291182003210) (lf 53516332) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14919441935) (lf 6203875186985992) (lf 14919441935) (lf 14919441935)) (node (lf 64874163) (lf 16243076159538) (lf 64874163) (lf 64874163))) (node (node (lf 10876099081) (lf 30102568976) (lf 10876099081) (lf 10876099081)) (node (lf 23802237072) (lf 24191758388) (lf 23802237072) (lf 23802237072)) (node (lf 45639) (lf 31712139276) (lf 45639) (lf 45639)) (lf 222127)) (node (node (lf 48049811) (lf 15413596438552) (lf 48049811) (lf 48049811)) (node (lf 17205151229082) (lf 30115151936) (lf 17205151229082) (lf 17205151229082)) (node (lf 113245) (lf 12116681580580) (lf 113245) (lf 113245)) (lf 206149))) (node (node (node (lf 9710085) (lf 26213939230) (lf 9710085) (lf 9710085)) (node (lf 8034428933981316) (lf 8950045889560606) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 28104297097) (lf 55408800) (lf 28104297097) (lf 28104297097)) (node (lf 16267907625) (lf 14318927650854) (lf 16267907625) (lf 16267907625))) (node (node (lf 72205) (lf 10464719286288) (lf 72205) (lf 72205)) (node (lf 14642600461) (lf 7894516866514990) (lf 14642600461) (lf 14642600461)) (node (lf 8389164117101710) (lf 15968187240456) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 33354359) (lf 27966611518) (lf 33354359) (lf 33354359))) (node (node (lf 21647137417) (lf 21246262296) (lf 21647137417) (lf 21647137417)) (node (lf 8527424074368146) (lf 14180672379958) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 126687) (lf 25274948622) (lf 126687) (lf 126687)) (lf 214297)) (node (node (lf 14863981684872) (lf 23385365532) (lf 14863981684872) (lf 14863981684872)) (node (lf 8740691487) (lf 52490312) (lf 8740691487) (lf 8740691487)) (node (lf 65119) (lf 14317315465264) (lf 65119) (lf 65119)) (lf 211285))) (node (node (node (lf 10228231) (lf 13426115510326) (lf 10228231) (lf 10228231)) (node (lf 8104935117636742) (lf 30106239006) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 105037) (lf 55403570) (lf 105037) (lf 105037)) (node (lf 65920747) (lf 32793749546) (lf 65920747) (lf 65920747))) (node (node (lf 27418237572) (lf 22586347536) (lf 27418237572) (lf 27418237572)) (node (lf 14910510607) (lf 8952247060316206) (lf 14910510607) (lf 14910510607)) (node (lf 28105872017) (lf 11703822603276) (lf 28105872017) (lf 28105872017)) (lf 66975475)) (node (node (lf 47000211) (lf 12389939439640) (lf 47000211) (lf 47000211)) (node (lf 32932981397) (lf 26892341306) (lf 32932981397) (lf 32932981397)) (node (lf 59093717) (lf 25274951700) (lf 59093717) (lf 59093717)) (lf 202021)) (node (node (lf 9998687764228108) (lf 17480549957660) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25953394848) (lf 27412983884) (lf 25953394848) (lf 25953394848)) (node (lf 6381115388755739682) (lf 31993184366) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 215393))) (node (node (node (lf 4758337232222555140) (lf 51216448) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 23800925833) (lf 7472853348814888) (lf 23800925833) (lf 23800925833)) (node (lf 31864494789) (lf 12938087766024) (lf 31864494789) (lf 31864494789)) (node (lf 12886153764588590) (lf 32795322416) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 23529856647) (lf 12801182561296) (lf 23529856647) (lf 23529856647)) (node (lf 16378903745678) (lf 8950598598168628) (lf 16378903745678) (lf 16378903745678)) (node (lf 108179) (lf 22853735436) (lf 108179) (lf 108179)) (lf 17557085609182)) (node (node (lf 28635900549) (lf 7895063669542936) (lf 28635900549) (lf 28635900549)) (node (lf 16929599868054) (lf 34140126266) (lf 16929599868054) (lf 16929599868054)) (node (lf 63003) (lf 23929578516) (lf 63003) (lf 63003)) (lf 213303)) (node (node (lf 25946308249) (lf 22590017566) (lf 25946308249) (lf 25946308249)) (node (lf 28642218693) (lf 34146942036) (lf 28642218693) (lf 28642218693)) (node (lf 8530729332999330) (lf 23665336356) (lf 8530729332999330) (lf 8530729332999330)) (lf 215971)))) (node (node (node (node (lf 99975) (lf 13770107686936) (lf 99975) (lf 99975)) (node (lf 87715) (lf 8949358694788126) (lf 87715) (lf 87715)) (node (lf 14112034373) (lf 16795907975176) (lf 14112034373) (lf 14112034373)) (node (lf 27577895) (lf 16380511444004) (lf 27577895) (lf 27577895))) (node (node (lf 3938827) (lf 30107564128) (lf 3938827) (lf 3938827)) (node (lf 16105367754402) (lf 61484) (lf 16105367754402) (lf 16105367754402)) (node (lf 6020685853485730830) (lf 12942114313224) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16808995413) (lf 54622288) (lf 16808995413) (lf 16808995413))) (node (node (lf 9575653213215752) (lf 19359920144) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 91699) (lf 12806281786422) (lf 91699) (lf 91699)) (node (lf 42519) (lf 14318920835084) (lf 42519) (lf 42519)) (lf 198925)) (node (node (lf 6414433838244998) (lf 20433661976) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25953662645) (lf 50395200) (lf 25953662645) (lf 25953662645)) (node (lf 24422989) (lf 22053682212) (lf 24422989) (lf 24422989)) (lf 213321))) (node (node (node (lf 39129733) (lf 22591369256) (lf 39129733) (lf 39129733)) (node (lf 5299825134215644166) (lf 8950595645378590) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 7614145052117128) (lf 31730778220) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 31332864681) (lf 16792828831782) (lf 31332864681) (lf 31332864681))) (node (node (lf 6047408653) (lf 12801165244432) (lf 6047408653) (lf 6047408653)) (node (lf 8468586027) (lf 26889195566) (lf 8468586027) (lf 8468586027)) (node (lf 10892384785) (lf 19095624716) (lf 10892384785) (lf 10892384785)) (node (lf 64874167) (lf 32798468158) (lf 64874167) (lf 64874167))) (node (node (lf 28093784717) (lf 22588444696) (lf 28093784717) (lf 28093784717)) (node (lf 15717393957) (lf 15417621921846) (lf 15717393957) (lf 15717393957)) (node (lf 8670640303869078) (lf 12942115886094) (lf 8670640303869078) (lf 8670640303869078)) (lf 212253)) (node (node (lf 15481371) (lf 17478939338780) (lf 15481371) (lf 15481371)) (node (lf 17062196791) (lf 17481623728200) (lf 17062196791) (lf 17062196791)) (node (lf 130783) (lf 23932730418) (lf 130783) (lf 130783)) (lf 218453))) (node (node (node (lf 43848327) (lf 51211318) (lf 43848327) (lf 43848327)) (node (lf 5513169417) (lf 41482270) (lf 5513169417) (lf 5513169417)) (node (lf 14651005453) (lf 60925544) (lf 14651005453) (lf 14651005453)) (node (lf 61707947) (lf 15968196153386) (lf 61707947) (lf 61707947))) (node (node (lf 10615529999) (lf 6767375974161424) (lf 10615529999) (lf 10615529999)) (node (lf 5442533085787212814) (lf 23386452014) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 30253882001) (lf 21511568396) (lf 30253882001) (lf 30253882001)) (lf 17488499299514)) (node (node (lf 11415071251) (lf 12527377345560) (lf 11415071251) (lf 11415071251)) (node (lf 16792832795796) (lf 27429214266) (lf 16792832795796) (lf 16792832795796)) (node (lf 59093657) (lf 6203739358644244) (lf 59093657) (lf 59093657)) (lf 197927)) (node (node (lf 10069198377858070) (lf 27411912732) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 50684064) (lf 14596210468942) (lf 50684064) (lf 50684064)) (node (lf 117443) (lf 16386415975528) (lf 117443) (lf 117443)) (lf 199017))) (node (node (node (lf 22722974343) (lf 52528712) (lf 22722974343) (lf 22722974343)) (node (lf 31317117577) (lf 28498241576) (lf 31317117577) (lf 31317117577)) (node (lf 31864494733) (lf 6905913366551560) (lf 31864494733) (lf 31864494733)) (node (lf 34288291535) (lf 16243075635248) (lf 34288291535) (lf 34288291535))) (node (node (lf 7258857692533894) (lf 13213498376208) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8737021485) (lf 8950873476077620) (lf 8737021485) (lf 8737021485)) (node (lf 6128138514200037396) (lf 8596687921632268) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33354337)) (node (node (lf 7471476828873860) (lf 27420301336) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8471209515) (lf 26893914176) (lf 8471209515) (lf 8471209515)) (node (lf 113355) (lf 38829076) (lf 113355) (lf 113355)) (lf 212283)) (node (node (lf 30249665183) (lf 6556271619103774) (lf 30249665183) (lf 30249665183)) (node (lf 30791801541) (lf 34150087776) (lf 30791801541) (lf 30791801541)) (node (lf 27576869) (lf 8315628480913444) (lf 27576869) (lf 27576869)) (lf 211325)))) (node (node (node (node (lf 83603) (lf 26222821404) (lf 83603) (lf 83603)) (node (lf 5263726381305709572) (lf 25005945886) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 10890807817) (lf 28361959444) (lf 10890807817) (lf 10890807817)) (node (lf 61198023) (lf 23665860646) (lf 61198023) (lf 61198023))) (node (node (lf 44898955) (lf 83580) (lf 44898955) (lf 44898955)) (node (lf 6588487205) (lf 7471479764576302) (lf 6588487205) (lf 6588487205)) (node (lf 32132931215) (lf 12943188059144) (lf 32132931215) (lf 32132931215)) (node (lf 32947153589) (lf 64059508) (lf 32947153589) (lf 32947153589))) (node (node (lf 23794622093) (lf 39860248) (lf 23794622093) (lf 23794622093)) (node (lf 5516420955041973266) (lf 13218598649910) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 111315) (lf 16792822016012) (lf 111315) (lf 111315)) (lf 211217)) (node (node (lf 19253271211028) (lf 14589757504540) (lf 19253271211028) (lf 19253271211028)) (node (lf 50428596) (lf 27432884296) (lf 50428596) (lf 50428596)) (node (lf 24418845) (lf 25276530726) (lf 24418845) (lf 24418845)) (lf 215373))) (node (node (node (lf 43326085) (lf 15416559452206) (lf 43326085) (lf 43326085)) (node (lf 24606232199) (lf 8950870523287582) (lf 24606232199) (lf 24606232199)) (node (lf 8177645701662856) (lf 58542116) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31332602024) (lf 12942928535594) (lf 31332602024) (lf 31332602024))) (node (node (lf 4830535838627795972) (lf 5921851526102032) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14911036967) (lf 27694505006) (lf 14911036967) (lf 14911036967)) (node (lf 13040392777) (lf 19900934156) (lf 13040392777) (lf 13040392777)) (node (lf 17487962426550) (lf 15970885226576) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 28097987217) (lf 23393754136) (lf 28097987217) (lf 28097987217)) (node (lf 25414690469) (lf 47773750) (lf 25414690469) (lf 25414690469)) (node (lf 31765077) (lf 25270189070) (lf 31765077) (lf 31765077)) (lf 220445)) (node (node (lf 49102491) (lf 48788508) (lf 49102491) (lf 49102491)) (node (lf 8470158879) (lf 14595940984908) (lf 8470158879) (lf 8470158879)) (node (lf 30257033889) (lf 51462212) (lf 30257033889) (lf 30257033889)) (lf 217431))) (node (node (node (lf 43855495) (lf 51213370) (lf 43855495) (lf 43855495)) (node (lf 14103629321) (lf 17475986585630) (lf 14103629321) (lf 14103629321)) (node (lf 5984585725245949964) (lf 55408702) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 31871060172) (lf 8601227433662506) (lf 31871060172) (lf 31871060172))) (node (node (lf 27821153931) (lf 24196966416) (lf 27821153931) (lf 27821153931)) (node (lf 23802498703) (lf 12806013350964) (lf 23802498703) (lf 23802498703)) (node (lf 15421268398224) (lf 5992632050796556) (lf 15421268398224) (lf 15421268398224)) (lf 130687)) (node (node (lf 11422415381) (lf 12802256303128) (lf 11422415381) (lf 11422415381)) (node (lf 93751) (lf 28502960186) (lf 93751) (lf 93751)) (node (lf 47691) (lf 6204151675507732) (lf 47691) (lf 47691)) (lf 199979)) (node (node (lf 21650814607) (lf 55617564) (lf 21650814607) (lf 21650814607)) (node (lf 101059) (lf 34145369166) (lf 101059) (lf 101059)) (node (lf 118467) (lf 12941584780324) (lf 118467) (lf 118467)) (lf 201071))) (node (node (node (lf 27015844485) (lf 27431598156) (lf 27015844485) (lf 27015844485)) (node (lf 8174891678910600) (lf 34135407656) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8318658068976836) (lf 12116138418184) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17486886587566) (lf 49374258) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 74257) (lf 13763254194192) (lf 74257) (lf 74257)) (node (lf 6588486161) (lf 7895892061366324) (lf 6588486161) (lf 6588486161)) (node (lf 32941386389) (lf 8315625259687948) (lf 32941386389) (lf 32941386389)) (lf 32830017)) (node (node (lf 8139287) (lf 27688737816) (lf 8139287) (lf 8139287)) (node (lf 11056284949042202) (lf 14044575602752) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 128735) (lf 25271761940) (lf 128735) (lf 128735)) (lf 213313)) (node (node (lf 30249665169) (lf 6415946446563358) (lf 30249665169) (lf 30249665169)) (node (lf 8036082504795268) (lf 66649208) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62247653) (lf 49367076) (lf 62247653) (lf 62247653)) (lf 219517))))) (node (node (node (node (node (lf 71301) (lf 13770105589776) (lf 71301) (lf 71301)) (node (lf 15418974875792) (lf 12390744746014) (lf 15418974875792) (lf 15418974875792)) (node (lf 5876288089845695494) (lf 14521856968712) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62245573) (lf 31718430756) (lf 62245573) (lf 62245573))) (node (node (lf 27022140041) (lf 55674452) (lf 27022140041) (lf 27022140041)) (node (lf 7931189803) (lf 14043757704236) (lf 7931189803) (lf 7931189803)) (node (lf 8318658068973708) (lf 22047377416) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 64875251) (lf 25279626290) (lf 64875251) (lf 64875251))) (node (node (lf 10876100105) (lf 14175571057680) (lf 10876100105) (lf 10876100105)) (node (lf 25950510737) (lf 47247412) (lf 25950510737) (lf 25950510737)) (node (lf 8599858840176788) (lf 36731916) (lf 8599858840176788) (lf 8599858840176788)) (lf 199939)) (node (node (lf 40185479) (lf 14588962711576) (lf 40185479) (lf 40185479)) (node (lf 25145726619) (lf 28504533056) (lf 25145726619) (lf 25145726619)) (node (lf 104091) (lf 8598475701782548) (lf 104091) (lf 104091)) (lf 200005))) (node (node (node (lf 18092549) (lf 42810398) (lf 18092549) (lf 18092549)) (node (lf 12392097727620) (lf 25811255326) (lf 12392097727620) (lf 12392097727620)) (node (lf 27030030985) (lf 16246155302932) (lf 27030030985) (lf 27030030985)) (node (lf 60657319) (lf 31718955046) (lf 60657319) (lf 60657319))) (node (node (lf 44906123) (lf 34142485628) (lf 44906123) (lf 44906123)) (node (lf 14641550861) (lf 12530330135598) (lf 14641550861) (lf 14641550861)) (node (lf 7825252091006094) (lf 25268616200) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16868812368052) (lf 31736256616) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 23798817423) (lf 7188490004479000) (lf 23798817423) (lf 23798817423)) (node (lf 32664021683) (lf 27428165686) (lf 32664021683) (lf 32664021683)) (node (lf 126675) (lf 8595176361568270) (lf 126675) (lf 126675)) (lf 205077)) (node (node (lf 21649238665) (lf 24979724316) (lf 21649238665) (lf 21649238665)) (node (lf 8740695599) (lf 14595405162568) (lf 8740695599) (lf 8740695599)) (node (lf 30122813644) (lf 22858988586) (lf 30122813644) (lf 30122813644)) (lf 215375))) (node (node (node (lf 6907426824589445) (lf 14594748753972) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 6415535501558918) (lf 28495620126) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 53843595) (lf 28369313840) (lf 53843595) (lf 53843595)) (node (lf 65919723) (lf 49370154) (lf 65919723) (lf 65919723))) (node (node (lf 14038137640068) (lf 8947707548285968) (lf 14038137640068) (lf 14038137640068)) (node (lf 14910510631) (lf 30110433326) (lf 14910510631) (lf 14910510631)) (node (lf 30253883085) (lf 8595176093132812) (lf 30253883085) (lf 30253883085)) (node (lf 33356411) (lf 16386960186476) (lf 33356411) (lf 33356411))) (node (node (lf 4938833749578622995) (lf 7893689279997976) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32930883221) (lf 25818595386) (lf 32930883221) (lf 32930883221)) (node (lf 31765065) (lf 16380505676814) (lf 31765065) (lf 31765065)) (lf 218399)) (node (node (lf 9998687764228108) (lf 50364444) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17071665) (lf 53538892) (lf 17071665) (lf 17071665)) (node (lf 15491736383648) (lf 49365054) (lf 15491736383648) (lf 15491736383648)) (lf 207763))) (node (node (node (lf 9804456457) (lf 15418975371328) (lf 9804456457) (lf 9804456457)) (node (lf 23800925861) (lf 12529524829224) (lf 23800925861) (lf 23800925861)) (node (lf 28105348749) (lf 16246167885892) (lf 28105348749) (lf 28105348749)) (node (lf 62245068) (lf 27963465776) (lf 62245068) (lf 62245068))) (node (node (lf 23529856651) (lf 7190413076100112) (lf 23529856651) (lf 23529856651)) (node (lf 32123997839) (lf 26890768436) (lf 32123997839) (lf 32123997839)) (node (lf 109267) (lf 8314800625960972) (lf 109267) (lf 109267)) (lf 34291182814)) (node (node (lf 24333593221) (lf 8950045084254232) (lf 24333593221) (lf 24333593221)) (node (lf 24608590998) (lf 8952248670928954) (lf 24608590998) (lf 24608590998)) (node (lf 42523) (lf 12942922768404) (lf 42523) (lf 42523)) (lf 214325)) (node (node (lf 15277240429710) (lf 63516) (lf 15277240429710) (lf 15277240429710)) (node (lf 5840188786643076100) (lf 15421649502292) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124611) (lf 11704339026980) (lf 124611) (lf 124611)) (lf 203659)))) (node (node (node (node (lf 71303) (lf 11222520970264) (lf 71303) (lf 71303)) (node (lf 26147) (lf 24469072926) (lf 26147) (lf 26147)) (node (lf 54365831) (lf 28369293320) (lf 54365831) (lf 54365831)) (node (lf 60132005) (lf 14318927126564) (lf 60132005) (lf 60132005))) (node (node (lf 7048438653193348) (lf 58820192) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 25144678027) (lf 54041644) (lf 25144678027) (lf 25144678027)) (node (lf 6020685853485732934) (lf 22315813896) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 65922739) (lf 16792831977522) (lf 65922739) (lf 65922739))) (node (node (lf 10884489737) (lf 37810192) (lf 10884489737) (lf 10884489737)) (node (lf 25816292496) (lf 17478939375668) (lf 25816292496) (lf 25816292496)) (node (lf 61017) (lf 32785885196) (lf 61017) (lf 61017)) (lf 200969)) (node (node (lf 41758343) (lf 39907352) (lf 41758343) (lf 41758343)) (node (lf 17205151224986) (lf 15418964099136) (lf 17205151224986) (lf 17205151224986)) (node (lf 25475669) (lf 12254120535076) (lf 25475669) (lf 25475669)) (lf 209221))) (node (node (node (lf 18098693) (lf 15415754145832) (lf 18098693) (lf 18098693)) (node (lf 15692243223684) (lf 26885001246) (lf 15692243223684) (lf 15692243223684)) (node (lf 31325522569) (lf 28371402820) (lf 31325522569) (lf 31325522569)) (node (lf 12674634408839208) (lf 15968195104806) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 6047406603) (lf 10464720334864) (lf 6047406603) (lf 6047406603)) (node (lf 14641547789) (lf 25815449646) (lf 14641547789) (lf 14641547789)) (node (lf 107089) (lf 16243065149448) (lf 107089) (lf 107089)) (node (lf 31780407) (lf 31187849278) (lf 31780407) (lf 31780407))) (node (node (lf 23794621065) (lf 10878109891608) (lf 23794621065) (lf 23794621065)) (node (lf 8527424342803602) (lf 28501911606) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 126663) (lf 16789064443918) (lf 126663) (lf 126663)) (lf 217369)) (node (node (lf 14864921996424) (lf 47212572) (lf 14864921996424) (lf 14864921996424)) (node (lf 17062723103) (lf 52492360) (lf 17062723103) (lf 17062723103)) (node (lf 48671) (lf 16241460828208) (lf 48671) (lf 48671)) (lf 212309))) (node (node (node (lf 10231303) (lf 14592999467062) (lf 10231303) (lf 10231303)) (node (lf 8104935922943110) (lf 15414400696350) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 14649955909) (lf 96339) (lf 14649955909) (lf 14649955909)) (node (lf 62772939) (lf 25277529130) (lf 62772939) (lf 62772939))) (node (node (lf 73231) (lf 11564230922256) (lf 73231) (lf 73231)) (node (lf 8468057615) (lf 45674542) (lf 8468057615) (lf 8468057615)) (node (lf 30253883025) (lf 12116139466764) (lf 30253883025) (lf 30253883025)) (lf 66975467)) (node (node (lf 47001235) (lf 7471614250740760) (lf 47001235) (lf 47001235)) (node (lf 32930876053) (lf 13768891338810) (lf 32930876053) (lf 32930876053)) (node (lf 56994505) (lf 16239310198804) (lf 56994505) (lf 56994505)) (lf 204069)) (node (node (lf 19528687036428) (lf 52465692) (lf 19528687036428) (lf 19528687036428)) (node (lf 50690224) (lf 17482160599116) (lf 50690224) (lf 50690224)) (node (lf 118501) (lf 32798490740) (lf 118501) (lf 118501)) (lf 220075))) (node (node (node (lf 4758337233296296964) (lf 26222852160) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 31319216807) (lf 13766475419688) (lf 31319216807) (lf 31319216807)) (node (lf 28105345677) (lf 5217063493704712) (lf 28105345677) (lf 28105345677)) (node (lf 34288293583) (lf 13494296545328) (lf 34288293583) (lf 34288293583))) (node (node (lf 27824823943) (lf 7190825392963600) (lf 27824823943) (lf 27824823943)) (node (lf 16378903743630) (lf 27427641396) (lf 16378903743630) (lf 16378903743630)) (node (lf 109141) (lf 12942115361804) (lf 109141) (lf 109141)) (lf 33356409)) (node (node (lf 12389946041476) (lf 26883428376) (lf 12389946041476) (lf 12389946041476)) (node (lf 33065618582) (lf 24997064762) (lf 33065618582) (lf 33065618582)) (node (lf 6237280849675981850) (lf 12943191204884) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 214327)) (node (node (lf 30241275545) (lf 41441310) (lf 30241275545) (lf 30241275545)) (node (lf 30791799493) (lf 28486725716) (lf 30791799493) (lf 30791799493)) (node (lf 117349) (lf 12942926962724) (lf 117349) (lf 117349)) (lf 221561)))) (node (node (node (node (lf 75403) (lf 15415080173592) (lf 75403) (lf 75403)) (node (lf 91811) (lf 6768202486936606) (lf 91811) (lf 91811)) (node (lf 9816541705) (lf 28361955340) (lf 9816541705) (lf 9816541705)) (node (lf 29150759) (lf 16792828307492) (lf 29150759) (lf 29150759))) (node (node (lf 11278859) (lf 30115952736) (lf 11278859) (lf 11278859)) (node (lf 16103756350602) (lf 63532) (lf 16103756350602) (lf 16103756350602)) (node (lf 32132931275) (lf 23657996296) (lf 32132931275) (lf 32132931275)) (node (lf 16808995381) (lf 60913768) (lf 16808995381) (lf 16808995381))) (node (node (lf 9575653213214728) (lf 17474107535376) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 7933291059) (lf 12806282834998) (lf 7933291059) (lf 7933291059)) (node (lf 48663) (lf 15968188289036) (lf 48663) (lf 48663)) (lf 199949)) (node (node (lf 78361) (lf 17475181277208) (lf 78361) (lf 78361)) (node (lf 25819444404) (lf 34141699136) (lf 25819444404) (lf 25819444404)) (node (lf 32815701) (lf 16239850215460) (lf 32815701) (lf 32815701)) (lf 214345))) (node (node (node (lf 43324037) (lf 22591371304) (lf 43324037) (lf 43324037)) (node (lf 5299825683971458054) (lf 27421874206) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8177095005538440) (lf 31999213678) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31333140680) (lf 8177090283216934) (lf 31333140680) (lf 31333140680))) (node (node (lf 10342375949) (lf 13213483677712) (lf 10342375949) (lf 10342375949)) (node (lf 6589011471) (lf 13767280726062) (lf 6589011471) (lf 6589011471)) (node (lf 13040393801) (lf 12938357251084) (lf 13040393801) (lf 13040393801)) (node (lf 66973415) (lf 14320007159876) (lf 66973415) (lf 66973415))) (node (node (lf 28097979021) (lf 11565304664088) (lf 28097979021) (lf 28097979021)) (node (lf 15717393941) (lf 15417622970422) (lf 15717393941) (lf 15717393941)) (node (lf 111193) (lf 12942921195534) (lf 111193) (lf 111193)) (lf 215325)) (node (node (lf 15482395) (lf 47737884) (lf 15482395) (lf 15482395)) (node (lf 8471207455) (lf 17481623730248) (lf 8471207455) (lf 8471207455)) (node (lf 114335) (lf 16241729263666) (lf 114335) (lf 114335)) (lf 221525))) (node (node (node (lf 52236935) (lf 26220230710) (lf 52236935) (lf 52236935)) (node (lf 14103629349) (lf 34132786206) (lf 14103629349) (lf 14103629349)) (node (lf 14649952781) (lf 61974124) (lf 14649952781) (lf 14649952781)) (node (lf 8812479994762410) (lf 16243074062378) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10615537167) (lf 23391656976) (lf 10615537167) (lf 10615537167)) (node (lf 23802500775) (lf 24474840116) (lf 23802500775) (lf 23802500775)) (node (lf 30253879953) (lf 13490529011724) (lf 30253879953) (lf 30253879953)) (lf 32831085)) (node (node (lf 7121154581) (lf 12527378394136) (lf 7121154581) (lf 7121154581)) (node (lf 16791892478100) (lf 14043769247802) (lf 16791892478100) (lf 16791892478100)) (node (lf 56988313) (lf 22050523156) (lf 56988313) (lf 56988313)) (lf 200999)) (node (node (lf 10069198377858062) (lf 54041628) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25953394848) (lf 30118821966) (lf 25953394848) (lf 25953394848)) (node (lf 117411) (lf 16799538145390) (lf 117411) (lf 117411)) (lf 201065))) (node (node (node (lf 27022135943) (lf 26894727240) (lf 27022135943) (lf 27022135943)) (node (lf 31319216777) (lf 30108860456) (lf 31319216777) (lf 31319216777)) (node (lf 29715958413) (lf 8594763239398408) (lf 29715958413) (lf 29715958413)) (node (lf 34288291503) (lf 16380514589744) (lf 34288291503) (lf 34288291503))) (node (node (lf 7259957204161670) (lf 13213499424784) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 6589012497) (lf 27696077876) (lf 6589012497) (lf 6589012497)) (node (lf 6128983214411523092) (lf 23659044876) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33354305)) (node (node (lf 14592727393412) (lf 14039205845016) (lf 14592727393412) (lf 14592727393412)) (node (lf 11052161375425562) (lf 13769696645184) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 128733) (lf 27956125716) (lf 128733) (lf 128733)) (lf 219451)) (node (node (lf 25946305169) (lf 6767377853209630) (lf 25946305169) (lf 25946305169)) (node (lf 28642216581) (lf 30097338464) (lf 28642216581) (lf 28642216581)) (node (lf 28625477) (lf 8597103459721252) (lf 28625477) (lf 28625477)) (lf 212349)))) (node (node (node (node (lf 99987) (lf 83484) (lf 99987) (lf 99987)) (node (lf 24337795717) (lf 12803060560926) (lf 24337795717) (lf 24337795717)) (node (lf 14112033289) (lf 14521860114452) (lf 14112033289) (lf 14112033289)) (node (lf 61197991) (lf 12942927487014) (lf 61197991) (lf 61197991))) (node (node (lf 53287563) (lf 99964) (lf 53287563) (lf 53287563)) (node (lf 6588487181) (lf 24204830766) (lf 6588487181) (lf 6588487181)) (node (lf 27836386959) (lf 49352712) (lf 27836386959) (lf 27836386959)) (node (lf 32943483573) (lf 61921342) (lf 32943483573) (lf 32943483573))) (node (node (lf 28089589389) (lf 20432566296) (lf 28089589389) (lf 28089589389)) (node (lf 25146780339) (lf 13218599698486) (lf 25146780339) (lf 25146780339)) (node (lf 111303) (lf 16236615334924) (lf 111303) (lf 111303)) (lf 213265)) (node (node (lf 9857674860046344) (lf 41434140) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8740697655) (lf 27701320776) (lf 8740697655) (lf 8740697655)) (node (lf 32815645) (lf 16240118650918) (lf 32815645) (lf 32815645)) (lf 216397))) (node (node (node (lf 51714693) (lf 51207214) (lf 51714693) (lf 51714693)) (node (lf 31052354215) (lf 27690310686) (lf 31052354215) (lf 31052354215)) (node (lf 104011) (lf 28369307684) (lf 104011) (lf 104011)) (node (lf 29153899) (lf 12117461196842) (lf 29153899) (lf 29153899))) (node (node (lf 27552717451) (lf 6766276462525456) (lf 27552717451) (lf 27552717451)) (node (lf 8468585999) (lf 14179597589550) (lf 8468585999) (lf 8468585999)) (node (lf 10891858449) (lf 12939162560524) (lf 10891858449) (lf 10891858449)) (node (lf 31780457) (lf 16245763135568) (lf 31780457) (lf 31780457))) (node (node (lf 6203464102779016) (lf 11977621527576) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 25414690453) (lf 34139077686) (lf 25414690453) (lf 25414690453)) (node (lf 23374361) (lf 13494287632398) (lf 23374361) (lf 23374361)) (lf 210207)) (node (node (lf 49100435) (lf 24995984412) (lf 49100435) (lf 49100435)) (node (lf 17062194735) (lf 14595942033484) (lf 17062194735) (lf 17062194735)) (node (lf 30257029793) (lf 54607952) (lf 30257029793) (lf 30257029793)) (lf 221527))) (node (node (node (lf 52252295) (lf 26221279290) (lf 52252295) (lf 52252295)) (node (lf 6587435529) (lf 44062760) (lf 6587435529) (lf 6587435529)) (node (lf 5984586550283113484) (lf 28371417156) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248164) (lf 23936918576) (lf 62248164) (lf 62248164))) (node (node (lf 21378702983) (lf 12388864649232) (lf 21378702983) (lf 21378702983)) (node (lf 32124526247) (lf 7472305203609652) (lf 32124526247) (lf 32124526247)) (node (lf 15421267873936) (lf 6203738284902412) (lf 15421267873936) (lf 15421267873936)) (lf 33355375)) (node (node (lf 4974933053048890372) (lf 7472301445513240) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8470160935) (lf 14593525065786) (lf 8470160935) (lf 8470160935)) (node (lf 63069) (lf 12942117458964) (lf 63069) (lf 63069)) (lf 216365)) (node (node (lf 21650812559) (lf 58769436) (lf 21650812559) (lf 21650812559)) (node (lf 102083) (lf 27681419342) (lf 102083) (lf 102083)) (node (lf 118435) (lf 8174203796737060) (lf 118435) (lf 118435)) (lf 203119))) (node (node (node (lf 22722974341) (lf 17482178690124) (lf 22722974341) (lf 22722974341)) (node (lf 15965644998792) (lf 22581145640) (lf 15965644998792) (lf 15965644998792)) (node (lf 7754883078391948) (lf 42012680) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 16455422287022) (lf 46693426) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 2285640201) (lf 27418204176) (lf 2285640201) (lf 2285640201)) (node (lf 8737020433) (lf 28501387316) (lf 8737020433) (lf 8737020433)) (node (lf 32939281045) (lf 23927481356) (lf 32939281045) (lf 32939281045)) (lf 32817729)) (node (node (lf 14430743) (lf 14176645848088) (lf 14430743) (lf 14430743)) (node (lf 25416263339) (lf 8950875086690368) (lf 25416263339) (lf 25416263339)) (node (lf 108235) (lf 15968190386196) (lf 108235) (lf 108235)) (lf 215361)) (node (node (lf 13215790084240) (lf 7190002638284830) (lf 13215790084240) (lf 13215790084240)) (node (lf 8036632260609156) (lf 66649212) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64344805) (lf 43023396) (lf 64344805) (lf 64344805)) (lf 221565))))) (node (node (node (node (node (lf 75397) (lf 42803216) (lf 75397) (lf 75397)) (node (lf 18979) (lf 8949221255833630) (lf 18979) (lf 18979)) (node (lf 54366919) (lf 35694088) (lf 54366919) (lf 54366919)) (node (lf 62245541) (lf 32792176676) (lf 62245541) (lf 62245541))) (node (node (lf 27022144137) (lf 28505339988) (lf 27022144137) (lf 27022144137)) (node (lf 6320051723) (lf 50364460) (lf 6320051723) (lf 6320051723)) (node (lf 106063) (lf 12941309003784) (lf 106063) (lf 106063)) (node (lf 64349875) (lf 14318930796594) (lf 64349875) (lf 64349875))) (node (node (lf 10884489743) (lf 28491950096) (lf 10884489743) (lf 10884489743)) (node (lf 25950507665) (lf 47249460) (lf 25950507665) (lf 25950507665)) (node (lf 8600133718083732) (lf 27954028556) (lf 8600133718083732) (lf 8600133718083732)) (lf 204035)) (node (node (lf 48050839) (lf 30104666136) (lf 48050839) (lf 48050839)) (node (lf 12944407090330) (lf 14594330372160) (lf 12944407090330) (lf 12944407090330)) (node (lf 128667) (lf 8600949602963476) (lf 128667) (lf 128667)) (lf 202053))) (node (node (node (lf 5511685) (lf 51199006) (lf 5511685) (lf 5511685)) (node (lf 15692244011682) (lf 13215377424414) (lf 15692244011682) (lf 15692244011682)) (node (lf 28104298121) (lf 28363014180) (lf 28104298121) (lf 28104298121)) (node (lf 8671741968485542) (lf 25276480550) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 53302923) (lf 7469551592681488) (lf 53302923) (lf 53302923)) (node (lf 6588484109) (lf 12805208044590) (lf 6588484109) (lf 6588484109)) (node (lf 8389164252632206) (lf 13494286059528) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32943220916) (lf 32811051116) (lf 32943220916) (lf 32943220916))) (node (node (lf 28093784719) (lf 7469964983286808) (lf 28093784719) (lf 28093784719)) (node (lf 8527424343074466) (lf 14043233425462) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 108183) (lf 11291506264078) (lf 108183) (lf 108183)) (lf 211225)) (node (node (lf 11015690987656) (lf 22556) (lf 11015690987656) (lf 11015690987656)) (node (lf 8740695583) (lf 30117249096) (lf 8740695583) (lf 8740695583)) (node (lf 49759) (lf 16240655521834) (lf 49759) (lf 49759)) (lf 216399))) (node (node (node (lf 69127) (lf 47269428) (lf 69127) (lf 69127)) (node (lf 8104935923207842) (lf 14589766969374) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 54367883) (lf 14526162438192) (lf 54367883) (lf 54367883)) (node (lf 62248651) (lf 44596266) (lf 62248651) (lf 62248651))) (node (node (lf 27418237578) (lf 6344751189086224) (lf 27418237578) (lf 27418237578)) (node (lf 8468059663) (lf 15416548180014) (lf 8468059663) (lf 8468059663)) (node (lf 28105874065) (lf 11291505739788) (lf 28105874065) (lf 28105874065)) (node (lf 32831035) (lf 16799277049964) (lf 32831035) (lf 32831035))) (node (node (lf 39660179) (lf 24199063576) (lf 39660179) (lf 39660179)) (node (lf 25414683285) (lf 13219136569402) (lf 25414683285) (lf 25414683285)) (node (lf 23368217) (lf 16792822540302) (lf 23368217) (lf 23368217)) (lf 220447)) (node (node (lf 19528687039508) (lf 25801293852) (lf 19528687039508) (lf 19528687039508)) (node (lf 42966744112) (lf 53540940) (lf 42966744112) (lf 42966744112)) (node (lf 15491736379552) (lf 31187877992) (lf 15491736379552) (lf 15491736379552)) (lf 211297))) (node (node (node (lf 9808650761) (lf 15419385626688) (lf 9808650761) (lf 9808650761)) (node (lf 22726658697) (lf 25008567336) (lf 22726658697) (lf 22726658697)) (node (lf 27567950477) (lf 16799283079276) (lf 27567950477) (lf 27567950477)) (node (lf 122479) (lf 31184703536) (lf 122479) (lf 122479))) (node (node (lf 27824823947) (lf 25002275856) (lf 27824823947) (lf 27824823947)) (node (lf 12118160657550) (lf 13768086032436) (lf 12118160657550) (lf 12118160657550)) (node (lf 108227) (lf 12941578488844) (lf 108227) (lf 108227)) (lf 34291178718)) (node (node (lf 28628560517) (lf 7191376222523416) (lf 28628560517) (lf 28628560517)) (node (lf 33065624742) (lf 48820282) (lf 33065624742) (lf 33065624742)) (node (lf 63051) (lf 8315626333429780) (lf 63051) (lf 63051)) (lf 219445)) (node (node (lf 15277104901262) (lf 66649116) (lf 15277104901262) (lf 15277104901262)) (node (lf 5840189336398889988) (lf 55636052) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124579) (lf 8315216164049956) (lf 124579) (lf 124579)) (lf 211321)))) (node (node (node (node (lf 75399) (lf 12528862129176) (lf 75399) (lf 75399)) (node (lf 84643) (lf 12528182651934) (lf 84643) (lf 84643)) (node (lf 8106588688450694) (lf 25268633096) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8601235784829092) (lf 15968194580516) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 7048439728771718) (lf 30107562080) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31590276779) (lf 55617580) (lf 31590276779) (lf 31590276779)) (node (lf 6020121941324106766) (lf 12941577440264) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8813030826419378) (lf 96318) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9575649051678728) (lf 37812240) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 13217941770384) (lf 6768205708162102) (lf 13217941770384) (lf 13217941770384)) (node (lf 45591) (lf 25269664780) (lf 45591) (lf 45591)) (lf 206089)) (node (node (lf 48053911) (lf 39909400) (lf 48053911) (lf 48053911)) (node (lf 8809037429298330) (lf 15418965147712) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 25475661) (lf 43073572) (lf 25475661) (lf 25475661)) (lf 206151))) (node (node (node (lf 18106885) (lf 44123688) (lf 18106885) (lf 18106885)) (node (lf 85543) (lf 13765133242398) (lf 85543) (lf 85543)) (node (lf 31327621769) (lf 28374548560) (lf 31327621769) (lf 31327621769)) (node (lf 12673603213496360) (lf 16243073013798) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10342373899) (lf 10877012555792) (lf 10342373899) (lf 10342373899)) (node (lf 10562739784406028) (lf 13217524908078) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 10892384841) (lf 16380504103944) (lf 10892384841) (lf 10892384841)) (node (lf 31254071) (lf 31724722238) (lf 31254071) (lf 31254071))) (node (node (lf 28089588361) (lf 10878110940184) (lf 28089588361) (lf 28089588361)) (node (lf 92725) (lf 14592988194870) (lf 92725) (lf 92725)) (node (lf 102039) (lf 12941310576654) (lf 102039) (lf 102039)) (lf 220441)) (node (node (lf 14864921995400) (lf 24190674972) (lf 14864921995400) (lf 14864921995400)) (node (lf 8471211567) (lf 34143796296) (lf 8471211567) (lf 8471211567)) (node (lf 115423) (lf 46743602) (lf 115423) (lf 115423)) (lf 214357))) (node (node (node (lf 37556871) (lf 15417633194038) (lf 37556871) (lf 37556871)) (node (lf 86569) (lf 15414401744926) (lf 86569) (lf 86569)) (node (lf 14651005509) (lf 108220) (lf 14651005509) (lf 14651005509)) (node (lf 62772907) (lf 13494294972458) (lf 62772907) (lf 62772907))) (node (node (lf 6316368399) (lf 12801165252624) (lf 6316368399) (lf 6316368399)) (node (lf 14914706983) (lf 45676590) (lf 14914706983) (lf 14914706983)) (node (lf 30253882057) (lf 42014732) (lf 30253882057) (lf 30253882057)) (lf 66975419)) (node (node (lf 7400970914441363) (lf 7893826718952472) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 12943601780884) (lf 13768892387386) (lf 12943601780884) (lf 12943601780884)) (node (lf 56994457) (lf 16789066016788) (lf 56994457) (lf 56994457)) (lf 207141)) (node (node (lf 81439) (lf 26875039772) (lf 81439) (lf 81439)) (node (lf 50690208) (lf 17482160601164) (lf 50690208) (lf 50690208)) (node (lf 120549) (lf 31717382206) (lf 120549) (lf 120549)) (lf 221537))) (node (node (node (lf 20573393543) (lf 17480969944128) (lf 20573393543) (lf 20573393543)) (node (lf 23800924809) (lf 27424495656) (lf 23800924809) (lf 23800924809)) (node (lf 31867642573) (lf 11014210853896) (lf 31867642573) (lf 31867642573)) (node (lf 34288293551) (lf 14318930272304) (lf 34288293551) (lf 34288293551))) (node (node (lf 27829026447) (lf 7261194137665552) (lf 27829026447) (lf 27829026447)) (node (lf 16378768215182) (lf 14042963941428) (lf 16378768215182) (lf 16378768215182)) (node (lf 15725791765) (lf 11701117801484) (lf 15725791765) (lf 15725791765)) (lf 33356385)) (node (node (lf 14588969297028) (lf 13764327936024) (lf 14588969297028) (lf 14588969297028)) (node (lf 16929599868054) (lf 17479744679994) (lf 16929599868054) (lf 16929599868054)) (node (lf 114397) (lf 8597238751192084) (lf 114397) (lf 114397)) (lf 219447)) (node (node (lf 25946308241) (lf 21237880862) (lf 25946308241) (lf 25946308241)) (node (lf 28641168005) (lf 58781792) (lf 28641168005) (lf 28641168005)) (node (lf 28627557) (lf 12116655890468) (lf 28627557) (lf 28627557)) (lf 199555)))) (node (node (node (node (lf 83595) (lf 42807320) (lf 83595) (lf 83595)) (node (lf 7125357093) (lf 7471889933956126) (lf 7125357093) (lf 7125357093)) (node (lf 14112034313) (lf 55384076) (lf 14112034313) (lf 14112034313)) (node (lf 62771943) (lf 8601226628356132) (lf 62771943) (lf 62771943))) (node (node (lf 37558923) (lf 83576) (lf 37558923) (lf 37558923)) (node (lf 16105366963338) (lf 66649132) (lf 16105366963338) (lf 16105366963338)) (node (lf 32132931271) (lf 12942919622664) (lf 32132931271) (lf 32132931271)) (node (lf 16271059509) (lf 61962348) (lf 16271059509) (lf 16271059509))) (node (node (lf 19499129481) (lf 17474107537424) (lf 19499129481) (lf 19499129481)) (node (lf 7395894803) (lf 8949636793922614) (lf 7395894803) (lf 7395894803)) (node (lf 36375) (lf 16243066198028) (lf 36375) (lf 36375)) (lf 203021)) (node (node (lf 19244814706696) (lf 17475181279256) (lf 19244814706696) (lf 19244814706696)) (node (lf 50428602) (lf 25802371136) (lf 50428602) (lf 50428602)) (node (lf 24422941) (lf 12116950016038) (lf 24422941) (lf 24422941)) (lf 211277))) (node (node (node (lf 51712645) (lf 99884) (lf 51712645) (lf 51712645)) (node (lf 24607806119) (lf 14040011151390) (lf 24607806119) (lf 24607806119)) (node (lf 8177644761352328) (lf 32804520052) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31333140648) (lf 8599302751428646) (lf 31333140648) (lf 31333140648))) (node (node (lf 10346570253) (lf 37763088) (lf 10346570253) (lf 10346570253)) (node (lf 14911036971) (lf 13767281774638) (lf 14911036971) (lf 14911036971)) (node (lf 10892382737) (lf 7328126371634188) (lf 10892382737) (lf 10892382737)) (node (lf 66973367) (lf 15969274613828) (lf 66973367) (lf 66973367))) (node (node (lf 28093784713) (lf 39868440) (lf 28093784713) (lf 28093784713)) (node (lf 15717386773) (lf 8952248134058038) (lf 15717386773) (lf 15717386773)) (node (lf 25473621) (lf 49355790) (lf 25473621) (lf 25473621)) (lf 217373)) (node (node (lf 41760403) (lf 14043757704220) (lf 41760403) (lf 41760403)) (node (lf 17062196783) (lf 27702369356) (lf 17062196783) (lf 17062196783)) (node (lf 115297) (lf 96416) (lf 115297) (lf 115297)) (lf 210263))) (node (node (node (lf 43851399) (lf 13426116558906) (lf 43851399) (lf 43851399)) (node (lf 6587436553) (lf 21238968350) (lf 6587436553) (lf 6587436553)) (node (lf 5984586550283113540) (lf 64071284) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 121453) (lf 16380513016874) (lf 121453) (lf 121453))) (node (node (lf 4865508142411944966) (lf 11976547785744) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23802500751) (lf 12531135441972) (lf 23802500751) (lf 23802500751)) (node (lf 14390073069712) (lf 16239308101644) (lf 14390073069712) (lf 14390073069712)) (lf 32828013)) (node (node (lf 11416121877) (lf 7471889128649752) (lf 11416121877) (lf 11416121877)) (node (lf 8597930391455892) (lf 27697650746) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 15422343712920) (lf 12941312149524) (lf 15422343712920) (lf 15422343712920)) (lf 208167)) (node (node (lf 10069198377856014) (lf 27680349212) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 35395) (lf 54063182) (lf 35395) (lf 35395)) (node (lf 120551) (lf 6203878945082404) (lf 120551) (lf 120551)) (lf 207209))) (node (node (node (lf 20573393541) (lf 53577292) (lf 20573393541) (lf 20573393541)) (node (lf 12117354301576) (lf 44101672) (lf 12117354301576) (lf 12117354301576)) (node (lf 31863442061) (lf 11291504691208) (lf 31863442061) (lf 31863442061)) (node (lf 34288279215) (lf 16792831453232) (lf 34288279215) (lf 34288279215))) (node (node (lf 7259959083474570) (lf 7472850127589392) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8737021457) (lf 14180402895924) (lf 8737021457) (lf 8737021457)) (node (lf 6128982939130169364) (lf 12942920671244) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 33342017)) (node (node (lf 14592728181380) (lf 14039206893592) (lf 14592728181380) (lf 14592728181380)) (node (lf 11056284949046314) (lf 13769697693760) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 113307) (lf 31714236436) (lf 113307) (lf 113307)) (lf 209815)) (node (node (lf 30241272465) (lf 23395327006) (lf 30241272465) (lf 30241272465)) (node (lf 8036632798268098) (lf 17484844955744) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722629) (lf 23933772836) (lf 30722629) (lf 30722629)) (lf 213919)))) (node (node (node (node (lf 6836920372497540) (lf 99868) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 30783394469) (lf 12803061609502) (lf 30783394469) (lf 30783394469)) (node (lf 14114132489) (lf 14523470733332) (lf 14114132489) (lf 14114132489)) (node (lf 62770887) (lf 8174891259944998) (lf 62770887) (lf 62770887))) (node (node (lf 40705675) (lf 66684542) (lf 40705675) (lf 40705675)) (node (lf 14642600491) (lf 12392891181102) (lf 14642600491) (lf 14642600491)) (node (lf 32132404879) (lf 27952979976) (lf 32132404879) (lf 32132404879)) (node (lf 32946899156) (lf 62446654) (lf 32946899156) (lf 32946899156))) (node (node (lf 21647138441) (lf 20433614872) (lf 21647138441) (lf 21647138441)) (node (lf 24609384083) (lf 8950049110786102) (lf 24609384083) (lf 24609384083)) (node (lf 126681) (lf 8316999649232908) (lf 126681) (lf 126681)) (lf 216337)) (node (node (lf 19253271211016) (lf 21237873692) (lf 19253271211016) (lf 19253271211016)) (node (lf 8740697647) (lf 14183087250504) (lf 8740697647) (lf 8740697647)) (node (lf 59095765) (lf 12117486886954) (lf 59095765) (lf 59095765)) (lf 218445))) (node (node (node (lf 43330181) (lf 13218341486644) (lf 43330181) (lf 43330181)) (node (lf 24607805063) (lf 14177450105886) (lf 24607805063) (lf 24607805063)) (node (lf 20748875) (lf 28369308710) (lf 20748875) (lf 20748875)) (node (lf 28628523) (lf 8315629286219818) (lf 28628523) (lf 28628523))) (node (node (lf 27552717445) (lf 21244165136) (lf 27552717445) (lf 27552717445)) (node (lf 14911036943) (lf 28499814446) (lf 14911036943) (lf 14911036943)) (node (lf 13040392721) (lf 7328538688497676) (lf 13040392721) (lf 13040392721)) (node (lf 31779433) (lf 16383202090064) (lf 31779433) (lf 31779433))) (node (node (lf 7329364009621640) (lf 11977622576152) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 32932981427) (lf 24460193846) (lf 32932981427) (lf 32932981427)) (node (lf 25473609) (lf 14318921359374) (lf 25473609) (lf 25473609)) (lf 213279)) (node (node (lf 49100427) (lf 14044563013660) (lf 49100427) (lf 49100427)) (node (lf 17062194719) (lf 30118297676) (lf 17062194719) (lf 17062194719)) (node (lf 30255981217) (lf 60899432) (lf 30255981217) (lf 30255981217)) (lf 210267))) (node (node (node (lf 6977933276680327) (lf 17480968371258) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14105727525) (lf 23397948456) (lf 14105727525) (lf 14105727525)) (node (lf 5984586549879670796) (lf 31193921640) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 31871060172) (lf 49373232) (lf 31871060172) (lf 31871060172))) (node (node (lf 23529857679) (lf 12388865697808) (lf 23529857679) (lf 23529857679)) (node (lf 32124526223) (lf 25817022516) (lf 32124526223) (lf 32124526223)) (node (lf 43603) (lf 22048425996) (lf 43603) (lf 43603)) (lf 33349183)) (node (node (lf 24333593235) (lf 25809682456) (lf 24333593235) (lf 24333593235)) (node (lf 10915272581735446) (lf 30113579066) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 47643) (lf 8315214016566292) (lf 47643) (lf 47643)) (lf 216367)) (node (node (lf 7821947101064334) (lf 30096277532) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 104131) (lf 17482429034574) (lf 104131) (lf 104131)) (node (lf 124651) (lf 6204153822991396) (lf 124651) (lf 124651)) (lf 205711))) (node (node (node (lf 27022135941) (lf 54085198) (lf 27022135941) (lf 27022135941)) (node (lf 15966585310344) (lf 17477328762920) (lf 15966585310344) (lf 15966585310344)) (node (lf 8317833031813260) (lf 25274945544) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 17486886575278) (lf 27963990066) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 6581132813) (lf 14038132103184) (lf 6581132813) (lf 6581132813)) (node (lf 8737018385) (lf 14592719759412) (lf 8737018385) (lf 8737018385)) (node (lf 8600134121530564) (lf 12943189107724) (lf 8600134121530564) (lf 8600134121530564)) (lf 31769153)) (node (node (lf 14433815) (lf 7895888303269912) (lf 14433815) (lf 14433815)) (node (lf 25416263323) (lf 27699223616) (lf 25416263323) (lf 25416263323)) (node (lf 128723) (lf 16243068295188) (lf 128723) (lf 128723)) (lf 219457)) (node (node (lf 15414813339792) (lf 7471477617092638) (lf 15414813339792) (lf 15414813339792)) (node (lf 8036632797480068) (lf 34124396664) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196997) (lf 26349701156) (lf 61196997) (lf 61196997)) (lf 211867))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaba039818c2d60b1803d817cb6a0c783760f3605b0d99ffd815c16a0e260532208b11813c2b62cb8d2e7d946cf2d79f2d1b2c6ca29886cd812c30e811ca9e0d460432ba8aee1c5603f26fa03b34989e97e1cb6a7e160372ce8a923499fa580ccb5e807602f24d81ed7e6caee2b79f9980ac10678360277828fd17fdc0ee037803d3b5c35a0d480667fd46bf1af86f31bc8ed63b9cfee3b9602326f87c62784ed33ff8ed1807caa62e2601b337a0153dbcffe3db8a31805cd6235a8bd53d3cfc63d360130ab8d267dc600f032833d802c2ae0cd600705a99ad769cd5a769600318a9dc1281c2d22815fff0aa838d7fec0ca0cc444f300844d76acb6a76a5ff72da9ff602783c97fdcb6a7e79f420db803d29fca7e2608b717fcca562989da97fbc6261b45ef72729ef53a3cf023a35feb2d089a62e15fe73a086be3b6cfd63b64e573f58e55372cb660f08b0e3725fe33668d962f55fdf01c82da7f6c02a0644d1f2748d963475ceb1659ce9375cb663678dd57f5c1c22525fd32728b462815fcf2728a0527fc7d627f5fcb2fd8cb97f1c9ca27f5fc30d9838d7efc38e7eece663945fb70d882f67d383a57ecddc60cd41230bd9f79047c11e00181217ebccde33a8bd57eac0ca2115fa70ab9f6726f9f657e8c62a7425f9f2da9f9b0c783c17dcca7a26f9f717e5cf9a3bf5f9332485297e3c1fa0e25f8b18e86d17e1c31e76a5f830da8d8e2d682fe18a87621bc8ee63fb8e7e0e95f7f20388713facfee3fa5f7b2d687420da83a57ddc60a1e94f5b3d68fee3c94f5f3f58f5d7dcc9ea0cd9f6f3d68fee3945f6b2d98dc97d9c9ea3d78fd639a838d7d8c30e0d45f5f3e68e89399cfee3995f5b0c39f5735b86d17d4c36276b9f4f0e38e7b39e8ffe3985f4b0c19da97d1c8062115f430dc83c110cc05e10c5f3f2d187d62805f3b2a4833d7cdc88e7784ccb04d85c23324c4b3128c462995f333278cf57cbcd9e7cacd6e3725ed31088c4a7b45f2701c81917c8cc1227e8d4d7c7cbf631b5f1b2fe8c6d7c5cbf632f419710981957c4cc0632e5f0f36f8cd57c2c2360605f07324819704d852d052c14a2c4418f063800a0655edf2eb8cb9242cc42327890a12646c710a8d161b19ede1255e872e89e857c0cbf630e84da31b5e7f10a9e7d7bfcc123505efb16d8c3a1369ea179fc2961a29e7d7bdcb3e2815eef0509eed7bcc0820ba48cf2c4813a23381913c5cf8a3c55eef16b852923cc8d223c8b117bac29601c82d97b9c7ae27787cd7b8c42a2eb8bbe1269edf00786597b6ca9a2995ed702089fa0ba5ed302e84957b3cc8632e5ecb0df837a00f4e2b3f88e29380ce020004e0b38280017b1cc0e32e5ec31e1872d1ffc7b623b87fd7afc7ae2fb89de1f44ec3107807e1a38459397cfde3b04e173858e5d7aecb062405eb71ed87fd7acc0ba2995eaf30b8c6d7aac41e01d84497a9c41e1135ea302b84917a7c48a123801a2eb853179cc41e79c4ea73f78ea57a6c41e305844d250c7ba02c894230f881d323cc8a3238b11121cbd600f84862f5803e35c9e970c886d97a4c41e3058d0e116800e1944eb73f88eb53f2c4ca10785aa7a484522e68b9e3f25e93001800a1248bae14a5e8f3248cb97a2c7b60218c1a1fd5e872ef8cb97a0c7b60218c1a1fe4eb33f78eb1381cc9232f4c5b3a98e063e98c593f2c492242c01a14a48ff2428ae623f4f0f3f28f0d79fcd0e1955e7b107808630684513a5cfca3a55e77329814e14b5e733058d0e195800e1165e6f0508ccb3278529330ccc22e78cc979ac41602685861195e6738d9e633ff8e79797cc2e31a5e5b2ff8c6907cca323a08fd63dc41ef07b801a07c5e57528921a06897ad793de5679391fa2579205795d1f25cd89665ce5e533768df65ca521346e921234c9225793c97a25b976d792d1ba4a480ca5735e4335f9e41791c0963098465790cdae5fc5e3f13f84ee3008c6978ec14e2c45e373438bfa34f594735f994531dcb5e2a889aa2e14c7331d8b9a31c5e3317b927578bcb5e2728a96299591312c84a26445e2b2d7898a2208949789c1360605e233278cf9754c7927545e1f3288529344ca662c48d122f58d9a35d5e1b76f83ce21dc37200f486b21d8a3a21a5e173268c962c45e132aa8355783caaa0d65e0b3fb8f59781cb2e2799e030e29dff3d78fd639a5dfb3998fee3e45df721f88b177cc88e2555def2a88b5e2649de22b98b8177ac2d20d55de72d8880e22089862525de32039ddf2d789922525ddb3678dcd775cb5e2678b422e05dd32d98d6e3678dd61718719773cd9e3468655340cc9e14c4cff3408bae33f5dcb0cf9dc739e8ffe3935dc30d986f10d7cca62c4434f0d78a420d347131c0814a14b470f1c48b0e1c35dbf0c4836e0f35dbb3368cde07a5db7172849976ccbfa31a5daf2d683622ac5dab0dd83c1769c62a1af5da318a86712acc74e7674a1326f8a122ac89e9767c2fe0e9413b04c813a2c45d9b2f18b9e01f8459765c2961945d931038431) (ReplayFast.packedGroup 6 0xe861ef3218cbd781ca9678161eb02984f1879ca5a255619305aa191878c77283361df0bd81a20cca1db3958f49875c12e06261d329883c17dbdf6e27a61cf0ac9f6e87161cb2a88b89871cb2a0ac8d3227a61c30c79f5586fc7c20a88a010cfca8e3488a0e1f0833e21161bb2c1890586dcd6e37161b33ce8e6d86bc09e0454fe30688fe186ac116869c01e0b661a33679f69867cf4e3a1619b01b806223f619723d807a1fe61932cd8e663cc838a863cad222c618b01c8181861c8862f56183146871985fc0fe1f7886585ec3760f36177019811585cc02a0b6616f2ec8d3d3d6cf5a278613f0c5a13d3d2ce823d28fe10cfca2e0cf616b785893e22461672038949858c2fa0cf615f201891d856c06e1fc615777a8115854c12e0644fff0c88ffd852e14a3d55e032ce82ae780a039853c2f60d883a1852de620e861473ce8f61839cb261f1a0e627961430c4803d84fc63e0a7613b30487f5353c8822514d473538ba235161372b4891d84cc3120a75e9f2cd82ae80287c67a7612f35b9f69847caa22e060ff2a482ae80e9f6f7db83317a5c46e1b6447711d9e95822cb3e2a58b817ffcc9e14b5fb70218c1a116491b21f89197e9cb228495f6718e86c97c3c0821fd5e9f7db89e5231c8c62c45e472d08b81786c80e2185e072cf8b8977ac06601b8a0176dc0aa299591301f8a093ffc31600f4fef3d08f2d3f8cb528474fdf2a7a0fd3f5cb2e7d94fc72d69fb53f0cb2e7e94fbf2da9e193ecc9be7814fa32ce9ffd3e6cc227c345f317ca08929fcb4e29f44332fc84313e2c4267a7490b1098909322cc8a32e4f8712b99113e0c4b67914f7f2a79de90eacb5a0ea4f7b1089db518dc41a18d44671048465144c416144451710585151f2c7ae1f247cf1eb87cd1f4c7ae1f449ef26f89ed10dc40e10d491f2d4891d27ac9be27a49e326f89e10eccb5a0ec43a32d683a10ebcb5a0eb49272d48925246cb5224649232d4892139ccf9a39c4e0b3f88e093c2cfe23c24f3b3f18f393aecfc63ae4e3f3f18e3d384cfd63844ecb3f58ec93c7cfee3c74f333fb8f313b1cfee3b14f733ff8f710a2cffe0a24ee33ff8ee13bbceee3f04f773bb8fb13c6ceee3c6480b3e28809387cf8a3874e4b3ef8e492e5cfde2e54e033f78e012e5cfa22e54adb3e18ad93dccf7e2b64f1f3e08ad928ccf7628c4e473de8a31384cf7228c480b3c788090a2ce460a240033848001383ce0e000446b104846984ac2fe0e9cb5a0e961272a18b732d38b7127fca9a2d189fd848c3060f04ab32d68ab17facb5e7fa5f432da9f411b1cc461b15ebf0169ebd7bbc4267bb5ea31089ea1332c4263325e731a19e717a4c6867a45e1f1099e1d776cb667765df32d89df1773c42a7734d031098d01116c41e116445710784551fbc7b61fb47fb1ed87f91c4c4261c4429f275829d114c41e114444b1078449125c422125449b1088499148c4261484b8f2d78b8d2e2cb5e2e24b872d78b852e0cb5e2e044931088491123c422123448b1088489283c9ca2834a032728a01282c9ca28248931ef88911fcc7b61fc47f71ed87f5252cb622524b932d78b91207c7ba20745331098531149c426149452f109852d14ac42614a494f2d8894d251cb6225149532d88951255cb622554dc72d98dc5373cb66373465710a8655196c42a196465310a8651193c42a1935d9710a9d950f2cb6a0f243bf2da83bd0f0cb6a0f043c72da83c5374cb6637460f72a8a0f5347cd623475f071099f057bec4227be5e771099e75775caa27755dbf2da9dbd0f3cb6a0f3611f0e88ad2247611b2208901845c06204461132ec8c6d843c2fa1b0610b2d8880e299610719b9bf5840cee639f60ff0d4835a0b09ff583ec31e1b45893277989183dcb5e2d0899e2e160f32ce9fc1837cd3283760ef3fd8f3f3e68f3d83ac30e0d560e73d68841809e02636060e306c81ba00f603b2a48b3a80e60df2ce9f65836c30676a60d77ef832d834cb4226288f57d2cb5e0f69f49812c2d281260cf2d682f60e960cb2cb82ae7f0444f107844d7e5c98e23d4f2b3f58f293a2ce8a7e5878d3c0e0ae1e34e773c08e75831cb2e0ab832e7ee9fc1830cd921d9a0017f5cb6a20389967f55f2b2da9f2905fc17e00f49e726f89e582fc16a0e460bb0aa8b2e34b9f7182dcb2e82cc2ae7dc60af3998ef582acc5654460572cda055829c41e1a85f670ad9f65828c2b60e360971a8a0961a9609f3a08eda1b0609b0bd8335767cb5a1df9d9d7cbcb667cb609701f8451824cb5a1dd9d9d823ce6638e4f673e68f65390cf023904f433ff8f41822c5fe4685f9301881810d0c4267e4432f0d08a1e0cb601f2d783da80760872b58aba0e360833958ef981fc9be29d82b634b8b2e27a49ff27289fd7cfc9ca7cf607b18e9f59774cd6e7748dd581dc1be102600b29ea00981cdc5e22999cd81bc4621b04ebf3f18ebd81ac2ae0e34a072728a05819cb3a0aa9ffe79bdfba0cd5dd33678376817871a7749e6d80ec9be)) (q (ReplayFast.packedGroup 6 0x1e7643f1ac829619659db915a43e6768546670643f152a43d915da2e708854272a550b002802a0b7534b001801e0b7519f467934a05a9509914dd5e726854a687644f0d28111912c022009a015911cc0e11464430f583c14dbc5c212351cb2628b81459d16605c81664725167459816e4db643f1569bc58c0e30239f55b756d8762501643b327819590dc5c290b620304ea18970bddfa0e45beb399a2016f4dbd270b853e6fa643316ca42f327852590ac0fa909c0e600f5baf12d9bad908c4de112641f0be9e6f2a19e6d906c02a0ba641704ea3ae0605d077419ad619b9bed904ca76813640f34ba025902cc0e7a94f7b01c82e92afcb3605c83950e6cc423de43870e18abe0e664072488ab62dc64031d79b498ffcdce3748d6a7f863fb07681ce00f63f701ea1d58fccfae31763ef108841e13d63eb01f8a0d8f9c07e0218a018f8cbb62f08cf98f7cbaa0048bce0b68d427f363db2e78cf98f5c49a35a8c4237163d33a18f4e3a08b5a06888063848ac72b1891d8f3ccee77663cb2a483358f0ca962cfa3c23439d968f163bf3018d41346dfc68ef9fcd345c64e3468d167da63c73508c1228063c37f39fc60a5a3bf02082d98eecaea2bb87198edddbe8ed83ce3ef8b0a20689498edca5e0c6894a223803d8eccb0a0f35f3f2a69f3d8ebc07201e8a01838c31283863ab3d38a318e9cbf613d60e383888770c483ca0f1831a21d40f38058dd1038c0f2038803d8e8c0768c9639f7f8a01b7daa01a373639b2c188f58e5c3760f163932908a5e21b638f3e59fa50c4c36e0c483c18e2cea21f261330dba1318e1c36a36386f18e0c31276a5b6781f82b66d9637f31780d63878fad79bc2aa2c89e6e8165da721f89213b7dda63b7a1f57dcc2b27dc637b2c18dcd8ddc37a19453f70be82f64fd62fb0bea2f9850c31a850637306f83c58d2cb428d2636f59f8d3256b5fb30ab8a7a0d89fb11bcc62a1d886f2769636b2668b8d8d9c1be0f263638748b8a8d7ca3e2908dc98d6d75e37697598d5e35648861d32bb8aea8749f698d5cdda48763533338dc58d3caa226a8b91809ca7680989e982ccb2e0bea0b18d2c9a62e363472a480ca85855d75028dda50355d35748dda5755da70bf9da589bc2b289b63432ef8cbd3b7df5e3b762e78b983b18cfcd326c161472c987c68515da71d89da5521cdf25215f732ca9f717ecc2fe7eca129877c806877633b3668dc53b3c9ea3b386718cdce9638b63332ba9f696d9cece76856832908b89553cd2a34995f54bfd2fe5a0954e71d568314d854e676554f15099ed4bfdbda4bf9bc54f9c5361549ca94f8c54673952ff14e99c13f6c07e3f4cc16116476f3f487821db94113f4d3e21dc954127bc9ee1d9877e4f94a1328496265a0876e5524a1327b954e1d893f127bc7761d7877a510482f1d89b65209ca824bf433b26f88263d58f6a7828f6e3858fd20ce882e360482b0bd9fb2833482726f8a1227b882a0ce8e4e3858f6e3f6882520ac82a20e8f6e3f38d81877c0ca877632f0bf82fa49652ff29d8a924bf4c372ab8c3330d8c3229952d729b8a7a29c92d58cad3062a197c58c9cc0e11663230be83358c7d7fe1df94ad8c6c7c627951bf34b91bd787c716787870d8c5c00a14a63133d78ff236c62fb0bd941d89bcb2a8be4f671f1a26d3b3cf663b3630f34b8d2a4c2630b0d98b3a0e45e03780951d8b4e2d221863070aa8335780de0249b63033998391780d50e8b19e024d362ff0bda1e23a08e568025e030f983f646893da54a9e0254942ef39c8ee90b8c2ee00382e18bec2fa34c9f718b1e2c6548614b30e84997e3c2f60d88a7a0ab8b2e7db89ea3d58f6a7988e767e383a1780c2f60d89e0280ea0fe07ea1498afe2be39862f701d81818bcc14200f62ef03a803d8bacc927b162e786789258b8cae62e062df39583318b6c13614a62d7029a1158b4c06e7ad62cf1ef8b118b2cc1634f48272098d818b1d52a37c95258b0ccee37462bf798a1f58aeca620f362b77f88dc58acc76a0ea62af01d84598aac60211b84f1318cc623198bd58a9cc862f562a335b8ce68a3629f36787158a6c5ca33e61f3068a1f22486297068821d8a4c1a20e8628f7f89f69878c36a8784ea33c68ea18a2cce63368bd58a1ca627da62831f182b63ec627f0ada0e589ec37207383bd767c36276762770d883a589cc81e2996147278a146230626f2c99df685189e189ac7c666a62673dc8f2d898cd8e3dc625f3989e623d0a1ff87f83a1896cbfa76ca2572ec8d41894cc121fb624f29da0dd892c12e060624720389452b3cace22e62430d8838d88fc5c6788623b21f8f7188dc07a1fc6233298835188bcb0a240622b2018919889c7fa3028901075c3ce072c1ca075803d3dec0ae3de4fe32018fe1888c1020d3621f0408359886ca3a2978355885cc1a7ad62130439e1178dc69e78d86b1883ca620d6620b0c18359881c9e6782a2033e48b7187fca2e24761fb1f0886d87dc7620daa12987ccad2) (ReplayFast.packedGroup 6 0x3d08f722888919895cb9a89565e32e98bca35065df95a8d2e5f4481712688163108955976cc4a1254d772ed8bca35da555498cba62ed8c6930ccc3231a4bbb2ea8bba31b4d671b686ca3598655453d262033914d885c086885485f2178c71975c07e8c9643f90f86a1974cb9e2e88da5973c29619565cb7a2a52579dc48a12380b631248572a59ef684e86ed1fdc85677a87f5230de762c448b722d8ab623065c714084ee30e9db1970e57e2e2447f11f86dd80fca7680f65bf3678719204ca3e29086d103ac81203a886d2efcb9e2ef8d418d0e3428ef65bb027811196dcb9e2ef8d3d96ccc1634165af1b286da0c5865596ac2f68a464879219aed969cd6e37465a3343a571967cc063028a0d8d0cba28d062632d6a261966cc9214965972d8880e7b663f305085d91ecc7b28fc61eb87a8501964d76a878969d833c76a833658f3519af1962e30e4a561eb87a8115961ccb205b88b9960d0a2429803d95fca3e868657b20381b595dc0a604665733058d4195bc94e255880e26e5e3b2d98d9e78e871995acd2634a95f9959c41e1a7497725d91f158bcd2e27a544314286f5504c74e1d0962d1d1d4121d19441958c00600281e1957caa22649f7d8d4cd528d462ef17c85fa52e619f21f81a20e89f3b867891d2b3caba2b35dc735c881678b406f2a88992203886221c806e8bb55c71d082f68339dc67ce55bb5718d2a34995b9571d5c634b9711956dd5e72a86e674565571ee89ce29963ef2ea8bba31aa3ed73cc6469555bd36f49cf2154853672d5cf373c854672065570c0829d88cca3e88c65530c280bd953c42a10886d51d1c7421d1644f21c88662ff9eb58cac9be2c98f1d3d6cf5a21062630daa2617a5c30e8875df335b830e7a541d30749df15a0c3c60f28aee5a0616707189968594b872a889922e1631b32c93d98c1c31e0f2624328e8b85254c1c633b8951509c99a2e18a3a290894a2c283bd467cb268c647471ce87465095167459919d7dccd327dc46f30da86f182fcb3682f61cf29ea1cd839c2fa8c1476729ca0e51d4c7521d9617f019a44d4f8c5364f849ef209a3291dbc76e36d89ed858ca9a85f49c72a4a161202cb22890428b27182891ecc7b220262d7135a2d5952cc2e7c7536f310936d472cb4247264430c1a4416ebcc9e6eb60b304da0b1908c06a90863670f7a365871ca7a87144331038431242c5c2242620729b8b1a881653b0c1a5391bbca961bb4fdb0f9a361347c69a3f6464b1928d1d951de2e8228932950cc3e33e60132cea011924c30e924653f0fc9e0594ec3d676a5edb2729ed985acb12051a1697e2cd6e7e265371ac869e3438d3d25ac87e25a653318387a994ad06e44e508b94a908a349909194bcbb62e98c6d94acd2e34a910d41bd0ee32c906d834c7b61efa0d1949ca962cf9fc5948c7b61ef8b4226988f5947c7b61ee8bb62e98aa226a8862219810a31b5bbb2d08b8964cc7b62f28ba62a78a027f182d235059231378451640d13e33490793e1d90264c8f866ee84ba648651b9459c921549c71945c5361519cd1943ce760e55c3f35ba50d6f8d9ea685853e675593364099326f884a670f6513138a4e9943c30e299650b7e99dfa81665070c786d9940c2b62cb9f513c0cf02832488f151855a722819668141b706d888e25246ef2cf8a011bac6ee2b586e93f0ca7a3f064ff30b8c962f564970508c9e9255f077c185d51ffc07a30287fd93ed5a25628de656664f31488526002a4f13e0d7de5fc8dde5fd434304d8341104c4123e062d7096a2d593dc0a6044644701da44593ccb9e11464ef04d852193acc02341c07611446373418635833c36a83364e730084e6938c06a11464df2459205936cc4212564d730e8495934c36680d56935a49455587c77258764cf0298495932d3ce4ee8de64f164c7310848d554c0ae12251a755481a246964c3029849192fc0a612254ff02480d550acdf253f54131d687521d194111d9c77e1d994295a4c7625a464bb310849111ac09611a57ef37a8dfe37d97ed92dc12e07964b337997e192bc14234064ab3178f773dd8ead929cc427a8633f0ada33d928c4be1309929927c0ba02b8949926cc927bb629b3218c4224da299925c5c614a4feb36387622ce836284a8e7e3998ee63fa83921bd854a36c5feb2a983ee7fa496b201896a24764932a983f20d463730f7a371923cd0e1945cff6ba9c021989cfd922c3ba1e96483920973625a976d921dc0a1989d01920c96225d973991fc7e623d647b2168bfe01b87f98a5c9668a5647727a9dfe815614729ca14591cc29204f803d91bc0ae8f5646b0c783de0f24d833568c56360646767b9bda1569ce5918c06e2ff885a1fd4cbf3038cbd82cc0760645baf16c8529645d10a429903282c903d641c01200b8181640d90612f84b21319901641d90613084aa64559076eb9905917dca670785367385a03327a2d9660da02765998182ad4ba82a9525916c94a33e59ff6fc9c8615099fd915c276))) (q (q (ReplayFast.packedGroup 6 0x37f9561103c18204c83bd0aec01a0028119058c1626ab9c2a19a9bf1058c1626b686666c0416319b8662746415f3798df248b415b006800a044400319b89de1038bee1eb815e10d815a0008e0e3c68e4a7af81720ae415b05681621f482b9057c9de1eb8e923a68e9e3808e4a3c582ba0579ebd9e3c00a114678b0c7a1b69e1cb0e0f367830f8a34d0ebc2fe0eb611f26aa11d9dfc3ee80c600f2a3a00d0e5c2ee0e5677b077831e35ba1b61b68ce67a8669f0fca03186ccf4279883629a754272cd9ef694982a21f0a1b20e14f1326694251f4cf121f4418b00c801606267772fe8d419dcc01e00a81e95ccc5ca0e68c4207ba3e233f8cfa7ca8b9e7f84def5cc97de37b97f55fbd7ee5ca8de65c557335cc97199dbe76253a676b0a483819d9e51e4466027356a0259d8d4ee37c94f19d7e75259c675b107842213b57872cd8b3a5e1675737c93c914cc14214c675337c966150ad4ee53a8de650a674f0f88c759d2c3768689dda298a4960f3674737c8dda5f967436dc9b421b99b5d9cfcdca28fa4730d68352027806691c673b01a8c0211567375808df2583673305085219cbc9d627282e9530d4c231595c99cacb3205a9bea8c267272f78c2620f8c5d3aacbe210487ca3c28ea9919e07e0ada2bb3da8e760e154d791994d585ae16a8ae63f3149a3f214b431b8f5a46e0c683cd281ca9e281408b2a68089328cca214b5c871429c858f1c62a73d5fd32a78b468f19fd19c8dbd670184b26ec671f6aa866a70364679c7a4661539a2d9c7c55a15499ed535dc22535a4659c6cc4a89c6717328852587fc2aa3f15e1b3d09e6287f49872619e199c4c2920b6670b272a7099c3e10a965a70b2748d4981bcd5a81b542707094260f88ae62bb894a29783bd9c1c3060f683c99c0c83a1f266ff0d98fd5329cca614a469f1a786a59beddce7da66f7063a0050c8c3221b466f30ab8fc59bbcd6e8b064073d09e629aa4a173a1a4063d38a1624961f30689e623d08dd2333a1f1504c02200b81e11d1d4121d154270f89425360ca8a360519f29c919d0ceca8e0ce64772cba475905c9ca90563df00da3dd8f4c96e8f466eb0bea06589fca7289f4fe325b8fe17a7ca7a7a7628329ca2818a3cd6e8a35f6f29e9f6d998e66223e66e72609755879e1e63744cab2218ca99b8cd325ae557b068819e55e554b1d387565524e8f0688e8e248615764f881a85554d715599c1464d19203294d59b7cc0201f8459536c7be1ed8905466d19a03294d99aeccee9ae57335cc8dde5cb66db5848dde58366d74c78dde4c866d35ed8dde5ec66cf263828116ac63a1c386ca16a879984dcf4279881a20eb83aa28ba1359b2c5ee4704b1b2a08b1995ec99695e66c778d85018b3c9ce8b362cb0d284fd1a7e2ca1a766c324188fe22089b59afdd8e72c853e73b656710aa5659aec1c6263962f220894d2c6cb1a58b4f133928f119adc972594655311ca5519acc0c20d560532d8a0511fac7ea28066af3c28fa99aac1a287ce1f228b89259a9ccee9a862b30daa2b19a8c882261a24558ae5a658a669f21fa1ff068a1fd901ce867988f4e3e3a4059a6d1d625c96b18acc19e8ac66971dd836284a620f28fa20d860deca860803d9a4c2ae27a60bb0bda0b99a3c01200d82d99a2dfce2838a9a7a266873029eb53bbc29601f82e93abceee3ab613b280a13a7f3668301f844999fc0d25715cf30af9cf1504c75a504667b2cd8fc511fc32211f667710a84261c3667302b849581bc2fe1dda06d99bcc0a3019fc5827c2fe1dda092118a09d3d4c0720b74e8f3d48e8e0e8666b83ca6677eea099998cc0a32e665f31594d1996cbc632e4ee732b9be2152855671c4ebf0bd9dca0e846f784086f51bac09e00f45a739f8e863b98ebe1ba85a6189845e1b560af82b839173cc37a73c622788988f9995d59e17b921d994cab60e4664f2cd81720e45e6779983a9992c5ee089664734e87e628362ef2f98435465c99259445f317ca2ee465664332c95053fdc1563fd8e728c2663f05983911f7e3ae061408b1f79dea8eba3e6022622b257a22998edfae86d663711ba63335b86d978cde3245461b321fa1b222c603f2caa03d98bd73631594dd890cb42262a242353662b1f9a52511fcd6e11f66274b692f625b91517bfca027bf9fcd988c2f60e8625f068887e897839187ec80287e661f2508a65587ce763d4477f1df961d986c7c6984661721fa5fd984ca762c989e1983d7aa33b95897b6cd6e375484b2d9830e35b9eda2129e11247c87e201895e06a891d884c30e884554f197954e34b97c9982caa297b6607329889175ac96677d5a2775a88aa6896603030a5f997fc96624765df2928dc57bdca967bd656b977a56a58365fb2a8880e26488657eac97a7ea62d32a5a3ae2154e2b264880e2a8a2d29574e1b38a8e1997dc46e13b5e67799822197ccb5a21f81a2259a19e0e88a223c78e7d97bc9922e065eb1f08d2294965e72fd8c6994dc6b2301a535246c87e) (ReplayFast.packedGroup 6 0x398a5fa86c96513c9d36a05a8b360d88c9a4a882f69499ef61f082a2864a05639f8e6e7d183a23ce965206688b221e9de1206c2024da896a506836232692a20bd8d224709506596881a5928b3605a993e9499ef61f082a2864a05639f8f263948e6e7d183a20cc8f3a594819a2a388b27ea964221e9ddd64fd1c24da881a592816a2cd820225a941a0d88c9a4a8966270b9fa5206d1c225a941a08095065968c9a4a882f6348936a27f96422a3881a0cc82a27bda7d65988f2a8e3481b470896a5068202541965a34889fe4da836232692a20bd8e4e3959e623e5a2920e89fa6594819a5989e2a2629ef6206a17664f55074da836232692a20bd8b2e0ab8a7a0cc8e4e3948e567988e667828f968a4838a81589e67e99652055964a1f096622208b42390c98a23e42034da896a506836232692a20bd8d224708e42541965a0ab8a7a0cc8e4e3949e6239983a20808389541d1c2348895a3e7a08a5984e434da836232692a20bd80ca085820a59083a239f8e660e2965a3e789fe598964a9f89ef50e2cb2e0ab838925ae7ae9ca819a34891c29b2966225a81de5518e423e7c98225fa801390cc9a4a8936a7e98f963e78f2a3958e429f5964a05a822217a950525acc9a4a89662348936a47096529ada79e7e98f96395a80a0a8896a59289fe59080ca0cb496b32692a24da9fa63e78e423e48f323e38f4205a887e75aa5fe25a821e1f0880259080c22a68865a02cc9a4a8936a9ad9fa63e58e563ca8f923cc8f8e3d09652348a7d65929d6a25a87c25908a9a28267d73488c9a4a889fe2d1a8099b2cd229499ef60a887c22cf8a969ca819a4da91c29f5838639b9f4638f9652077a80658ca6ca088895a2e067d7470a7d64da672b9caa7ae59ca80658c8df659d68070f99e059ecc95a8225fab32692a2200880e5908a8e7ea5f4739b8f3a39a8f2a32692a24da9d6a59289fe5908a8e032896e7d15d6b2cd816a75a67af59c965a34996759cad1c2598a72a9fa965a9eb96224da8c9a4a88b222a18b723e58e5685e82f280267af4da8c9a4a882ae2c88a862dca7ae3e4672b59891c29fa936a32692a22c88a862dc8f963958f2a348a7b2588a8069ca964a27fa80b590833f032833e0a8832d9cad36a32692a22a1a72a59d680732692a22a1936a2d196769ca96499ecd66285e8a629ec680359289fe59067b3868a7b19ffde6289d67eb9fa898259067fb0fb8e0d9fdcdda59e4c9b326967a59d8dda59c4f672a28d263d967f38c2967503ec0fa0d567ef0c183d60f267e7067a7e59fac97e9ad9de659267e71e083a99ebe7ae4da67e30a8a0559eecc9a9ece7ba59e4c9b326a7b258c8fda9ef67b39f8a7b259867e3326a7df0c183da80c8aee0f067db0668cee4b467d70599505897c36205a896689767d386c8e619f3ddd65924c9b326a26758c9676893cdf659c4c9b32696624da941a0d8967694f965a89995aa8939671899cc9a59883f280c8b42592a53e59689be383895a2ba936a59d8b3a50683622d6a7c65888d8e9f391c28d3899a541964259481721f1887e8999df59f3d36a05aa30a9f08e62551a1b2594a7cb33b8dcd9f1c7261e767c38ac8e7a8c267bf9d796759eccdfa59d4c9b9ec9671224cc9a224610306fa395557e10255767bb37796759edc89a36c67b337c96759ebce6683c967547bc30647b670310a84221b24be32f8a7019eac37696f4c5b31684659e9c3620688ebd9e8cb461f588f5297c1de3718b062c3895629783cd783c10e7835f675c88df25c9463b18e9f661c386a23f287959e7c9b227f89b5589c74e1d096259b8e6e25b653ff95a93fd9e6c42a10987210eccd5a0bf87622a281a20daa3d20ec679756685ee48666cb9b295459e4d13a37d91319cfd40250d862a50645f317c950e53485f6478577734c97759bee56a50153ff4ff9409051c14607a656b95a94ae34c948d95acd2a34b94914ffcd264ff5c3f2d99c3d6efc54a6ef5edf2e69edd484e5b67c451bf48491be483570f56e972e5c38d32570484f21380aa207654395a97f25828d325f355431b985821ae9541785ca66785a54146fcd2646f5e972a3a3216f1caa60fb9e954f9df2e9c5a42e37153e36f193e64f89c756f1dbda708853e6f1646b070a4699b1c00e19661076b8a10674d647374d866a6b862e76fd866673d444f138844d84acd6e9be9f5983bc80625b81a28b960a32cba0a1836c3d283660770f68e0d7b4c3e60f14e472018a923918e168035dc332c951d6fcc0fa0b2843a9b15adb32c9a2d6abc76a833a10251057ef83b8db1558c3d60c1a4429cf83c9510c366510555f3639441555cd8e77052d3262962d47bc3da2a9a70691c83c1464ce8a84a514f18e87213a7ca4e28d8355215cb3e77a88553a6c3c281d83cd3a4ce9246480d203191ed3a4d14e4b44e4b22788361f24e0f2a98b9137bc26a0634bef6e286e66d147d35fb8ded02dded212580b6299443710d87d25638df655547d337e8df255744375699592)) (q (ReplayFast.packedGroup 6 0x7e149c30f79f9d248cb2e9bc489b2269529233cb36897489b37d95251f3c73a7e847cb0d882f681947b37eea3211afc36220a46372d48e4518cca1a1af450f2c78b7111acc867c4405b0169649105e5a635b85ba96b441301e88cd0a9c5ba92e405b0169b766db9b4214f9b5215282a66de82ba66742a779e84e26df9e7a3069642021845a19d865e5888ec20a9849e63ea7263e98ea639784121429b5e6a486366e142bb09a88da063428b30984b63178f7679a405b592805a6df9b42152853e667a4ea1389b51036ca9e7f1405b592805a20e88226d0854a14f98fa6d4999e137806a0ae405b036964a0a2a5b26e180da592828a6db9eaa197868e19d9a922fa805a9d09b5e3c18e5e18d428b6d0854a667422312d9679036db42036804a592822213798f9088c53e6d440db6d0853e6d480da3098289036db4214f9b5208880da0a2c2a6592422312782222fa9b421528f1a79a84163ea8fae3c28e1e1f2889611a828a02480d607d850e132818e663450f063999111ac49e6d0853e3c69b166cb954613381f653f98f5105c49e64842a71329b310a2c28a63c84ca63b428b13584de6c442232faa4a9036c49e036967a6d0854a14f8f1a088828a137998e6938062096a2490a2db166669a5201a9671036c49e2fa9b421528c7e14f84163c6850e161858a03682223178faa3c287ca225889e0a29546666825e6d5428b137998e6938062096a1d5088d8ee63d98d2637807659440db2fa87ae02599223e98faa3eb8ea62e58e023c28e1e11a89c23928be21f380da03582fa18c8d5e2268a7a0a9822238d8e3e3d0828a2488ac21ec8a31648cbea317567b309883a2faa4aa104405b0169ee559dcc028ab567308ba2490aec25a0ae5663045965b00681810aec2ba06046370a18635594c12e7c2564b6c78f1b1519b41388cf1a38880d958cd632668564301a99214e9d1fa05c916d47fd1fe059816e4e956336e4854a6d155ab6e18d7e6df51ff47f817245c554733095aa0639545588c6923f455ab56a85561529b3d56adb4e14e9b59551d99a66b853e6655507068836205985fa0888e3638e9e1a399a651531cdf65e7541b0f88e314dac3e27e152a3820878d470caa2264a2e289150a70fca7c53a8cbf21f38ea210c47d71f5919d428c0868fa4f9f7e78b0e7ca4e8b7e78b0e86d4e3306fa305101c40a101830685e4e0b1d39fb1326cb2e0ab87423f14a9b032896e08749eb1d08e8a87d498705b8cb222d496b21fa58509ec2ae27941af3828e3206b418759da75e59d818659c8df658c83f659c896a59d827a596936a32692a280e8f6a39d82ae3f6941a82ea0f256aa7c6588496b9fd96751f5cf563d0a22909ed676061a7be78183f68939631080c1be838a3ae77a8279061d0a242991c2061895a080a08a598a7ea260897e9ad8f9e590964a220880e9a887d62a69f3e2d1a7a2261886623e8c063218c2e77a809e04b8bd6960a062342828e9c34203596a7be59d8c9a4a88a7a080936a2cb82ae27a8f5e3fc8f6a39d818625691c2821838636c815605a8cae5928b427758902590888225b9651206cb2e9a44187899a7be4da8c9a4a891c220696220619a4225a9652775964203294c60f9a7a650654c74da83660808c9a4a89e063f0965925acb4226282024708c9a4a8936a8228b8e59683e67e39419061d36a20696220d9a7be0808c9a4a891c2592816a541965a061896a3988e6e7988e3e087a806066941a531a0ce8789652551967a64fccee465e37a879496b4da816a9fc41874da8c9a4a891c2080881a58883665929506596816a9ef80ca59081860a886ee1f096768c28e6e3ce9d6a465a089061e7be4708c9a4a880ca590936a080881a58883665929506596a806506896a06155070ab8a7a91d481b541a7be32692a2206941a0bd9a426839dca64f5a0f4708c9a4a880ca6835a4332692a22a39a0f775964164fe7be4da91c232692a20809f8e5968b3e2a583620bda2920e89652066898a779a15678a55074da91c232692a2080881a5069f8e59683620bda7be59295065908a8e032993e65fc16a2cf8a9682f8e6a39583320a888568b498d564fd36a32692a21c9a0be56a8e6a0aaa2dd541d1c24da964a05a8b36206941a9efa25e59d818e330a642594899269054c705aa1b238da2953c9cb3e2a5a5ed061cc9a4a891c203194c6030964a4da82027e3965a9ef8f2605a83628158e6286c96522649f3697e880e858818627e997d25ad1c24da964a05a8b3632692a20809f8e59683620bda7be06683a239f8e663cca0560a886ee1f0a3f677d9196683481b9ef82024da8c9a4a891c20f99daa0bc96762ce881a59682ae29e89ea7db8f6a0328e76590a0f6592816a0e1481ba01a7bd022c2d602242034da8c9a4a891c225a941a0bd8362080881a54196622c89fa63e38f927988e660e881fa0e455074708c9a4a8881a0329642030820225a941a348a7ce4da836232692a205a8f2659682ae29e8fb20e287c2) (ReplayFast.packedGroup 6 0x40f910a82d9031418c7b6949a14a82a502340890d540dd022440913241390ce2dd8d76298a51e840a3e237599024358bca2e99e1e34f90364229ba940dd2621c9a5324189ba5408d1324528b76401ca628684d7729882f235da1a24524d770f99022436903680490c62cf9dde36790c12ddd04e433913200587ba00c8ba60098d763f68d9e76aa17a77783e22cf8b422dd8b7a07a9dda16fa1ee94a900691380c243790224369096431a19240d50df74e878a734500741383e27939d4535dd04e4338b6a44c8d762a88a96858900676a50c337690dd401c3e20f9900640890da42590c64309036032a1930bea0fd858d14a44c50cf413a16294ea09644c9f4a4338df644a6163413a09644c8ade42ca16242bd0ae37d90b9858e4422bba69d856cd5a0be8f6d280dfc61a68a01855e5e20b68a0d787c3768dc9daa29087b62f0803282a87268569e1e8558a01787c7261a29e1d856c7261ed8bc200c9fc6855c52a8ee614b1c987b68558a021a2a14a1c361578eea14b16b879582ac7b6005803a0b6a5e22825ffb7fe90e1101c4068e560a70dda1a22988e99825dfda44c4bb72f08bb6776870e1e685b233e60874049f8e40c60830fda34d818c3620ea6057395a321811c2a29ac600f0aba3217efcbc22e98cba9484f070dd9ed1285cb220d889720688a169018f052b7cade44c5fa30fd9e057acc87e7ac513f0fda3492b7dfda7e891021ed911a2b7903e40c836644e8dda44f8fda413a03644286ee78182a20fda0f24048e627989d052b7c3f22a9a53e9a78e0e2d08ade256903e44e910a43b904e21f8ebe7ac9fbe439600b0c1a3657dbc3ea1e94adf2bb8ade8749f9e7db50fb37690f9418d0e631590617ffd10a34991397fecd2643a5fdb37c91397efe7664045fb337d91397eac31e98d5fa39e490d57dbc30635d514b37a8df64525f5f1bb8d1e9495f477ca831e9e15dd317281e970bc3662c89fa60599c2d741c36a96a5ad718a9ad56f7ddd274186669c74e330f78e316f2d9da22659df6779bde6f2853a6715f378b99d357c2c95e7ac5ee70bda5f17accb3226f87c629ca2623cb8f5622b8dae278450f258850d79ac0d26505e1b0d89fbe8265e0b2a78a01777cb6a0dda2cd18ec3f2005803a924863a0ba59332cf9931384ca9e3845dd37419af21989c0d139c4e69ce5dcb2da831e9555c7b29ca0dd2bdcafe2bd8a65677d9de153854271e59df67c85366775d6b3499679488d22252a81a25ed59d766f99d61519a15750c55a6f55b772c8a5091f2ca921f25b6799983856d5c2660635b476d18d7e7339c061539a116d1dcd6703854e6865b4316d9ea16cfd7f66cbcdf65fe5b1701f868e11248bb2d4887e3dc88b9694d9ea66f8536675516305c816e4585a4f0d98a8e1f1816a0ab8fb1690c2d281155370ab82aa54d45db829a09502dc3de2da81be840a3728d9860a1768b020dc8a4229880b62eb8c4214b85d5176c3de06fa1028dc860a17385da0dc9ffd54bc4ee85285011f8c7e22f5514f81783767b68d9e774a496453873554ac00a11655270c78e9a2c3a12d3c7c7c275a4e130b48a0916ac72616a4dbb16f861922ecf2e22e4b5701c9fda0b7463b1c98639226d5262268dda54a489b226952d2b2e3d23848aca8a44a232cd83622d5887e259a19e8a48e8e2888e7e36e8f1d659c3629f4a05563eca8e7fe489b1fb889a54355033db8f569864fe3068896e20182f6876a00d3afcb3289747ef549a2c63f693da69091a23af98fa54487ee49b82f68038e4e7988f423f8951a8b08cee28f9196472819a4d3950254558fb46887868b1882277595164d3818e05a999e0fc9e0249b8b3e54081a263e55030bd83620e88f2739f8e6682f4ebf69091a28b18fda4f68786540819e3af9dd6545934e063816a66799660fc9e023c981ed3afe2c63f693da69091a206795122a287ee49b80ca3af83624d347ef544a2c60fca69e94f8b4254795161f187ed690e2c60fda34a8d39e06545951254787c6690926e2a9a69e2ba9a526938c71694e2c60fda34a8d39e06391a69e2ba8aa6750a0aa693e2863c64e47391a15a0d35a438b183f68d39512781951e8d295163f693da683934d1fbdb7689487ee2ff95a9683c2f67a7599b28f8dc5664cb429a7598f0fd87a5648c99a9fe4fd38f98fd163ee2c6544a60a54658f72cba0692accb3605a83628c08ab163cca8a0bfa3d163bdeb29c64f5b29c87c625788063d658df07da6f5634c16a9f0567b0d88fc159cc5ae9cc43a70d8880a39e83a50d7c35e1c8564b1a49e9935cdfba0cc4bb32ec8d7219586d1551c06686a54ff34b9b653eac2fa3e9e0ca3dddfba8024be30128be13c6c3ea8874f0b71184be70d4f070e88f8e2878b713a9c7763574e5f70e9a6a1619c75392ca66250c9420f34e4702087f1387c2fa8034e032a1a0e5357cb3a87f4c7f7d7a1f52fac3ca0f18a622c39f692e5c3628374ac335682b62b04b1f031a0d52b0cb2e9034a330fda369286c3e6)))) (q (q (q (ReplayFast.packedGroup 6 0x28f8dd20e69c413b3cb0e3678786024862e061874a50c8a6a4cc942e2ce82b634ca73e3b354332908a9e2a59c6e50e8df250c5c6f3a6843518bc0923678df658941af84783f9024c1ae18b94a61d080915bec1861bc96d149fc2aa20a47cf161859671841af36787861ca8d963668b0e70d81ae35b831e0f3927e2db87ce14c96fa10281c208c824a0799d4671b844a0038656787c6de774d08a9695c6f35b8d963668d9e71b5d474bf889974ecc0e8e95c6f95386da1b4847a9738bd671b9ce7226992b3b999295becd9e36681ae2c3831e0f387ce14c8d6e9539c361e1872a3658aea0f49cce1b686d211e9dce973802a003803a8848bd65be8a9e7f4a1395becd4684184ca5be8899733cd6e3658d9e1b686d202b8492773a5ce2e6800e115a25684147cf36781ae0c78b0e36583ce35b87ce96b53e34f8889971bcc0e301a10571ac31e711527f2c38d9e1e1872a4f29c3606b9c6e49f831e0f38d6e1f386d95bec1824bf8c0e5be9929564e662330527f0c78d9636795920f6927e0aa9c6a7d55c6f18b81ae0c78d6e70d93ca36787861ca8d961cf96c60f692b60aa86d271ae5ce6b85c4735b86de1f3c5ca969462f36787861ca9d1d06bcd9e365864e1e1872a02481271f38185024cd9e5b440437479a6e73d9ae21d2862e0b6804201c8066681993a04981fa02481ad70dcd9e6f8c7861ca9b6d3bac62a0614c7f31f8ee96f3c31e0f35bbb1309bb56eac98a220a19684658cf63b86d9632c3ee888572b5ca97263769721612cdea378583b61298ce27798c952ee2ea62049cf10989d22738c923038bd5014c4f23c294b9013c05201398396e9cafe9775ba33108bd56e7c8967af5b6b9ab8c5d6cec9ca2918a3621b8872236a215488cdbe4885a5330b9a516c3cbfe2194eab20e8ea96c2d35a0ab95f9696c2621025a5327489ce2fda2a568ccc8633e59e32398cc1672c0729cb47f32be89ca2b8a2261fc46eb01889ce275812e1ba59b727289d63d4592b73999ee1529c753b9cee66f8853a724591b3b99cd1645d916153855614e9bcd645d9166728536678591714f855266d56fb351a6be46f85fa5c3520748196f9640cc069c257872e68b9e33d57772609735009c02600c81e15ccca72808555f5268dfa52b55030a8919d4f9d7f6378cde25fc52632aa810e7df4b630d89e6524ecb62291893a2c452075319799444d112582514b007802a078511356f8df658340d7011821603542a713582a5443da32709855a762510b0a582dd440da524409bd614e9bc1440c54e1509c7143ac3768a750e7349a61908ec12e08e893602b9dd1015cd9e80640030158001438c3de8384eab0128ea910cc4225cc405f0178431437ca928c8496b2cc89693d6cb263d64b772a38b75433c0e69544ea30178ea1431c30e98c427b29e8279215ca9621550c335b93e542fcc867f2481b29e881942ecd0a9dd50b72c89785053c14e9814ca70538ca542ce0d207944879c0848520aca9220a491b2d4891942be2a2969484b0b488491dfc37e78e475b1d6877d42ac36a8ac876a55750970d8a63d424c0628924bf3535889910ccbf28e284310a9c0a60a9508b172a4a51facb461fa508726b9bba26d5083702855666f506374086ba74e504f71a9e4271b503f40f991a70d84c6711503f40f84ae12c994140fd92a12d9ccd3c2cf0a40fa7213c2cf0a6ec503f12884aa73350371ae9bed258c9624815033109800a00c814221d43739cc85220dc83c5409cd2a5dd496b2598969408c6626d75013171a4ad359c31e359500b6e79b6a6d395426ce4e132e8a1112edddaa2988dd52b7c1c28e54a5f33b8a5d2aeccee0779195286c2ea00f830a3f7463318a87620da82fe87f86be2ae8631079d1320799fb2435468b3488d26384920d079c1e618ed1327f69119079cbca2e981e634f9fa22f28ba60798d421ed8d3e1bb868a0a88ade1c999322cf8a962ed8b822869132440863a267a35640c90e62a28b7518ec95a40f8a1a44c91028d5996643b41e744e910244c8a1a4029022009839e00ca51e07987b69498d2618e90120689a5a0fc991518ed1322868ade40f900a408a51e1eda52618e8d26821500b1eda526286903e2b79132005803a40283f2409910e3769112429a1a20baa231409c7b6949903e2b7910244c8a1a402863a2d489be29d9026201903642a8d5a0bf8f6e3d5a07e429909140dd1322868ade40f900a1ed902629d83f20d88d268379ba21f19036664908540dd0a62b7502729d836243aa0de4299081402c7b6949801600e82de40d90267fe90e20ab9f8e6a783f640250371eda5267ff902244e80161eda52600e82de49890320bd82ae83f9b0a20e9b0d408c7b6949910935dca7626f8b5220195012ddc96e8774adf2b790b5286ca1a2b79132413a09642c8b7642f8dda42e4b773f690ad286e096446904e2dd8a1a35d8d9e7ca4d7744c9e5244e4b7744c904e4338b7635d82f2290837600c802640d90227b481ea4189ffe) (ReplayFast.packedGroup 6 0x7424c132baa69e2add31e085cd9e08596d10cdc62a1d79cf9085c2160cd97e124bcb0e2bfa59639242170ca8dc258380423658aea2d98c122a5a08a3a891ee2e6a66e0858ab624b91ca1f9828d2ade08a7e8899a5c1492f0aa8dc25e38b368168e6a395892e5ee8a925c1a09a3f6948124bc99224b8af60bca3ca48998fa5d842172ba8c122a5832a3658ea247ba66e2e69e060858dc2333960e0108d862d9890e4949f223a3828e5bd8fda0fd8ab50a3ca962c18afe2ba9dd6241a3ae0b6801e0a3a2712add4722ad92013a3c3662cd891a398a0592adc2f60d9a4063a38e622ada059494cb9a2bf8aea3469fc6007828e1f6a27147bcaea8f7a0aa3708d963509fe23468c3e0a38af53e3c6324714c4b0109725304cc4a0ca82e258382aa0108d9e3048ecd312cd9e58382163e3832a0b882aa0108ece3f691ee3128a7a48351ef0d982aa3338d8647b925277589924ab97a652499665de52af2cb8a7a813a0a25ee97962468e61494c3665d2976229ea04d47bc3662a391ee524a04e52b51ef0d982aa0bd8b7663e8e4e3949e62399a0ce82897a633b95853e3c32a0b882aa6ba421758383360aa832a0108d9e2ba895a0858f8e5f8a08a2e082e229a8aa23b383f6312896e5d64ecf3518ecd3e3c95a0cd8aea2e397e1085c33608597e10ccca7a0d9a04d085c95a58382aa0ca80423678aea2e3a08a2e082e23518a3a29a8ece25683660aa8b063f683f631297b2252819a52982f60e88e7e3a08e66395838608583313b3c72a5c39b01312c366489a04e483433758380420cd8d9e3128c5b79b96d1312cb0e0bc82f60f394a50cdc3360bc819a36796d29078c4a0c78185312cb2281683663989e620e894a50cdc336487819a2c88d9e2c396d25c9a05a0d9a41e398818679889c298894a50cdc19a2a18dc236783363129b765b44c4b26096d25d6836696597d281397f10cdccce0cd89725ec43372a182aa3679fa66dd8f8e3e596b23d08e562498a2e0cd4c130fd8bd71cc879d29fcb2229f404301085731e19111026c09a3098572316446f4ef82aa4c4404336787861ca804274742ef83c82ee55544036ee9c59010cd9e0109be1049d25a37c9251024cc0a23e8cc1010c12602480420a6cdfa37d97dd010cc4a010809236787861ca8d962ba829a3a88d469509b0237d93c60ad97cd0a6e5a60c78b0e0f38d6e3658d9a367a5ce0b89c4695141271e18c4a1008092367872a0498a963518c1274d41271e18c4a0fe84022baa11e010a5a60498d6e0248d9e1ca8afe2d98b8209d826609b899a0a6a25630f8a660c58d1a3b3429b079a3ee9698d963668d9e33e9fe211b829a2f58c1a9498ecf304878a73b4c1334aa56a1d0a6e12f5dd3a2fc429b95c9db213d41270248d9e04989da34c8299207cc3e207429b1e1872a3519d35049cc4a3b39dce010812610a8d9e365a5ce00e829a2f59dbe35b91ed2f5cd6e1e18d963668d9e10092ae7bd86ee78b8c122f58c3e9694ecf04980423678ece4dd87424ce52af4dc87424cd4ecf2c3831e4cc83cd049cc4a36787861ca8d963b3839e1d084020498d963678aea6b882aa3a892ad3b3cd963678ece50c97c6049e5ce04957c71e18d9e5aec72a6b841271e18c4a100804235b8d9e3658d9a2ba82e22a582e21e1872a1b483160b68d1a0198d2204954330108d9e1e1872a3658b0e0c783ce7339c6a973a5a616f878a6b2533335b9e1d3b3cc4a0a882aa3b38b0e010831e0f38d6e3678d9647bddd296b4ecf1e18d962ba84024938ea32a59efd312c04235b809236787861ca8d962ba9c362238c4a3a8862e3519b023b391ee37d948d47bc3da37e8df65f14ecf37e82b63b38df64cf4ecf0f68df64ef4ea334c8d2a3678d9635b888e2ba862e95a83da37e97c5312cd9e365804235b888e0248aea1d0862e3128d2a9b84c4b1d08d9e365804235b888e02487861ca8aea18b8d466c08c4a0ad8df64de4c4b3678df65ae488f0c3a5ce1b447af9739f5918bca9e7bf441b34a8d32597412764e9d367c88d4295c8bfa3019d226fd9d2a74b883a130888e3a8404336787861ca8d96193812610693323b3818618b8d9e365864e02487861ca8afe2ba8b667bf80427f187b61eba3de3469c6e7cd828e3068c4a7f847af2ba9fc61ed8d9e71b9d361088d2a47b9439010caea36593323b39efe106818618b8d9e19380921e1872a3668b0e7c8a256350a5722fe8c060108df650e404301083060f683c1010c9da71b9d226fd9d2e2238042007800e0c49dbe125849a0f8849e16da1ea2088ea1010c2da0108006019849612685b6140441b50c8091010dcf610682a227e80421eb9d2150ccd9e50c5c6f73d86ba710533318b933236794354ccc1863678d9619387861ca8b0e4cc83c20c182e2351a47273d53330248d9e4cc943337e96bd4cccd9e1e1872a0f682e24cc93724ab82aa6b853330248d9e89b92b13b3c1863678d9619387861ca8ece1ae9cf53b3ca422c38ece0f38d9e1e1872a)) (q (ReplayFast.packedGroup 6 0x13281826f2524f3678d961938fda493960a494e3c6061524f304a3c69d4524336787310bbc75e0bb52034b5a0dd287ce62287a7fd049c1267e092a637c929d47bc03a00587b685551c734c8fc144ac7621da9531106c3660aa87ca18c965e1068fc1449d1264a9930618a82b634c9add449c3668e1a4124a65057351a56a415925a49394fe49050570aa9af1414db066b086e66b74f97001a1a53e3d27a37c92713b3cece3e3953e57f876a2484f8f0d9a03637c95f53b3d28a37c92913b1cd2a0aa8fa239a8eca7fb86712c7c2aa2c74e8f0d99f4e8ac4e4b0bc8f19380e33605d462f24b89260f4862e0854d2f5808c7f0858c5b37c960918bcaea9a78b0e91083663658c7e5f79602316862e90497c131fcb0e9108d963678aea2ad862e9739f5a37c81865829f825284ab70d98df25828ab65f34c5b3658d9e9739f5a312d7de061a3865254c1337c96012c6e56a6c082b6521948d100c4026474ab729ba0dd2a0c2b60aa92b929fc00a85c493395ca5c924bc04224b821624c9f665c6493337c971524bc3d208589260108aea29f8aa6807a77e2e0911224c899e26283663658d9e2bf8aea2d9944a5b99f8271e81865c28d6e0c3892d24ccb3a2bf96f251291e27e0a25e05a81865bfa7c270f955a33b89324654a7f4448d9e0f4821624983660108aea2a08b8229f899a2648b1929fcaea2ad9dd684780425bc96fe29f91e12adcaea367804208583d224983662a08b822e28d862ad89a62c6d2be0aa8b3a83596e603291e12adc9ae0f892be0d98b3a3e88e6239a8e565bc8ab65c087ca5114ab72d482aa0d9887e3dc8a268f297212a0ca6a2a5a0de4ae82e20aa8ecd29fcb52367872a0f4821624983662ce8d8682f887e398989a3dc492f63b862e97386d5249c042367968a0858d9e24996be37c96cd249cd9e24983d20858aea3f6a69e50d92b21f296cd249cd9e56c488f223a5a50f4c2160f493c637c93b90f4c3d22498aea9a792350f4d35a0f4892624b8fda4ee492f24b83d24ee492f24b8d460ca82e208593c629f83324cd4a7f0bd9f724ed492f4f1933a2ba8d963a882a22a4a09a3939e620bd8d9e24b83a20da937524bcaea3658ea20a889262a4a09a3939e627e88d9e0669376833916e74193aa4658cee4d44927010938920bc2b24e046f335b8b0e270831e83e83ce9dc9dcd0f4c21637c93c50ccc2b234b9af1085d3ca2c383320f4a4425838042367968e085a5a658e862a365864e1ca9cf50f4c3d2010960e085833220b8926367968e361972e1bc8a81249cd9e3618aea969a69e249482f2ba94529a7949d0f4c3d252947af2ff8bfa7f143d30cc8216583a5a69ee8d9e36183d25b443331eb833220b82165838d9e969892e0bd8c5924bd43e90794211ebc332583882e0aa82163678c4a1eb96c6527863296996691ebc92e0858332583882e0fda5a60aa8d9e3618a7e2a48dd22ad83620bda09a3939e620e8819a46587ae8a48f8e4754ab72a482aa3668d9e414905650f9422461a0160d9862a83994fe39494923998ec682f867251c8d2298a4a7f0aa96da52b863259f492f0858aea29f8b890ccc216583804236783321caa5a6367968e365864e8f196390ccc82e3f68042583821624b8d9e5b197ea0cc97ca449912a0aa8d9a2c18aea9698dd203c966a28fa66e4378e52399a05a0e190b605587e6241492f3678b2224b8e66816968e2ad8f963958e0258a4ab73678b0e2c19fa62568dd22988a5a0f089460f7a69924bce523e48e027e9892e2a0e5a658e492f2568b0e2c1a5a63748a6229683c225183de5958972471482f085960e01092c620b925e3f693162c8892e4aa8ab63e48fda4c593262a08b0e2c18b722568dd22988a5a0f089460f792fa25c91592adcd9e4ad882e497932653f930a3f693162c883663658aea399838e0a89efe29fca3e374492f085a5a520bcd9e4ad8d8696992aa0f4c76231fa001085cab60858b0e9108c125838d9e36183d2223882e50896fa59f482f36796d2367960e30482162c3a4420f4888e365864e18a882e52949275b1949e5fa86f259a488f431a12a7d687a60a5880b0a9834d0f4d7e20fa8b0e91083d220282b65f4480b249888e2029491223cd9e249888e24ba6fe5b4492f202a569249ce6a3d797d22c697f1223ca8229b97d90f4cdc23658d9e3618aea18b82a222383460f491d646192261bc91c50f4cdc23338d9e36183d21eb8cee96594a62028e623999e623e48a7e5a7a2b255b47af5ac97ba59586f252043d32c88972285943e52b83662a09bea0e3421730482163708cce58380423658d9e2c38afe2ba8b665a3971e4b183662c887ae514830684883ce0f4819a47a972e2a0a04e5c48a9e18b892e29982a25c188020e3897258789251ebd60e0108d9e08592c6304971e1ca8d9e365968e39283662ba972e2a0a04e5c487ae18b4c130858dc258380423658d9e2ba8c121ca92c68079452392888e18b97120ad8ecd392d68e193963a18a8762) (ReplayFast.packedGroup 6 0x4c444174c6833737c930d0bbcd9e365892e00084160bb40930248b0e24b803a2498d963678dd29698a6219383c20cd879249443370cd892d024c00224b809216f83374908799058cb062baa47d024c0022c3892e8dc8d9e76f83ce0c787322908d9e365865602480020799fae0a3803a18b892e0f482162498b062ba81627bf87ae99b8d1a0b689fa01980728e4890626d9e4e3ba9d0d058c2e235181621e68c1a30085b2180a4228e4836604792023a4994a64986e664d42ef1cc87990a3c92e3f6803a000862e0f4821624983662ce8aea0a38a3233ba2c2465a5a6470819a0cd82a20e38e6239a9e62395841a34a82ed106c41a8be83a246098fa517441b4969f824a943373658aea3a883350bbc3662ce838e39a8eca76881850a3c2160f489262ce82ee0a8836624b862e0b89e060e3800202481e60c59fa2822839a34889fa365a57239a8eca2ba8a961eb8d9e973803a768828e0618d6e11fa2aa85fa3921b4428f085892600e83d22ce82ee0a8836624b862e0b8838e39a8eca000809207983167e8a08a0e68d2276889fa2ba8a9699b8b9a2d989ae0a38d6e061439b949a62a1f689ad0bbc2ee24b8fda00e862e0f482163658aea3a8930252287ca5f342ef00e862e0f4821624983660bb43373518d963678d6e193905610691250bbcd329048fc24c6403b0f4892618b82ee00e43173658d9a7eb80f100ec36600e42ef24b800224983d20858d962ba8c7e0bb83162a496023f68ea250082a299a43172ce8d963678aea5818fda3a89fa250182a246e8fc683c95b639895ae7988d6e741a2c257b42ef18b928d024d08e18b83d2249a7020248216249892e18ba7020c58216249862e9a383d20bb84262ea842a3658aea0aa8d423a8905234a911d0bbc41e2ea842a3658335000c0029c08002423862e000a68e1078baa10a892e0f482162498d9602482ee27683373529bdd0bbcb3a0bb8317407902a3f69f8240642ef10a82aa0bb9ad6426909e3f69fa24118e8e40042ef0aa907241d86323f69041024c67240b400300082ee0f482162ad8925000c62e0bb82e202489260f482160008b3a0c58d5e1f2876a8168e6a3d7a1c6560431735192764c0876a8cf400318b892e000930e3f69255000c92e18b82ee0b8809200083d23668d9e0aa83163f6a56a3519b066b493ee15e856669285326b043170f480920bb8216249836647197c10bbc62e0cd82ee49583160bb862e24b83d208589262ce8d962ba92764c39fa23a891520a88e8d0c5c3160bbc2ee0cd809224983d2085839a35787ca1da95990e6cd6e0f4821624983665288a9281982f23b142ef0f480920aa83362498216061862a18c82ee4fb4337024892e0f482162498d963678fda0e6847a193867256283360614673907818511ec2aa3f68b3a2c38d6e87089c20c786261bca05a9658e6a3b2847a5f79b769b9921911ecd2a19c439b24b8fda18b930e0c5c62e085828737c9319024c92e0248fda34b409318b83d208589260d98d962ba953a500876a2ce960a304803a4a38ea20a88fc5000cd9e1cc8001023e1069739f35010d96236b995900ee54249c4003000809218b892e0f482162498d963668d9e2c18aea185852600e82760fd8262564890201087ee6769e9a112800e42886563b3a55a8c693f9010cd9e36685263658aea1fb99da7a6844a7a98006003807e4288b9a12486562c686ca010841a3e3403b024862e24b89261fb803a4958d9e366852649d8043142876a726403b3678d9a14983d22498d962ba803a6e28bee0169b921daa5ce32e9a96967953500ec3d22498d9636794020aa9a969738bed000c92e3678bd6000892e02487ee24b860e18b83fe3669f123488d9e14989260f48216365803a35ba5ae969847a1328d4633e99da2a591ca063403b19381863faa73e72193ed000cd9e366892e149860e024862e0858926365924e0ff803a193800247b8dae9568cba330a62a95040033678d9600e864e24b8092493860e18b83fe366852624984da132804202380021fb408f2ba8b823658d9a06382ba47288e630781e66e880f1010cd9a2c18a3a28f8b7e374839a310a459000df3667f99da32e8cc22e68c0a98a849a50082e2023912a6bd9d667549c126878286000403b24b8092493860e18b83fe3678d9a14980423658aea35ba5ae969847a1328cfa00e86d229083162e091ca3468cc26d599da780403b18b80423658d9e2c18aea773a5ce00a800e00e8ea2060a28e78099da3028e42330524f1e7892d47bdd1a7199d665509cb1339db0e31c409324b862e0108d9a3678b0e2c18aea49091ee4938d6e87089c27e7a5a60c79dce1bc86da0f3801e00a800e00e8ce642b893612485321329e020608092676524f24b8926493821549cd28e3f095f92fbcbee6d851ef490892e249821647b8d6e49351ef24b8dd22ba862e47b924208589263658d9a3678b0e1e783de493a1c21bc831e96b9dce9738ce642b83ce02b802a003a59e1248532))) (q (q (ReplayFast.packedGroup 6 0x79894863638b3635ba5a6333891a5e8a2c24dc491b259891953fd4820fd941e5dc8cc27709b8150bc3620d9942d539d41e5dc920e05a8cc20639dc268b54cf05c8899527e56e26c5493000a12d038c63e03854230d9a64d507d41e6649481223e63e226480b202888d507d3025089482507949250ccfda523541f50794828d2920e5088b422e3898a775949e5d2542350794825218fda50c541f50794827759745507d42250794824728a3e868948d508d4820f9948a4c0948250783f6483949e5089485527cfe25e954230fd920e8688a3e508541f507948f5f494875f38dda5f5541f520941e5ad542377597464729421520d28a5f054730aa98f9510ca8e9ba54337758b422e3a34a262920e4c0948a5d194233f897a1507cb429a78fda0fd920e4ed930252297d22ce951e42590aa398957e79893367418d6e8b097a14e0c76214286f508ae08e08a5373522a2b255f480b0c38d6e1b69f5a969879e1e9867a2025337061a1f652253330d9a63d4c5c75e51053136eb83d14c2c95607953071829f6d4b5c16622652bb7cb87d14abc2aa6b952a71e08fc54a7c2f61d5a27505fc17a05f4adf0f78add4a6c1660e1528b5f48df25f3527b4019da949ccd9e1444b6b0aa8b75144c3762daa1a21449dd9494c3da7e6a01d493e61687e9df5490d4f232ca62e5e2520331c8c1d1fdcf1a34e87f69714f1b7a28a01270df86270446f2cf8a9689687ae11b414f1c0814e2c442f30bc8f1a53c4e5f2a5a34299b846d24ecb42814414702c8a462c4893a0514a831bb88da82245e71798e5d20bca8220b923147bd97a6bf854a6ae4587722858669b51c7226862b18a9c926758542702512b70a9cee1539a35449c7ee01450a30faa221427c0060068191426c096309a37d15fdcae15f9a65420cae62bb8151251c7ba1ef8946079504772f9a061559d2d3ddc1364114b272c997310e2c3620bd8f760e24f8f3e39aa541dc7ee22650730ada07e3f0ddfe2af4e1b3f08e19415c01e00182e9414dcba6fb855274048770169b81072c1ca21d50439c0a46a079a0e1386ce1a6f5502b016904240a9b59411c06206450430169b4d40ac5366ca440f018909210347ef64587ed407dc82679855672d501b14985222e795293b9cee664650033f49fc51fbc7ee400855a6ef500366e85466744fc39469bc214f9c093e3ce0214f9ab13cfc5529214f271549a153bac2aa6aa46636f59ac61989cb93b3c02a0038181143e64e77e850d352cd4a67c4ecb002a4193b1c1367c94ec30d280660b64eb315598853a5c16617d99b93a4c2560604e8b4209bd539cc55670246f70da86f687d4e433008ec138bcc168ab4e2b01a8449389c5466b34e1b9459c71380dabe6ad85526a84d5f0aa8a926d94d4b68e85526714d2f4d1926653394f293494e533ccb9a85b4c7f6e09b1e226805a15685b2680999d312ccea35a8dd5307db326df84aa6c74bd76669e750c8c6ca31083212eccd6e0c786da3a2908a0f24b1b5e19eae2adccfe5e18e2927ecb0a0de9ed62414323123849235b832127bcbfa21b445701fa5ce2e88455270c3120c783ca3598bb27a840f32e68bae03c49270fa80ee0d347ab3c99d9d040dbc60fb81022a98f1a18398ca0c283021ea952d230cb367d447ab01f9e060ba868e1ea48732209f95209e42a0d347f336787211fbd9166f99c7e15099f51c4c16a39c8f3e863a0bd1bce0ae1e346e7589941e1ce943919cc5fe486464f14a8ca6149837e2c446331c488c118bdb126c986ba6c6462b675854a1569bc1159c6124404513292a16911edcd66f5866672e446f9499f0e7bd417777f919d050c14207a404f299847a159824a299824218b804e020835a272846d035cdc61f4404f2728252090804e7a09e7a1388871013c24a2b882360948afa240a49a620889609081f60359efa05d804e04a986261385423808be61309d9105dc04e04a980a6009822150817638b8e968bb865e19b990260940d70928242601804e0928ae208d82522be8902926988204a889607d851218c87f22089852025824a09481f6617984e18a84a60354633013a49a620812a22580126949852025985e613862a61884a620f80d705d8e1a0354513225862a614804e04a81763898eb2144986918bc24a2998566272a216226862b613854215698829269865144cc82162851115ec54261e45670928252299985e299847a08d82522be8ae223e8242219824a601985a20d88a25cd447b08d824a60a446f27582dd0f4c05a66b9b4e1509b290bbcb46846428f30084e231b405f20d805d085d55a5678df656641270798cfa8e78cf1024cc0e3b0403b34e9fcd000c2160f4800200e828e0248aba0498df211e821618b812637c828e4c34127000809233b803a18b83d224981264c6a5a619c412700080922ae862e0a38cee00e83d2249931211b949a18ca5a659940930a3803a18b89260f4821602482ee0498672312447f37c930e11ec7ca525441b27b882629b8a7a) (ReplayFast.packedGroup 6 0x16f95f506cc2ae29e80e249e83e206c81cb061921a566a32217b81bb1d292a106cd5f67768d9e171889a9ea95fe19e921a17e9ac503dc31e7e240e303d80e21e192ba4c694e6064cc9a5b340f703881864c68e0a55740e30388786064a5a603d81b2102861e16fa30503dc31a0388786064a5a60c78d6e95380f62d989da98d81de1b484760a98c42190863e07281b21029f9e7d08b0276e81ea06e893621a87b61f881d906cc19207280e20928f9d038c1929698d6e27680e20c681b20a09f4506cc31e1e181b21b4840a19d9b6d0c6d53a06441b30c7a54e10e86d211d863e0c681b207081e600f431b0c7a54e0f38fbe2c281e67729fd62ab40e3038819296981ca0a0d08a07740e31e18192038840a3e740e3064831e35b80f61e181ca06c81c2079958695386d20388501072df4606441bb2aba61d064c6aa1e181ca7cb8786064a0a606e41933678dce1e180f682981920a0a49610142831e180f6829819257da1a20708d6a88f423f9e38529064c376367831a49e871a57f840a19d805213c856608c95f503dc78603d892e0649f2a17541937cb80f606481bb1e189da0b88436061931a444874a4ab41931e180f624b8dce1e180f606485b216f81ba27682e21e1931a0ab96b906eddbe24b95fe101a05e1948606384419303d89da0b8931a0ab9ac61e29ae503dc78603d819296986aa2ed81ba0928409064c19203d878608f86aa0c783c231c861e0a081c28ec9fd50f0c4da077423f1e181cb49e840a09295f5064c7860648dd229885e63a641930648e1203d87869528c2e16c85be0a39dbe82981ca8c196ce196a741072c7861028262471419303d8786181840a0f0878603d860610285be2fa40f707281921e180f6102823e2ec8419072c1920728c027ab8c6e35a8dd1072c78603d840a0648bba072800649e952693596ce6c79b526dc9b32128873a53241931e180f6102819210784d210e81ca077927a106c78610289da10696ce2659b51077cd6e94141cb077831207981c9265de320ab951e83241df29781de29883c9064c78603d840a0648bb696986ab5b3931a3ea81850f0cdd229883c2179cb0e37341931e180f6102823e064901242f902a226423f1e1840a49e41931e180f61028be903dc19203d8c027ab8c6e9698d6a37585d503dc19231c80f60709fd62c29bce03d81c217940f706480f606f8282969819203d81be0a085d63758bb628f8a5a35a823e0938ce50a0cc2e8f69ead03dc0f626541bb54b8dd503dc1923848c72276841a1e18b2e30b9eae7c68b9e33e9dbe829952619686aa0a882de3d480f60a0895a06e9fc25b341bb3998f922dc97dd064d12e06e819207089979e285e757d85d506ec1e606e8bf6064a3fd14cda6a73a9c7506ec1ba17981be0649dda14c8d9a37345e70648cdd175c1864c682fa26541bb07981922d989da3e9843e134843a93985d606e81b2850803e27585e63668d967f88c6230d45e72768dc68388a3e2968d6a805824e78f8caa91345d71e185d657d889a1cb87861794fa706487864f89dda1cb4cdf3748dce298a785064d12e33781c230b81929798bf6779a1ed064cc2e33781c20648cee58195f63408032002801a07090323efa3b60c7826e12684ed265d4863e996c1064c43e10ea4e631a8996779a57a0648281581ccde07095f67b093e157de1a254bca6285e4cdf30b8cde10884262f18cfa06f85cd337cc2e3378bf63218125337cc2e1e18cde57d8cfa7888d9a54b86761cb95ff0dd872154bcc2e33795f633e8b9e31a810a3669f2a27695fe96d84ee54b9ee24d286a957fc3760c684ed57dc786829872d337cc2e1e18cde78893e2134889a64a9b6e08c85e71798435337cc2e33781262e88c022fea0a6549a43d56dc8ca2388b1156cc01e0c0a27156bc42a004803610782de1aa558724b9f69560ce7e399888d287c3628288a1e3f5557f33b81e67eb55572569e45550cdfa487553f8a281ed54ec78624b9f2954ddcf671086ba7475533940948d54ac27223f54870be8fa6521551f39aa056061509b20f9099539d4e652554ff2699e45539cdfa529548f7cb8185521cdfa5b441db89e81da00f54830698ac72d48a928d1896e2018e4e3d08ac6856543339e9dad50be3461ce92a106bc1ae872541f1b3920d339cce631b53b78688a3e791520f5c297ce37d97d1250cf9e0c78d6e2678b7e7caa5a62c389422bd46cf1b393b5429c3f21e746cf4a286ce523491b33098dd1b3d20e24686ce50790a636797c29708aee7da87a67768d6288c8eca7659bae1fc50a74299481507c3f252046cf523891a1b39481249c2ca24950a30a890a1483d3b648393014dcc9922e4520f5f493725079772483816a2468cc206394e677087260b895fa0aa99854dcd482246941e52383f65dca1a21e98a3e2e4889a330826a05c99ae77097d14cdc50a665421f3a18e3e087491b52094325f496b650b941e5dc94fe483a0be3989e624cd941e5dc942e53f920e82f8e62)) (q (ReplayFast.packedGroup 6 0xa68e6a9e58e5644c83161ec8d3a1f6a5251fdd12e4f98a9677591ca19181e60c581f69e5878e3be8e561ecd31a38797551c4c7b27f0432705381b2781a08a2cf8a96272831a2d787865b3818648683e226989aa09da32e5289f7a39f8e661448f1a5e28b367f082a21bb9ef684e87f6001800e31c83269768f0a53b45131caa3c28f191110a6c16a2cd87121e3414f05393e5093d57a4fc81a651f414f053824e07d81b20c6829a7d281b207d831a9e594a25528b620d8a08a2568a96472957a4b59e650a6cd9e7818b3e1e183fa31a8511053c24e07d831a06c87860539f4a0a68185173c646444424f17381b20939e05173c1b20c685ce8229e062cf878632392720fe81ae528899a30b9dae3a18f4e566978a5eb891e5d54c8f781a08a1e189a631a83f9173de061e1814e093c3ee486414f7768cee0798d9e781a08a2cf8a962728b5e32392720fe81ae09d824e09985ce015a66e3268f1a22687ee05394d5326c89a1cd9045323de0682289a60b183f931bc67a19f9ef531ac3762cf89ca1e18d9e81487e2221a3c21cd90e9221cb5e2cf89ca0dd8d9e2c48886222a79a7778a960b5a14200fa17a02c9e2e912864734ea6290b1c3762cf8d9e777a79a7d283762cf8a962728b5e36787162c482d6222a14207582c61914c2f0c68185191c64684c47178f083ab36787361c5431b017941e06c83aa30b83191fac7ae31a42d70b587e90c6c31a06c8a962728b5e1e19e0653f9dd647283fa4f98c630c38d6e633431b06c83aa0c68c2f4f9839b2a58b3e2e0941a0c78d6e2979f2a772a54e000831634e8399297cd6e297431b06c83aa30b878678183fa4f98d6e7da831a00047133bd8efe399871286f838530bc1b22cf8a962e0a77e26681e64c6912e06c83aa5288b3e2a593e635b9f2e7da83165b3800200e87420a88c2d0eac05e0ea941d1d5ce7e3d1a6a90eac1b231897f21d581b22a587862ce93e678194fe7cb83fa486830e0ea475756681b21d58c630c793e635b9f2a9698b0e366a5460f347575e28c629e587564864c6306c8b3e2a594a22e0a11e9df895a26697564c697ae201929e06a887e7ce4c3753f83f930bd78a99e94a11d5d4a21d58b6306ca7b2566978a528819e05a8b612ecd47e201945d2dcc7ba1ef93090c5c31680643c774c9c8a1659a6d080c1be18183c62bb82012abc74e4644a672cfa77d230d75a76b8e823959e9623092ed287c2ce1fa49971c3a3761c6492f55f8dd51f8e77276f478b25281e51d9d062712474b7ed9911173c42210985cd1b9cc8e32e46431f08641017cde201797f51aae5627ad46732d4a239190c87a23d461f226816648945fb0d8836650e45d70ab85d505dc16a05d83850a0c2825a145ef0068499179c2b60ab928d08ac22a4cc45d70d88b2e0e38e6a3958a7a82645cb2d09ba9171c98a35345670ab84823948e66134d29a22641f30bf81f10a0d79e4cb82825da448329ea00d0a0c2fa7a7405f0a08482017800284ba5020a084d2589a36e287405f0a084d206c805e2768786351872a52883da9509b99134c48201781b27d2953252844830a0857111dc0027ca441b34c97e90a0c05e0a081b24948d6e81e830e2cb841a11d831a0eae7965b394a20ea97f25e298d256643ab1d083662a99e46472895a55e83aa39f8e863998e3e7f0a046089431b0c38d6e1068aa62d99df20c686d21b69f6a96984822ba8afe2bd85ba33b8b8263b884e784867a72f447701782820c38d6e06c921a106caa62d983ee80aa77e648835a2b88aea0378a662078dc5101c6761fb43c30d89dae39ea63d0a0c18606c82820f08406106921a2ac94a1106c1b25e286e60178aa677591ca48696ce52897565eb836676b82fe29ca0ee8f48cce3548dd1101e7de01743c306c805e7fa83ee648a77e9fea34e2bb895a09194a25b397f25e297ae7ac9755091c3ee2a983060ef8246882428306c81860179f4a528805e0a08b2e2a98d9e0d89dae0bf8e7e39983920f0978a05a92190f0ddd6472921a5d597ae29c9f6a354a3d10a6d21a5289dda0d882fe1d38cce33b97ae233a0ee5e29dd65d542830179f4a2cb9fea0fb99229fea34e25694a25fc978a5eb97562d6836276b887e1f18e7e8ca8f3236a88ad06cc29a5fc4193201895e1d940fb14e8391038c2ca03e405f4c6805e06c878624ba12d017c05e06c9f2e06494a1017c1b203d831e0179f2a9698b0e0f380e20ab9ae65b3873e56640e317281dd017c28206c80e20c78d6e276934a07783c27caa5a62ba8b062c38d9a31083ce33e8492982893612786d285d863e19e86824428f52749808223e993a6819bf674888a247f805d0f0c1b207782820c78d6e2979f2a96984329e1431b19c94ed0a0c1b203881cb0f88f9d06cc9da06c82e207292920ad9326076c9da34ca58d072c1b227682e20ab89da351a5426bc41b34c681b20618e0a52841b306c81863ea96cd06cc2ae29e80e206c81da49e83e207241eb8689dda35a9e21076ddda) (ReplayFast.packedGroup 5 0x56781ba12047b36cb805d1ebc2e2963478f048941d1d3d54621547439e597211ced3fe9be423308ca2491c4cd9e57f44571a0845508bc22e42446871a1a5a109ecb2e09e46f337f805d1b0c5be094a02d1afc89665f462722598dd178e67686040b738c80b513dc95e3d9445f2ce9095048c12278143ab0178186529975a5ec8d5a63c9dad0e6d7b2233978d0b1c13a1f7429b7cf869627f412301781221ec87860179e52048c1220f683ee01799322cf8a960c6913648794a60a68a0634e82c6061874e76b9e623bc832601596d22ac978e77591ca5d683b25ec4327995878d0b1e08a25682d21bb87c22cf8a0634e83da52983ee487913664c8a962729c3e0c39f2e212a12e20096d2886975a7f887420308a8a77188465eca1363c8429b04883da0c694a60d883ee487913601799322cf8a961e18002583a12e0618d5a2ab874e76b82fe0a68ede2ac85e299585fe3a086265b4978e53c8eda0ea805628786c27b2a62a1eb8c1611780e613d412301781220c941af1eb8c31048c05e1fd82c61e1812207d8b3e2a5805e2a4831a44e91365b4836606b978e2cd816a0e681861af873a1c486f20a8a65600e83150e6c2c60c696d20d9812206b978e05a8b361e181f60fe87da1bc873e0e6959d1f6c78607d83fa0e6a65506bc2c60c696d244d913a1e1812207d805e06b81861af864677583165d6a65650b46bf06196d2583872a8f0a3c506bc78604881f60fe8942822412301787f601787e20178a920b187da2cf8a961e183fa0c694a65b4836257181221d0927e0308e821af960e3ca82a282281ae1bb895a26682763c6975a1f097b2201884299f8c5214094f11fdcdf64c747db01787da1f8c3e237d921d1f6ca961e18c350b1c2c601783270c987b337a97f91c5dfb67d74327017878679442c72cf87860c983fa1c5927203d83763678b3e272888681482c61f847171e183260fe83761c58d9e0dda79a45343270f8948e0c9814e0c6931e2cf8a96017a08a847913a529978e44d975a256899a0d8874e76b97b220a8e8621f82a23d3a15e00e81aa015959d0c9c14e0c6931e0c68b3e1e1911284782aa23094a50c6cdf6017414f2a594fd017c14e017941d0a6c2fe7f99dad053c14e0c681b2781829a0f685fa0fba08a2568a96061921a5288ab25e291ca0c6818676b8e7e3998326144cb3a22343275ee9506226429b1e181b20c981f6053a08a2568b3e2a5831a4f996ce06183661ce851244b87f65e2a0be))))) (q (q (ReplayFast.packedGroup 3 0x17f931e53c8aa677c81862ac978e4729dd60ea439b0178df62d796d24c789ea2a9818635b830e7daa5a61b68afe33b98ee77583990f0c1221e3805e37d81f61eca656175805e37d83622cb83c212096d2567931e8ac819e3a38aa639f8e860a88e6638fa0ea82f80c25e3955699244830178df65b489ea06143c32cb81bb7cb81860f08899048c78e01787b237d81ba529805e37da7de12096d2048931e3eaa0c606180c67ea8d2d120e7de0178df67cb931e159818506ec05e37d94a60178df607da6569f781ba0178df64c7959e5b4873e3c041bb0178df67cb81867d2931e) (ReplayFast.packedGroup 1 0x6e921d0a0c31a048922e52d936a0c681221e3922e52d83e29e0a34a0a041bb0f89279048c78e2cb805e048839e37d85d60f087b206e839a)) (ReplayFast.packedGroup 0 0x2830c681220a094a6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,66975412),(9,13423693340815),(14,8072368540183188),(16,8601229854833160),(19,2272956330990003364495),(20,15966584522796),(21,8987709010697890),(22,22859012653),(23,31490589),(27,1097668018799954570585226),(34,15146926041733),(35,4404040798632495157),(36,31859231381),(38,2165429058742013455),(45,13286391234193),(53,17212949250240),(54,16797136160921),(56,7612285319457925),(58,8177644760814215),(60,17555471041698),(61,17548613347999),(62,5119329512230500890),(64,7929769977262737),(71,13766483845257),(72,15478810753553),(73,8425176216738978),(78,8811378329066123),(80,7259960828305030),(81,2309849959943228694671),(82,4511425704497862283),(83,30254930577),(86,11565311006345),(87,17474106212880),(88,8847525982609613),(93,2995972832765969),(95,3699788614818142854),(97,93238),(98,27431608461),(99,53551245),(100,3665026476184084),(101,31455794829),(107,2153052636490177810582),(108,58781761),(109,14321486209675),(110,17553714658961),(114,17553713610385),(116,16383070527115),(117,1792492405704369972356),(118,6343374258072084),(119,34273578143),(121,105667),(122,17551164529835),(123,14179607584911),(124,2649236786990754065951),(128,1021999239505904765320849),(133,50420782),(135,10103414633011208),(136,3842321375841801),(138,435196650728413934655496),(139,37558921),(140,21646613124),(142,16452050296461),(143,8248834508279973),(145,7930867471692433),(147,7259959077118479),(158,23376048437785),(160,4059829604503010333),(161,20433912344),(162,1895035234288410121),(163,31333114533),(166,14664815966901),(167,12252775786643),(169,32124522121),(174,28103238285),(177,1182643180091755008696461),(181,14872049183365),(184,28501422229),(187,8318177033165452),(188,3897911195435290647),(196,42024595),(197,17554119155362),(198,32801309),(200,8988463446187176),(201,11270975617270334),(203,37587527688),(204,8595173534886425),(205,15413596713496),(206,572496795310984970644500),(207,1551522721221557243621905),(208,31855302285),(211,21515020424),(215,2310084218940545655962),(220,12805221466271),(225,38125447180),(226,5845323887116),(229,11089403298981900),(232,19657937923086),(233,3417148868537364),(235,19662106279438),(236,2182526809497419281),(239,11016497343630),(241,16380513033263),(242,21516594318),(243,21381065870),(244,8315216177731629),(256,4185966545633038886),(257,2180126902711820556333),(259,5640446101494409),(260,4511425704496542861),(261,30104680984),(262,7889561413790261),(268,16451647643791),(269,30115191854),(274,24203315844),(275,31320007333),(276,30645766788),(277,12805891771029),(278,30648912516),(279,10000957655759377),(281,10351220965264902),(282,64347885),(283,8213449220919476),(285,34273585311),(286,8597242521872944),(287,4040794859083426333),(289,2236279437563089458308),(290,12530342776454),(291,15829952975015),(292,15828877659782),(293,15829951401606),(294,15829952974470),(308,38125447185),(313,31320001161),(317,2256062974486942220),(323,1750498319348808218),(324,19533116224529),(325,10492234943714826),(328,25010198154),(329,31455796395),(330,31452649098),(331,31455794826),(332,4294053624691580975),(348,47219252),(350,7436843795895821),(351,4294053208592244266),(353,12942115888679),(361,695086813195011091823612942),(362,13288005790383),(369,16385488820934),(370,4259435575464794824),(371,8072711732822068),(373,11416648217),(374,8600680110843048),(376,2309344430060554751108),(377,12389929204245),(379,15829952974475),(380,25813917745),(382,12803060546075),(391,9912279120397),(393,8314521444956689),(394,16240656586797),(395,6274247718628900),(396,2310066204542036702379),(397,1118156606040701152273),(398,114883),(400,8318658068911685),(401,15767015103157),(402,17556279490229),(403,4511848055746157739),(404,16654588274322),(405,16655125145234),(406,16655125669522),(408,6274934910249520),(412,7444245411029359130),(417,64317093),(418,1811046918475095534096),(423,8529211855037588),(426,2106755068059937480847),(431,142874858212989383168161115283976),(432,16452052925583),(433,16998722261159),(434,48063654),(435,55673428),(441,8354394079863962),(442,14521590422153),(443,30254925972),(444,25461277),(445,4296761935680543),(451,25282045098),(452,17548612031647),(453,30254917797),(462,14592729737758),(464,13217531228209),(465,8949636802314815),(466,8599858832296581),(467,2079102966554844799113),(468,6768202503454263),(469,14644268689538577),(470,6768205724679711),(473,16241730836535),(475,6556823548657215),(479,8987161402635915),(482,14320815146638),(483,30221042205),(490,2290541591094637585),(491,14592728164372),(498,4406368689469977),(499,8386822111254031),(500,66699456),(501,3876132708717076),(503,3970782161124006538),(506,8213793760979656),(507,8315629300946989),(508,17548612031642),(510,15696547383940),(511,31865277069),(514,17549418643609),(516,56979122),(517,3736100264967216262),(518,23380213643801),(519,16451656322694),(521,1792384319381897815178),(523,7472301440264725),(531,15833585258121),(535,31327604873),(538,15970888681608),(540,8318657934755985),(541,31720030253),(548,16451657373322),(550,44),(557,11688643994617868),(558,577126495305366597022732),(561,2310120247737570400922),(563,5439181568529),(572,4511953607518925965),(575,16245767637132),(578,32125834919),(582,7188621538114065),(584,5849485163033),(585,13287192601221),(587,4602343636215881378),(588,4367415587696109733),(590,8811583144565402),(592,8987504870256287),(593,62496963),(594,14321487285390),(595,16383207117966),(596,8986336368877201),(597,16383071587470),(600,7257889295342096),(602,11689812091492881),(605,7046783062809104),(609,5985183859569875473),(613,4512127189824137386),(624,6451132996075679),(625,19257708261896),(627,16317441463973),(632,11970670340647492),(633,11969020535539732),(635,4421599726468171912),(638,1159160474497103910742668),(639,32805067465),(640,7755433906367141),(641,16797136153241),(642,16796599290004),(643,16797136160916),(644,4582214044957077567),(645,3876957330356753),(646,469914741051359855680754820),(648,2290613471667301393),(652,15491464528529),(663,17551297699487),(665,30254903953),(671,24199113355),(672,15490524457101),(678,4902700979855825932),(685,2347050116869593862830),(686,34279874207),(687,9997659120350228),(688,4264467271281181),(689,2182526808952676878),(690,1018473647945519507741355025),(691,11689678545656332),(694,7786519121491432474),(695,14250884808337),(701,17281662946454),(710,2347049869684561501352),(711,1659192255990739473),(713,23380213668425),(725,14595949406861),(730,1425709587712193041),(732,62490254),(733,2784586084132881),(736,30256771280),(737,15491464532640),(738,30256771232),(739,30256767136),(740,30255718560),(741,4404105247473181),(748,7261745783541278),(749,17555459489951),(750,61165731),(751,64345780),(757,1206513591393204647317671),(760,22279223282185),(762,34267545230),(763,12943197028411),(764,16243075664012),(772,15417354809908),(775,15965241819177),(780,4205392174315573398),(786,34286171823),(790,24192008756),(792,2355966680150235508377),(795,15490520279731),(796,61182120),(797,15491462938769),(799,16455676807328),(802,65919716),(808,33737496202),(809,53304491),(815,31871047845),(816,121548),(818,32122949261),(823,34287992462),(828,64343764),(831,34154060974),(832,16448965138058),(833,30645766797),(836,74784054865502219011070316880934038),(837,17548478867635),(838,4403268670215762066),(839,64309909),(849,64334004),(850,4257601786526325260),(855,4260955323380236),(857,6556893075553938),(860,10033596720490504),(861,1118157802722487996950),(864,13237654550507049),(878,16449771217039),(881,34291182830),(882,17556526153366),(883,66974958),(884,66972910),(885,34290130107),(891,28105073293),(896,2179892327468521247764),(897,31869474987),(899,30253596825),(901,221977),(902,16241463478317),(904,5857215542374697988),(905,2179891545427051039252),(906,24203315849),(907,32930613901),(911,217873),(912,31322360469),(913,7473132551356569),(914,7613109953176087),(917,215833),(919,4277344077394055348),(921,213789),(924,8314788395632653),(925,221981),(926,147229),(930,8315628489300516),(932,11082796700292),(933,1626272768751976856081),(935,28360124552),(936,8530109511592084),(937,2253738602598775321),(938,3699591022661129),(939,188199),(940,14523460508173),(941,201515),(942,217901),(943,4403485692672529),(944,12391154001033),(945,27425319565),(946,28501420683),(947,38609037),(948,211767),(949,1995749603165635162774),(950,215863),(952,211771),(953,16241463466029),(954,5780414628117017),(955,14592735267477),(961,15487835389582),(963,203589),(964,30253334161),(965,207685),(966,3970782161138707109),(967,11694759893809681),(969,8313139128191500),(970,215881),(974,217933),(975,2179928144047046416933),(976,211791),(978,7568867561991580686),(980,14588969297037),(982,4088545417140809),(983,215893),(987,7444104811786046486),(988,7444245549811274778),(989,27425315465),(990,14592727393421),(991,14661582138504),(992,66699384),(993,8174891275718697),(994,6556823552086183),(995,2179892327468521244692),(997,24199113351),(998,12885122301066798),(999,34273575071),(1000,10000958728975385),(1002,5849088801305),(1004,1588262417285523468),(1008,12003168329413652),(1009,3241227008094740),(1010,23801450149),(1012,8635318493604005),(1013,4087445898672666),(1014,34284602015),(1015,1968078748044876128906),(1016,5438644695569),(1018,2255885262690467357),(1019,171853),(1021,26201078134301),(1023,6838365632402564),(1024,7755433906366629),(1025,66942615),(1026,1116197322051418265829484),(1028,32126883471),(1030,12806027564709),(1031,2254760379191422638634),(1032,12253555608085),(1033,7473122464012341),(1034,8315629300957229),(1037,6274096696151588),(1039,15966584508457),(1040,6803180993979012),(1043,4403690326598131750),(1044,8315767545160749),(1045,28501420679),(1051,27431598701),(1052,2182738189799930394),(1053,16241463478412),(1056,15209858668683),(1057,7614214443188368),(1058,32122162831),(1062,970258356408856613380),(1063,53549703),(1064,13285581988373),(1065,30249679001),(1066,4402107280277009),(1067,8987710757367458),(1068,31734471363),(1069,30118296093),(1070,33216123572),(1071,62773993),(1072,34273582251),(1073,34273578137),(1075,6978554304994439),(1079,19257708261908),(1080,6839052829270660),(1081,11971292707461705),(1086,8950875489104460),(1088,12117487982637),(1090,14592593963652),(1091,4295743298379766829),(1092,50423860),(1097,4259572940050876556),(1098,4402140014942677037),(1103,30252827281),(1106,11978433962127),(1112,6131986694953485),(1113,14043775529997),(1125,34288017038),(1126,3608800588128596489),(1127,23376050819604),(1129,1903479536090854473231),(1135,14592726067728),(1136,32002907849),(1138,30255718093),(1147,4258024412402440724),(1151,14038132087309),(1152,7048441613074473),(1153,17482177903692),(1155,55672916),(1156,64346836),(1160,4582916079092530703),(1168,3681985729881463336),(1171,108599914646847932809764806429252620),(1176,8177095811617433),(1180,17553048041119),(1182,34274623647),(1186,55624276),(1190,19522378803217),(1193,2291068806920155668),(1204,16385488820878),(1205,7610893),(1215,6626779440683053),(1217,25949975185),(1220,2208643553781894681645),(1221,5660817687215626781),(1228,9998691795745297),(1229,3068086874804083212),(1234,28494080647),(1243,16448427479207),(1244,15490927661728),(1248,4296555238283807),(1257,14038112411661),(1261,17553720187579),(1272,16243075667108),(1277,6415946446025239),(1284,11979107934351),(1287,108628),(1288,19526681647645),(1289,2254563516436635204108),(1290,34150109224),(1292,19593789455901),(1296,2254372059540108313),(1308,5046603687848586257),(1312,2182526808958448145),(1316,66940596),(1319,4295322534408691854),(1326,31864998442),(1328,7049266503930420),(1329,8950866227009601),(1331,20199949),(1333,8316454739974189),(1334,16247378249356),(1343,30255717009),(1344,23384642853449),(1346,28494080651),(1354,4258624337328019593),(1357,25279679543),(1359,617697189192352748854124687),(1360,19352814096),(1361,7049264363806857),(1363,7895884148031541),(1364,12530342776463),(1368,8985372407709337),(1374,7259953953513999),(1375,8988677133917858),(1376,19734845469713),(1380,8354806125139084),(1386,32810025081),(1387,16796054013592),(1388,1163827537165161588667027),(1389,4511425017169654925),(1390,7472305213336128),(1396,8950598596857908),(1397,8949221254522910),(1405,34274623118),(1416,32932973188),(1419,16383207119502),(1420,8316453933619245),(1424,30648126089),(1426,32932974757),(1428,23794096772),(1430,19364384388),(1432,7047339142615684),(1436,25010984591),(1437,31320001165),(1438,7982875949593),(1440,30241013390),(1444,2346201817042747686455),(1475,14594346117696),(1482,66682944),(1501,7191368841861137),(1505,34154072750),(1531,11725002245199964),(1550,4403831274281687125),(1554,65089),(1572,4402949244878872597),(1595,2272956331818542517910),(1597,19527747515417),(1598,9856644067895313),(1600,32945579700),(1601,42803341),(1608,30253331089),(1612,30254925465),(1615,34279874190),(1617,16785837707784),(1632,1144955796130354849916940),(1635,30249672849),(1636,30252827289),(1645,28359862925),(1650,28367202957),(1655,6204153847118893),(1656,62235277),(1664,32123737741),(1667,2995972833294873),(1673,3753903964982386765),(1676,16455824940206),(1680,14661583975062),(1683,1533938094405071377),(1684,16455825729186),(1686,7894517286252685),(1707,2199835731973388825),(1718,4258022347714615820),(1730,14592701903381),(1733,25411275413),(1742,8177301155289736),(1743,66649153),(1744,15829280312975),(1745,4403688127314588205),(1754,11442150190387240),(1767,22292655802901),(1769,66968787),(1771,32124524170),(1778,16243074091148),(1780,4403828865614538797),(1783,16791486146613),(1788,3825679607854871173),(1803,1750215465683399185),(1807,8986886527348377),(1849,16243075667084),(1852,25146241683),(1855,7330603511881781),(1857,10068167183053329),(1872,6203734124157453),(1873,12942928595084),(1882,4406372984437273),(1893,16654588274325),(1894,31588436629),(1897,11759150178277902),(1898,25140739734),(1899,19662508932637),(1900,32944540872),(1901,4439367835568378503),(1909,59087561),(1910,66968763),(1912,15489718391438),(1913,27836912270),(1914,15147331818117),(1915,30253355662),(1916,17548074373785),(1917,5984022775561750540),(1919,174877),(1920,14590178000940),(1921,59091616),(1922,15146924716692),(1923,13835339641494),(1925,595922200399177536163624086),(1926,3243013714489876),(1929,22989052548),(1930,15489719176334),(1931,16935246204054),(1933,8212552506230932),(1936,30726761),(1937,30255718605),(1938,3609223353591687177),(1939,14183645126737),(1941,14177456418831),(1942,31333126341),(1943,32139233480),(1944,211743),(1946,8172134151246361),(1948,32932193957),(1949,4006810749039628455),(1950,51728549),(1951,32932193941),(1952,28506688165),(1953,124653),(1955,62245035),(1956,32931145381),(1958,32930615461),(1961,30648914085),(1962,24203315853),(1963,32139233448),(1966,8847524773337740),(1969,62248101),(1970,6838640511356036),(1971,62773988),(1973,16862759955090),(1974,34288006839),(1975,121575),(1977,1126911498020117295633),(1978,12393570708109),(1979,31453435535),(1980,14595017222802),(1981,32808217236),(1982,31319215759),(1983,8529765377337492),(1984,31870771879),(1985,4295778346932706445),(1986,1154455513346898949663),(1989,31871062732),(1991,31870799016),(1992,32935078037),(1994,34291150495),(1995,66942647),(1996,17486885510315),(1997,16792832002101),(2000,21516594315),(2001,34273574542),(2002,30248091289),(2003,19734845469716),(2006,34273584281),(2007,30254925989),(2008,14868010840724),(2009,50381376),(2010,66974966),(2011,25950237329),(2013,25949978769),(2017,25146769567),(2020,19364385929),(2022,29710172319),(2023,24603868826),(2024,30254924433),(2029,51734693),(2030,146201),(2031,30252828305),(2033,16797136956100),(2034,62248169),(2039,14042972367501),(2040,8989294401258658),(2042,30252806801),(2044,33200881823),(2045,3500503712831706249),(2047,28505338485),(2049,4257037183014418961),(2050,13286388871825),(2052,4406372983910934),(2053,8989020060222626),(2055,30256742041),(2057,2183830766005546516),(2058,13834129845393),(2060,30256742553),(2061,4406372983911449),(2062,11971292707437081),(2063,23381431069204),(2064,29711496882),(2066,14661857919129),(2072,19662099986958),(2074,9998695281210393),(2075,10915477798539807),(2076,4258024136435341862),(2077,30253596313),(2078,17548613347993),(2080,30251778705),(2082,59091664),(2083,146193),(2084,19661164658202),(2087,4155541796699674),(2089,4601566138550009496),(2090,14872046561432),(2092,27425327757),(2094,4263157299952153),(2095,19526673773585),(2096,11056628142729757),(2098,19527755381273),(2102,25140474513),(2104,6836922257056388),(2105,9857678894709273),(2108,19533124090388),(2109,30252831392),(2112,12874072276625),(2113,16792828323893),(2114,8670227180917398),(2115,10915272581729305),(2117,5921439235773062),(2119,30256763537),(2121,24202299088921),(2123,66974903),(2124,23932512403),(2127,12599998097555),(2129,2093475991198667276),(2131,19657938711054),(2132,27417975428),(2135,11757088458445326),(2137,14252096446097),(2145,4367592540483716258),(2146,20036262538),(2150,16245767606917),(2152,66972859),(2155,7047339143139972),(2157,34291178679),(2158,8847524772546700),(2160,34273584287),(2161,23381421615641),(2162,30256763552),(2163,4403894786731016),(2168,19670831480345),(2170,2143431396337335214212),(2172,7448935515048132113),(2173,38401764895),(2175,3241229961411097),(2176,4511425704483954829),(2177,6677218756628),(2179,33193800328),(2181,28507736741),(2182,26749511816),(2184,11635106588817),(2185,2032968233056112547972),(2187,8318658068952716),(2188,33193800340),(2189,14595962014349),(2191,16454879106703),(2192,16385488820896),(2193,16383207118025),(2194,19364911748),(2197,64343732),(2202,3536461239548154380),(2207,960764735757185739293),(2208,1533938093599765516),(2210,4602202692574348450),(2212,10068163423644689),(2214,16455819415183),(2219,30648912525),(2220,19661701529105),(2221,4602343361617167522),(2222,45775857676),(2223,38267547167),(2224,34290114223),(2226,4185544539601449621),(2229,12185801661065),(2230,31452649101),(2234,62215845),(2236,3500820990655270020),(2237,22183746186),(2238,12528182637079),(2239,4474264337791513),(2242,19533124090380),(2243,7469548514339352),(2244,12006477221910620),(2245,31452649093),(2247,8947704862375479),(2249,31856872068),(2252,66972893),(2254,34290130155),(2256,32945576116),(2257,9859949053882897),(2258,30252810385),(2259,30251761809),(2260,34291117679),(2261,34129113616),(2262,34143793736),(2263,34282487967),(2264,34284585119),(2265,13286388870289),(2272,25140739731),(2276,15969947823752),(2277,25140739726),(2278,8847524773337796),(2280,31856872077),(2282,6038981728046451734),(2286,29711496874),(2287,32946903732),(2288,7931145443436184),(2290,19257700396052),(2291,34279880367),(2293,8989219225161350),(2295,7755433902163608),(2300,8389985925420710),(2302,3735817413582200452),(2303,17555470255266),(2304,5992346304667178),(2305,14538715573272081),(2306,31856873637),(2309,4511425705306038413),(2312,24205675145),(2313,1792384318899919327876),(2315,32126885035),(2316,32126886571),(2317,32126883495),(2318,32126883469),(2319,4404040798633028260),(2320,25945781401),(2321,31853726349),(2323,1996074744839839223940),(2324,8316453928336429),(2325,14388324033169),(2326,2208609392785905769614),(2327,4185967233640484909),(2328,31326309001),(2329,8326479100428),(2331,8989219225161359),(2334,31328406153),(2336,14183645102673),(2338,13286523088527),(2339,16860746704530),(2341,62740111),(2342,31856088719),(2343,14321487269511),(2344,12112909062693),(2348,30098126969),(2349,7258857692535430),(2351,12530342776457),(2352,15828877659785),(2353,16448428265639),(2354,66699292),(2355,15829951401609),(2356,4406372991777305),(2358,16448426692230),(2359,7257891174359055),(2360,30645766793),(2361,61164169),(2363,25010198157),(2364,12805221470373),(2365,5922471102452356),(2366,34150112302),(2367,4530145099213014178),(2371,15241159205464076),(2372,31319214733),(2374,16241463417381),(2377,32808217284),(2378,53577325),(2379,61179560),(2381,8353289994586260),(2382,25953123993),(2383,30254924441),(2384,55666805),(2386,32140284584),(2390,8316455009966139),(2391,15973171958408),(2392,11978433175173),(2393,25280464532),(2396,32946874533),(2397,7048441742037636),(2399,66958011),(2402,3825396133021411864),(2404,2642467109434776632857),(2406,31858449579),(2409,66968759),(2410,10068163423646225),(2412,32927468173),(2413,64345812),(2414,5921439236297348),(2415,17548748608666),(2416,17553723324064),(2417,8633938723817608),(2420,34157218490),(2421,31856872085),(2425,31870799048),(2426,30254885445),(2429,6450858252650632),(2430,15489718126728),(2432,15489718126601),(2434,30256766665),(2435,8988468927568942),(2436,11971017158466116),(2441,7261744984531480),(2442,16798347274957),(2443,7191378381820492),(2444,34273578134),(2446,2356471999337510821538),(2447,9998689912501265),(2449,8072368135432852),(2451,19526677969434),(2454,62245027),(2455,6766960581055040),(2459,16317309628629),(2460,15829951401615),(2461,49378979),(2464,24203315861),(2465,16315023723140),(2466,8600133716494996),(2469,19661164658205),(2471,30256759449),(2472,31998188233),(2473,17551303479983),(2474,6026879402484973073),(2478,17551303466641),(2480,2180758780640098328716),(2481,16655125669509),(2483,3736205401867753608),(2484,34145354318),(2485,34131198488),(2486,34138538548),(2487,31320001173),(2490,2254899825121440793),(2491,34279878319),(2496,93859),(2497,30240748174),(2498,32943220404),(2500,12390349482628),(2501,33737497771),(2508,25010198159),(2509,30112018996),(2513,34150087289),(2514,34274629279),(2515,15491462938257),(2516,15417623245366),(2517,31769116),(2518,23666706056),(2520,44089896),(2522,12803069782666),(2523,58806312),(2526,4602481962477764239),(2527,30256738961),(2528,30251761297),(2529,33730407566),(2532,99905),(2538,17548748608671),(2541,3507137474295722448453),(2544,2253878925622256140),(2546,34291162799),(2550,8987504601816591),(2551,59063961),(2553,10071464107324433),(2555,25945780878),(2558,30253593233)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27626,get4 s27626 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27626 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a98262096860a8b68b9e3418f1650a46a70568136453942a0569e2601881368bd8c5d162d4d20179345056ce86056434b5c5805e4ee415b1888ece100807696c844a8bd845204c8ba215b858a05690c61e7834a43a86a5162c616100a51201d9652177856e33ba76e1148ba28bd818e2229e7a3b3858a23889b66ce877e79ea39215ba63219687cd221dc5e7169e4271947cf54d8185162c58a1588ece06388f615b856a2ba9f6a1f388863cc8d6e19681861ae9d1664d82227444c47317a76d100c5462264143063889608ba24a100903201e814117bcc4617b8521340cc424db8d0212442a70a9a5a692f4d030069f2e3405193160a4f9456d77e5e38dde5e4514f3788ca143ae5be19643374c683364c74c979b5930d2f5e5a62f540bb310908a931849235b80ba7da8b06325a459418d00a50a5047096806295d45477229d2e1519bf53ebd0ea6544f176cd98fe1299b2130fcc3e2524c5f710993a1299bf5309d1364458dfa4344c23220a49d228d0622284be74118f022f9883a2f88f163eb8c5e3089d31050d0463bd8f022f98c2620e81413efcfbe74a50eb70684a6715509b709854672b50972e68491424dd8a717859e7574f033c09d71228c83e653489f2279d7222788a1418c83220d9955161c58671044ab67084aa68a404701190992f9cbde2f99c21411cf467604e870988e8540cd90e65685466494fbf3ef9c41402dbf674a84c264e4fd37269c121519d5d3efc4aa6fd4fab123848a2e680061144f232279d7a3c89a2d228c8a268b44b775c9a221529c9d100c4b61004fa76a1996a1569a5d3e3dc12757855a6874f833718dd69c54f67776a7163734f0b3c29c5d03ce5a603c84953bdcef67174f47707854672944b73d184aa12d990d3d3da5e1519a653d1dc1e65584a6716458b75b994e12d9c51160c58a3d19c621609cad162dc9a758858a7134f47167859270c4f337569c4e12d99493c8c8a275c4f0b673855a6ed489f68988a62279a211f3dc56647820a69845971f39c6270c859669847cf3c287ce1629a893c2dcae1689a653c0dc161519c9d3bfdca21519c193bedd7e1689a7d3bddbb61519c313bcc07604e818107ec1fa67b4edf0829a693b5d3c6384d3ca37fcdda4f34c2b3848c2a37f8df64f04eaf48595424784e9b5568df65674e8f3009ead3a1cc36226421b4308909083c21a654820e6384aaf2ab850115fc06a93d428353494ea37e94f106cc57e0a081b139ed78a5df8df25e34c2b4ef8dfa4f4432730a832539ccfe24ce4e531718a3a4724ca37768ca23734e3328e8a3e313a2b538ad72a6129b3d389cd861bd4e1f4e293c637d93c9384d38e4e18df24e442134f1a7564ee41ff08498d607f98e1382d3924e38dda4e54213081821265a4e07566958a37c959d15fdf665c5415f485815e486456f3e0a74692c97f915ad21e4858df248644c763198ba277984512fc57e15b856a6a244bb12e990e1319c1d12ec4be12e9955380c762061421b086820669f4deb32185b2966864e367978632e423f16c8c9e08f4de316c9a01050db6a2f8411b13a824202785ae050a6a2046885e866497725d8dab25f9775258c96247e4d4f303964125dc97647e4d3305b93a134bc93688f4d232a89371339d6ca59b875e5654cd733591a606781aa4774cd745e944606993e932ad34e326d3a232c93c9287d7e22879521323ccb25e44c6b0169009318c6921a3a68914dcf8e38085363894c538e688fe23d8afa8804adb3b38f51190c9be09e86422b64c370169b9130bda066fd85427224b636fd855a74b4ab301896612abc06287a4a1f32c977d27ae66e1b9491f1538e71240ce2a112807e0d348c37a6874a112488f0f79f85221c18204d81321c64857686a342685484b2a79fb63f480d9210ccb2189482b4c78cb24b9480334ca30e4c947f70a58f791f8d72632c96f11f6d6e61f196f11ecc05e0598172476478f53592fe05fe66e381417b05e8fde0c0830a05f473f32ca1451bcc3d60c18ed51b6df4e853427f240827e2229ff50b1c9ca0b1463f0ed9de117fe62a86145670ab8175120cd8a36396dd0a0cdfe0a044673488d26281941d0f0cc0238643ab39e93310e6c19e068a60d0afc2be18fa13107ed92e07e9a690c9c4663ab8cd50c6dcc62779cd5048c18e2d1a415017c6f2048805e0a0cdf65f841f32cb8b365dc41230178dea2d7805e1e389be29d831a0488aa60a08b5a5fe83c20fba77e2b899228d397b25d68c62201818635681f276b42830c683c25298122091e77e9fe8aee09141230c6878e0e6831a52983c204883e206f9681048c31a0ea81220a081ca52942830a0831a1e381865b48faa4c741230a0831a048878e45691d646ca0ca1cf8e663bd83250eac2820c681221e3805e48b94b64cb96e20f882ae8328e6a3d7a7828d2976a46794c50a0c31a0a083aa0d897fa0f09fea5e39f2e226818650ca64d0f0c1220c6921d0eac31a0a09f4a52942830c6878e0a0839b175931d) (ReplayFast.packedGroup 6 0x330412710d812a07f80463219d46303879a130857a04987d115ecc4233ea4c29b344c307f84c275141ff31085c207f412b04a823d12ec4ba6354127310842233b812510dc43606c44bf920974e5df895e5ea44af22882ed10dc4be011879a15e84363218cba12b86163818c0e42f8de213e822e161457b1e684be15b804610d8c862268cc232e8b9a3039a322208e0615e8582252a49a30b45931d78185160c0461e68cc210d84be3218cba2e69a32220856e381857a5648aea2969f6915ecb6624d88de1618dea90c8533292a1a112bc04610d879a42f851618384ad145cc867b144eb3b38381130cc8632f44bf15b804610d8cee33a84be1e6860242f84ad12fcc861078c0e04944bb649854264344b76be89de76144ab1ee87be1e244370118436324856e12a9dda8fc44ab15b804610d8c927f284aa30381b2776852618084af3efa76d12ae49a2dc84268ff44a761e988a153983110dc43608f44a365e9a222779a35124c53a69944370118436303841e12484a20948946129860a8ff9191129c4921288252251804610d8c0e107a3fe1f444a3124859606c860a381449310d8046303841e12481b218084a2160907a8ff44a31809191124c49201184362268c0e1078452005a3fe05784ea681449310d8076594804610da44616581b21808e0510dc436174849110dc436124c582381443710d860206c4457620857a60c44379db8fbe0118bf62eea52e8ff856d100cd0a95c432717b8f810bbd7565d68df25d342bb9cd960908dc236776a5a63e24047011823d08dc5c2340422312f8531083c4ba6f6992e1309ce1018c20e018992d04ac60e06c404774b804604a8fca22684a212a41ff3409f3104ac04607f9bca13282ba22681fe0119bca132822272a9d8a04a8faa969a4fa164a45104ac22272a9d8a320823622681fe0119bca1329e7a12d9d8268b812a158a4523e68fba3ed8f0e3ad85161b8a55a1b19e721158dd276391ee6e782ed0aec5ba3108492001845218586125e1a45602e422307f822108dc1fe6f2804630e828d07fc1fe12b8046226823616e824a1854237226804608d824b132854508dc04618585b610881fa2dc80f107fc04606c81fe31085ba092860e09a849208d909d092c04607f85ba10084ca0c94237310849202e8c2233f41ff3a1804610881fe132a2f6006803203cc0f215b41ff011823606c8422226818e42681fe40ca2d602984d6411822e9a88b723d3a7ee03c824907fc18e225889a3d18436185849e2f982ba01e965207f4437226909a31e818e225856216d8fd207f8f9a0ae8fba3c08f0e2f843278bd8d0600690950a0c0ca4af424b4888fd108dc89a944854507fd09a3d38efe58b820a93741fb0019659011c04606c414307f81f9011c0461e6411b04da2f5018cede737404771081420468062181860e07d8326127821608d84360908252092a4966e382826e48bde011443704680621838606166821508dc6061838216096823609a82623788efa63f843669541430468062226860618382163a186a61614063046832605081b2018889a180885e925967277685a21299a2e4248289129c4de925889a180849e21684a60a045a3925889a180910e16895a236f8f8d217c11a0c9814206c80622268602216859b747859a69b485b0a29a05018c136789a2f601884f90a0c282657483f387859f01797210a2d35205991a9050dd2e05082231678899050c326088812e8bd8142226422374b83260468402137993a2168bde69b858672282220a282ba20f9d25216c32674a4047681804674945a33cc8f8d167da061529c89088dd2a0889d210c9c11a0c984e22268f0a1288ef513ac16693243270c99d2d12bc2626e44327226811a0c984e212adbf61569a050c9c11a138832637885450c9c11a13a993a128809604684e21278fd20c99099129c096747832674c44a304d914e15b4437082843615885a218682626e5443710d860218391a910dc436181846345b805e47842831679949056c0a276d411b056811a1e682810c9cc7a36f859e0c9415b710811a0569cbe12c9d2908fc79a06c415b08fa4e6056423f710811a72f84ae64e415b0469bf61289cbd046e76e04684a609c815a08f9e7a23f8f2239e423f3ef885e31c9d26216889e23f8e79046e76e311811a06c815a6819d2e129860a226854a722a4f24309dda38181863a3823e1188c1622144a70569a0608492d615a411b226a4ca046815a681816605782766db42ef9328172456411b50a815a0469e7a23f8f22456411b6f2811a16c8c3d046c89a93284a623f910e6f28fbe3179d263c5811a0bb8fa6245a6d25ea44a73c2915a3c8817212a84a530fcca633f9f329258c3d112dea61128b9e8c54f33167859a443a4963e94f173efa47a31749b72ba9eb923dcaea86e48e320b9281229c05e48d488b01796f112ae46212a47cf2bba22d129cfae81c87ce1299c2222999c11f3d95a22998d51a9c24a58c415b056813606c914e)) (q (ReplayFast.packedGroup 6 0x43f951a51e96ae0c581669f0957508ac57a0dd87be7818792822895a2a5832e3f686a60798b42775822a0009f6a373a12e35a8d621fa8ea20a88f965518cce1c585029368f8601481660e18e6290193d508acb3a822895a3f69dd61c9864608a83620bd8fe28a496960ea951108ad45a41294364f680ca0c5822a17a93ed15ed7b20dd87be78187922a5832e3f686a62d09dd615e80027da8d6a35887ea3a895462a58b5e2268716048816614085f667a457b7818792775872615e875a22682a20598a827bd99ea1a4a5c617dc5f653c47bf0dd86a60cb87be1b38fda217a0360d8917d217c5d646147bf1ef86ce3f6885e00082e2351a12e0cc93f680495f1217c72621697b11efc6ce0ab8fda2d087be970875a216e036934836250d475b22681660e18e6279887591efc6ce3f687be00082e2351a12e0cc93f680487d317594091efc2ae1e1872678081660e18e6239a9e623d7a03a1d6d6d274194a50cbc32e1d697ad16ec3620bd85b91d6c32e1a98376775875a4869e060f997f21ef872617e8b3a226816698f9756795a08e2a647bf5d594a22da96091d6c32e1d6921910dc6ce460843659e872646f475b1a983760cb9dd61d647af0ab87ad1d6c6ce0ab889a05983863988e6e7988e3e1d69e5685394a11d6d7562a6819a1d647af04a87ae3da8e7663d83860d881664f747af0ab881a871873a2dd97610cbc6a60cb87a35ec8dda5ed432f0cba3551d4c6ce0f987a21d4872635182e246f8dda0cc967a50247a348b9d6a462475337691868bf91d50cbc3761d48fe20cb86ce78183e61e2d4aa37694a50cbc0ca0ab832e39a84d11d6c3e65a04753775a3591b8c3e61b8432f0ab8e560cb46e31b386e235182e20cc95d11b8c2ae1e1872678081660e18e6239a9e623d7a03a96494611a9d2360dd86a63b5916e4ea8fda39c46a777593990ddce2a0dd91ca28fa1a21cb43771b89dd60dd86a60fe9e0650792be4e282ae1d491e65ba97022dd944d1d4c7521669d6a47a47530ab87525c196ee2dd94511a9c6e24af86e25c8846238a86e20dd872a4e297261b981e61a98752507864643496fe06183162b181a6556475393496891a9ddd65b9437738a8b420dd83fa970437738a8d9e7cb86e22d09dd62d7a1a20dd95f67768a3e2928d5235a8b120668b8234b887a25687124e286a650792be26f8a7a1d496ea5c096362d4880685782fa8ea47531d4a03a3da846238586411d4d1ea5c196ee2b196391b9e5a67d1843207746e320f86c737d868d1a9cc6e8f0468f01793c9190d6e68d18185031cb2a03140a32a59dea0288115184ccb251a45ef7349d4267a40ab45492e625a92f5028c0a202a9e2d16eca7a63d82ae35c422b0598229168c3060f69a41166d17a017915d165c77266941af77a89ca047811687a80a206b458f0b88331130c2ae1309a99160d6da4c9a2fe52b457b0478b5e2728a9619182d604580a230ca1ea1a4868e7bd44db2cc84d70da9ee5130cb5666b44af2ea8bce34f95ad123ca7a0ab8d7283c443745c922a460a2fe474426b09a8619082c20a5a4963d0f1c9ca27a420b1d682090d0d70e1eb41db4d793d248e82b207643274b185d651442a7925a39508fe2be4cc4237949850213b885230e9e59088c32a059999e2b69a9103cc29a5078b2e03c420f51780ca460420b1d4941503cc0f281a4143356a10d04ad1ba50195ce2dd95ed049ccd24bd40f339a8e763d78641033d02657740c72cc977102ecdf648f40af02b80c603392dd02bd1f60349155018d19a49a404710d806208f804616d80b9011c1b203c8436018823e16d9efa011908a554a5a6418404703c8436018823e16d80ae011860e15b9ede126a5a635b8c868a6846a33e893e7da8aea564812e86286b200040f310d806208f80461329b422eb9ec5018c06210d80f208f80bb13582a615b406303c80ba0188616049806203c8436381856e08d8221049c06203c80ba0118616952856a083a76d018c06210d80f2381856e9699dda0c983c5018c43601884da03c80ba0118c863109a3233d8e0615a8cba330821a3029de604a812605084ae7289a7e1639d55050da82655820a75d412b018804610d8c4203c8c8633d821a22684ca30b406303c804604a834215e804604a80ba321856a01888e632f9f16140412b05080ba1e68ead03cc1b210d823e16e8b72108860204a80a603c412b08f860210d85ba2dc812a10880469db856e8ff8c0e402420f050a446083412b04a804610d8c3a7c741ff258921504ac1b210d84da1e6412723989b902ec04610d812a049848e09684c27c0a44618480ba07f9061130c48e18281b1123c046049848e0d084c215ec22238144c3123804604a81269118436310a4c242f820e9db448f011812a049856e1239dda7c1448f011a44642f81b21e8a76e095820d049c12604a8436011823e15b81b207fdba62d9860a9698bd61238aea2c38b9a1b9412710d804604a812602ecc4232185ba33d9a3202e898e) (ReplayFast.packedGroup 6 0x4ba946e87896a9088cb3e2a594ae5ff861e5b6889a1dc817d081ced60818e2a0319e060f9a08a256a53e07d80ba063889a05982222ce8dda1608cb20e5940e34a8855160d5e64bc8d5e51d42232268166529822a357960d081ced638a80c678183e6822895a02e82062ce822205a8dda2268cb252a83971178e6e39d8f3a3fe8ace0e1c98697a8db1088cdda5e4420702e81f638a80c6781818e2cf8c621c98ed61e483e62a5889a059817e5fe94a61dc96d105fd9de05f8d4905dc6725cf40c702e839638a820603183f21608175081c22202e9789031ce2a0e580ba05d822203182061608595081c39602e8e2a0888176031859605a86ce07d83e61e4818e35182e2081929220082b6662420735182ae0e1998a65c8e621ce9e6216e8206853459735182e21b392ea57790260ab8a7a2e59a9e0f9946d031c39602e8176088978a031858307d818e2268cc232ca005031c0c60e580ba38a82221c9978a1b3931a5d59a4e5b340c705d8e2a0e586ce02e82221c9978a12080c60f985fa82f89be398867279885824ca94b25efa14e0669ded160d31a5b3a2fe528439708893c505dc22238a80ba4f481f21b381762a983f25ff91425e59146383816a16096160ad859652ba53a1bc96da59f83660e5a0c1165c16a23383628a097ba2649761160c0ba5e5816a0fc81f61c996da063a7de16594ad05dce2a08893d21b380ba07c85821b381f24c9979658582ae29e816a0e1817639a97623958f5e839881a279967e1f0875a1ce83e67e6a1c91d6c2ae05d976223385ba98097b9160c9be38a80ba1c993265ff979616096da22694220f98d920d99a4e398976219c8d225ee42231e28e2a088875a0fc80ba22687aa32c89191eac75a37680ba5e4478b37f875b38a82224f280ba07d818e1b3875a05a83f21e28e4689a97591e2e69e2bb83f234897b2233a4420cb475b02e87465e7422308a889a07d8e1250782ae0888e1250785d638a83e60cb475302e8747376978d1b8c3621ea46a70d9867117dc2ae8aea03902ec5f602e999220f45f717d86e21a9805e2d080ba2a98b8225691ca664a77e7758b5e11896e65bf97262a281a22ce868e061830e35b9f2e87c9f6a1ca968a3988f563f98afe36184668c298ee36c81561b58cae23d8c6e1f089e250746e317d805e02e8b42807999251246a702e999238a468f2018a8a2d682fe3568aca3d245f717d80ba664938917dc0ba664812b37d843502ec12a8d283f617d80ba48e805e4b040bb17d812a8d283f602e805e4af40bb02e92310cecb520ce45f704aa34a0fd883e04aa34a0fd872e17d812a95f94fd17dc5f604aa34a0f883f6269a08a5078d261a3967a37d8e091a3cdf6376945517fd3d2017972d17dc12a8d283f610d45e74ec805e5c144371a397250e0d45201793410ddc22a4c6432f1e294a108ccad636c420b1d1820904acb42775837604a898a4728b8e8228a3a28f8a6a0f986ce78a82320cb838210d923a4a4925a2e5932510dc6ce17d843617994a216e8b9679245e75d885e652b45f74cf93d24d7939e45c82f6032a1cd08cc8828b0a56208c438304a83762d0898a2e3a08a775832e08a8d460b886ce0f983320e095d61d486e2179c0ca16e43834d88dda4d9432f4728a3a78a8b422628b8e0f98a3682288823949dd61c98232002800e9588382338893a369a5d27a185c908cc232889412b04a931a0cb812a454432f04a83762d09dd60cb9e062a5879208a85e6000a12e7da8dce35a8d621fa8ea23e595461c585029368f8649945e778183e60798726191931e40b92b249b92560c590aa49d432f04a86a60dd86ce0cb82e20ec8d26351857b1799af10eccd464a5a58a0ad9af10cbc3760cb8fda1a986ce2cb812a1e18b4277587260ec8d2698985f62e28a3e2269256117857a39845f778092b24958fea4cc81863988d6e15ee1f24bd43b34b892fa49792b6226896e0ec93324aa8e6235ba1f10cbc12a08ad31e376932104ac22a04a9219083c43e97d412b08a83760cb8fda1a98b42775812a822895a5fc8b3a15e800284b9f6a373a2fa3548d623338ea20a8954608383620e38e6239aa40639598fa5cf420f8be945e51f820e2ec8a8e63e8b52393980e3db457b3f697f2079872619185fa52882f60eaa5aa0e891060c595790eacb3a560412b08a83760cb8fda1a99dd61b38a7a0ab83aa15e812a1eb8b9651f457b0ab9dd61c985fa63d8e6a395857a5cf947e0bd98f915ec72617e98f63989e6296a94a10eac6a60dd86ce0ab822a0cb8fda77597625ee8b7652b422b0dd832e3f686a60798b427758b5e1ef89ca7818a961e4822a48783aa000a3de7da8dce84b8d6a35887ea3a88f96551857a01f84029c485fe2c4457b140a4da3e191761f2918d0eac1e63f68726191900e45f91a247383163639aae46a422b0dd87be78187922a5832e1a98b42775857a08a83aa0009f6a373a12e35a8d621fa8ea23e595461c585029368f8653843ab3f6872619181e6))) (q (q (ReplayFast.packedGroup 6 0x5079e062cf8a9682281ca0e780c602e83fa0b49932281803a34d824601790d20ce89ae8a2a3fd0c9c326014805e091839608ca7fa256843634996e60e1950d0e5c246072805202e843634983960d8805e11887da82f9dfe98443970c9805207280c60cecaa60d8805e11888ce82f96fe398a60a4709dee2039e622b88cee0669c3e085a0621dd81850c9c052072805e0ce839e01783250cecd2659e92bd072c05201781ca507944a0318c6e87080ba2cf927278183e2168805201782460ce84624af968a0e5816a982a30a7ee86410e5c0ba0318b3e49c9e060f8a08a256805201784625a296fe05a94268c2869639b86ee3ce8f1d0cecb3e017968e4b191ea58e836682f8e6a39b8e563cea34643796ee0a8a60a1bb8f1e179424702e888a01441cb014805e0e5944a091a78203181ca3c4805201797264af81865bf96e634982ae35682fa0ce4397014805e5128052017950e03180ba1cb818e33095f6776a74a36e84061c443230ab9af1074ca760c881d24a18b964bb43234fe81b649242077d28729074c36282ea03657841b70ca89da0e541775ee88ce48940cf5dc8d26033405306d817601480c602e9fa21b3a082000a12e3f681d264893a24e6933a06193c695093aa076cd5a0bf8d75074dfa235186ce0b8935a48d833207641b722680521cc817616380ba063916e0319dda33380ba32a8cc2014800284b8fda05b9a3a4ce818606d87768f3935106dc1b64f293aa06885b906dc9664ea4177014873504ad7ae0819755014c0520c8a34e781812a16380c602e8e1e1c986ce3308caa4f2817628c899a2ba8b929f28a3a06d85224d393764d4850a72441770748d264e693aa4dd87c621f895e36381750c8c0ba014848216341d31bc9379014c0520fd8e1d014c0ba3878cc206387920fc87261cf80c62d784d614b89ca8228a962cf8c6231b81ae08d8c72074832279d80521a487ed0c8c32296941d3031a2c233b8d6e35a919699c81d2014452f38784d602e858e1e493ca32a8cc206383f21c9878604a80c61b39e020748576349852e1a4e42e3d9452f1fb8692691901e459850a45841d31c980c69f2a2c233b8d9a29681d214b8ee51cfc12a0e780c602e8e1e1e187260fc87920638cc21358aa29829dee470880e2648cee3368aea2cfa562504a732009a44e7da9e0296ea01610f87ed135c58e4f283f21c9812a0e78b3248d937645b8d8e13546f34e782064eb45774de917242a935504ac12a4ce86f2031414306989662718e4e3968ed23d08e3e0509da615d82251bccfda4e2412b04a86db1e18df620f412b4d093d20318fda04a93911a9cd8e22e46735ec88ce5294483330818e32a848222644d74ce93aa1359375187c3621b64597363859516ec96a3fb9da5165c3663dc458f02e93a1120d9ae05b916d0eacb2677fa0bd08cc9aa9fe4223017944905dcb325fb88ad031c58e0ea8ed60319fa21b3a08208c8176088931a9fe895a5fca5425d5889a0e1c1721cf422305d858e02e8ed60ea80c67e881f21b383f682082321c98cc208883861f1889a05c8cb24c6a7fa2568e4622d9a3e3cd825e3d795020d343878209755088c9be5ff93265d896da22699221f18366364817216597b905dc58e0ea8ed60319fa21b389be02e81f208c81765fca542206967a3d594a23c4822212097ae1a996cd05dc58e02e8ed60ea80c67e881f21b3a08208c872622681720ab81761f183864678ad20d98f625b68f3a32c88bd05dc2ae26f97625d9969a36283668bf8abe5178e623c48175163c0ba08c9789031c23203192190eaced601782325c842f3276805e0ab88e108cc0ba38a83aa8209fa21b382f208c8aa664887a25fe8d265e4975e3d68d7a3158d7639294f508cc2f24c88e2a3b583aa7e886ce16380ba0bc979207c85ba4398f5e3fc8d262268cb208c838516ee0825d7458f0bc80ba3b58e2a0ea9fa21b3a0825e7976a4cb85ba351858e58645bb1c996e222685830d983850bcce2a3b583aa7e886ce26f80ba07ca0823558dda1608aa69fe99221d1975a25697b21f1880616e960e950a27e35d8c560bc45bb1c996d2226836636481721654583376931e3b58e2a0ea9fa21d485820b88d4637686ce0cc960d160cdda7e886ce02e81f2820872622685824c7459725786723cb9df5160c1720ab85821f183864678ad20d883663d8943e3ce8f1222c895e5ac45830ab89be5a78366364a2fe2af94623988f1219c97410eac0c68d543970b88d460cc43871f182ae3f0827908de5c608d42230f98f0676a8a4292282522e4420721f9f0905fcd8e8c490e5031c0ba38a80c694f9e060f987923b58206088a08a2568b3e2a581f6063871622691fe05f83862ce978a32c8396528438707d932652b97fe5e596168c788ce0d887822cd8b1e59f97ba56994fa264874e97d42230818ed638a80c678187920f9a08a2568b3e94f81f602e872631885fa06382222ce84820ea858282f8e6e39d8f3a3fe889a32c8385160d79a) (ReplayFast.packedGroup 6 0x1b3829a9798df20598b3a01496be5d38d8e4cc80ca39a8e763958ffa8d18db20618d7e7d1994208b9a11022c05210580aa01483fe1e4808a15a8ece01483fe1e4872602e97de5b39c2e25c89825eb97569a89de60a6a43a04b928a3d4a2f60ab853502ec1562ce85f61b38df20a699061c980525af911a5d3933239a8e568d1818696986e67ca81de7d190ae08e8161022c05215a808a0618b3a1c9805202e97de5b39c2e363933225c8e625eb8ee22ae931656640bb059872601485f61b38ee60a68b4610986929b094da1f9831502ac05239e408b1c9a5a61b98a5e870a42e101405306d80520229fa21b3a0820318fda02e80aa000a12e033810204a992200089be528960a950975606197ae2d682b629c8b260bf88061f58f568d48f6d04ac10206d80c6014808a7e886ce3f694a21759319040c0ba031805206d808a02a80ce000a12e7e886ce8208fda040992204aa54206194a65d681da5ec412b02281029fe895a03181b602e805202a80ce7e886ce8208fda2268d260e18236572836241c4103031805206d808a02a9fa235186ce3f682e204083b20cc87d1040c05206d9fa20b886ce3498579033d78a000a12e7e886ce8208fda074810298b80ce5788ac259340cf07c80ce57681860ada025040c3f67dd810102ac1b6014808a7e886ce82083f60318fda02e872602a817605f99229fe895a22697f205c85fa1b389be07c8cb206b812a5b3417f2268246226817233084c24c6417702a81b61c980520229fa21b380ba07ca0820fd80c63f68176648a7fa202895a7dd81020618d5a226823605f8362567a09e53c417f34989be05c823632c83860d896961a9973905ddfa21b381f28208fda22681764c794a6683975905dcd2632c817659e9436160945905dcd264ac817e4b640ab02e978a06d808a7e886ce26fa0820fd80c63f680ba29d80aa648880a51a978e5cd976e0618b5a349880635682fe3db8fce3d58d8280f90a253740ab06d80520229fa21b380c63f680ba51a92e675a978d022c17602a81b6014808a94f83f202e818e2268172351a54266c417702e978a02a80c606d808a014a53e1b38fda02e8a76576946a2e5978d02ac1b602283f22a98b92256805294f86ce02e8cc206380aa2648e4605d82062268cc205c8222091ccb25fc42230639a3e1f1862647c42072268206487822247c423751694a6088cd260e1420705c862666a8cb21f1975905dc0c606d808a9a78aea02aa7ca1c98fda02e889a51a978e47e96a642a957102ac0ba01481b60638cc202283f20318fda22680aa47f978a66b8cb205d94a506bd4ae51f86a650e40ab06d80ba22680520638cc20318fda02a81726858cb219c921d02ac1b602283f202e889a1c980c6202805294f86ce3f6946a5e396a60618d263fa408b03181b63f680ba2d780aa272a08a7818a962cf8792022800284b82c67da8dce2968d623a88f9629f81ae264a7ca24d892a2058e5e11b89322c4a76a1c0912506bca7e27289ae2248b120a48d1a3b09ed627b8d41022c1b602a9e06022a08a1e489922cf80ba3188b5e2a581ae091805206394ce82281b678187922cf80ba3188236330889a31c9a1268599be9289241022c0c606d80aa781872631b80ba014818e2cfa08a26b808a08182463308c621e48fda061832245f91ce46894ce088432302e81b633080c63f6805205a867222682f332c9a15091c0ba06d80aa2cf8c6278187922a5a08a0318fda2d7946a091899206b823631c978a02ea62e02e91fa02e805206395160599a11091c0aa03181b61c98c6e02e818e2cfa08a26b808a08191fa02e81b63308b3e3188726781879201495165a9818605982231d88d49081c1e6969a12e35ba7021b486ca2c18b0e3ffa43610c815102ac0c606d8fda01486ce02a8d460b88206175928e2008579081c2e2351873a0c8925502ac1b601486ce0318fda02e872608180aa0bc824608842f302e80520638cc2226817220a9a15091c1f268382ae187819a4659dee33b91f2067956e216956902ac1b60318fda02a9256088c05206d87261b380c63f694a2529a4d250d40ab014836208180ba063805e0888246780a64e39b8f3a02a931d091ccc2226817220a99ad088c05206d85d61b3420706d872601486ce02e80c63f692e65e3885a5e241cb7ee90dd06dc05203181ca02e872a08181ba7cb805e06da77e64882322cf970e507944a5c896f25b9818607696fd06dc1ba7cb805e0bc941e82289aa06d836208895c217f96364b094425ba4223017972656f87ca4af41b701781b6513420701481ca1ca80c602e8326081859e2228326088824682283627cb84620ce818682f89ae398a3ce798a092085424701795ba507833a09143270bc941e7818b3e49c83f90bcc05e27682f20d041b701795be51292be06d92722cf941d091c36201784620ea96e5072c83e01483265079e068228b3e02e8c6201781ca0fba11e09d826e08d8c724af96e6534a65e79a41cb0148326)) (q (ReplayFast.packedGroup 6 0xdccb6e0cd42a72ed82a69ea435f2db817d0d0cb3a165413304c84e90cec08a90f433302285d9040c3de040421b17082190c9c0524294323014879d0bcc4ce15f42d702286ad0b1c08a1ac429b02286a10a4c08a1cc4287022990109ec08a6724247022a42108fc08a959423b0229ea908dc966493422f01486bd088ca1a0b6420f2bb89f9081c9d656c4203368835d07cc08a1a741db0229bf1074c08a94d41cb0229e35051ca52051409b12c8099071cb3e3a841b72cea63d06bd6d637996cd05fc08a0114177022879d058c8ea10441570c1840e862834d022c08a03e412f017933904ac8a64af4103249904103ec05215b40f301787860148c29034c3169bb81e5033c1ca83c40b70be8d5a18d408b02280ab01481b1022c89a02a97f202a93ca02a87265b4808a034892602a80b644d913a43894a502dc0b602280d20fa80ce02a930656781861d7a6960bf8e820e98eda0a8a06e888a76102dc08a02d80d3022872602a80ce03480f2529913644e956103ccb225b4921e08f8185034c0aa0228d6e0c380d252983d637240d3022830e35b80aa1c996d2034921e567850a067a2b21da85ea16940d302a80ce969a6ee333921e28597b1033c0525f880ab02a93c602a87265b380aa02280ce24983ea02d8d8e7dd912e44c818656690e2142875e1bd94a1033c0aa022805203380d244b913255840d315a94a20318185033c08a202808a35b80ce02a80520f5a5a633394a215a90aa285959a8b097ad033c0aa01497dd02dc3ea20240ab37c80aa37c808a03383ea249805202d83060f281c2079911683840b702d805252540cf0338df202d808a01480d203c86ce690830652540f301480d203c82a288c9f6a5258b0e91040f30d98b3a014a03e15a8f6a059a50d034c3d652540b702d80cf37c872601496bd02dc08a02d83ea0338d8e0148e06202938206140cf022930602dcdf21c980525af8052033808a02d8809033c56a9d480c78af845d02dc7923638b3a1c99f5a431a5a684b867e19da4362ba84666f48cae42f8db23fd9b45022c08a4f2808a4f18df202ac0524ee408b226808a4c7808a0a180524c3408b02280aa03180ce02d872603496da52b95a60dc8f9e142a40259f40d303380b61c980d21a487a618388767b792127c795a9034c7261a487a618388767b79f1e56a8d3a11a8c8a37340cf0f794a6031c72602d869201496d2381850a1da9c8d02ddf760f794a6033860a040872617586ce02d96d217586ce27281e61c98b66034842614183162e781960318b4606186321d88e25031c3622a180520318762682817239e40d30d88b22061a1f61d89cc239f9c8e39980f9031d656143964d02dc1e61c98d6e9c0831696980b67da8cc22ba8c62386a43698c86ca290867a00e40b72d1812902ac08a02a8df21c980b65b38d8e566850a6ab94a20f78f9e0dc85926d240b71c996ce7dd80ce0f794a20d981e62a18b3a44b80b65eb83161b3850e0319789033c1c664f40c734e8b4603187e60a8867a7f18fc62048e0102dc3662d38b3a26f82ae63d89221878e6239987621658f92061a1269bb89125eb40ab1c980525af80aa0228d8e0d988963308cb205c8b3a014a64e39d8ffa36c97de36387260148d7e44691166e087920f780b652583166ab8e0502dcb9e6859d4a06583c102ac72601496be022805202d9782014911e4488d8e03480aa1b39f765639aae033949902ac0d2363836601498f63988ee27dd958e6ab931602a9499034c0524478d8e2ce87920f7949a6ab958e04b80d21b38b461f98d3a0319fc60a8867a3f188121d89665034c052447812e0bd8b5a363836663d848e2488e6a03087623d7966609e8d6e1f09f6a2ba80f25d480d2083a76d03cc9a203c8bf621a40cf438a35e0b540b702d80cd04be6ba079831502dc36680d86ce0a68d8e01482ee04b815606180b639389c603494ea18387a502dd1164469e623b8a1f64c5949656280b68d7820104bc052445911a2d18d8e0f7812e5258e7e6ab8e66562a0f20c582a299141573e79f765259aae562412f01491164468b460f7949687d9aae061958a0c5812b1f98d3a7f18a0e19e8811033c0525df408b226808a0148335022c05215a808a1c980ce040897e70b96d1040c0525f840cf0228896330817206382f1031cb4699140ab3e79665022c89a02280aa0148336014856a014872605980c65b497e270b83662c8897226083925ec975a39ba6a29a98eba033959d031c1661c98b3a0318df25b39c2e4cc89722608e6e5eb97563aea6a29a9959a033e42e14285ea016855d031cb3a01487265af97de93493321b38e6239a829a7988e565d3a3460618f9e96994960e6a14d02ec136453408b226808a01483fe1e480aa1c9921e4c796d25f89c2e25c89825ec975a2ae9de69cc8e0614285ea71c408b01483fe02a808a1059ede014856a32b8b3a1c9805205980ba5f796ce70b933225c8e6e5eb8eba2ae959a14285ea15740bb0598cae1c985f6) (ReplayFast.packedGroup 6 0x14a895212f9cca69c8766287882a41385560e48d5e87f809a1ae99810a7c15e33080521b3835e2879d4e078d54e106401b006815f02280520ae401b0068cc2014889a0a7821205783b2386415f0a7889a10b801a330815e0fa818e3a2415f0a4829e0578036776808a524889a10b801a33081e1057c89a0a7842e00680520b69f6e932889a0638e9605742db2268cc2006829e014a4ca0b683b310b9c0a3a2882a3b18ee90a7c0520a7856d0b6c01a330889a1fb8052932808a7f785360aa8c950a7c0529db829e0068292330889a94686fa0ec429f0a49dda02294920068cc22268e1a3a2890a3dd84ed078c89a40a86fa242862d006c052006a76e1e4889a10b9b1d00dc08a5248185006c2920148cc21e4860e063801a002856e2269312776401b0068292183879201481e200d829e11b9b790a7c4aa2989e0d00dc01a0a4860e06386021e48cc202280522268a7e0b6a38245283d26de8ca66eb894e00d41e3183818e1808792330808a014889a26c89ba20384aa2989ff27838a7e3e583d26eb81e23298955006c292183818e1808792330808a014889a1209bde12184aa28f8a622928a5629690ba0f48ca61c187022c48b4a27c80ea2188c7e0a7801a52744ab868856d121c9ba11b9cfd120c292183818e1e48cc222686fa0f4442b6b0854266243b30ec8ec61089cd215699e9108c54e3c943b33cf866107fd3a60598d3100dc03607f896625c977d00dd7aa258897e5db401300480362db8c250cccd6e108842a0c786dd00dc506004841e10a90ca41f80527cd8bce2ea8d4100bc4261079d45004d08e00d83b20cc8036004802e1e98e929d643b3107889a2f184262ea8cba1fb4333120889a0ec8332014906a4168df241944839c0818500dc0162f38bc600d801200b8baa121818622683b24178baa2f1860e32e889a109841e64186290ecc41e108842a10b9bfa40d9bb10ccc0462f18426107801200b8baa1e783f60608cba6f242f744482f650083b258083e678183b258082f650083e60cc928e0ec960201482e26c29a950ccc2f650083b29f796010bdd1120cc96120ec96024d68362120928e0bd84aa46d850e2cf852e572a60a77595ea28895d914bc50e0ec96024d6a08a2568a962268362120928e12a91b605982f62088a8e032821e57a91ca08b95d9087c1a2087a5a9143d35a2268362120928e12a91b6059838a57e44ab4d6889a0ec96027e883f682095fa6c2a34a5728a7a57687c605c8fb1120c362226833258483b258083f29a78e0e94f99925838cc22c5895a57e95da32c8d8a26f817218988ba46d992257a43330ec96020cc91b615c95be226935a12083f2664960e330884257644830cc91b615c95be226935a05983b2580800212094020148b5e4a3838a1b38a960489a05120c3b25808fda444433344483b258080df0fd8321006c016109a2f1001c022037834e005801a00141e713fa6de13b418b0ce83329b1845100cc89605b8cb2330818e68b401744e913237c911a00581e61ed8bc200c8ba60148a9664c86ee949a08a2cf91ca82a869a2668cb61f78481005e79214390da226863a01481e60058bc22e9818a2668a320fd84aa2518b42854a4963319631062c50e405889a18e8bc22e98cba42ca52a43d818a05b9a15143c52e157857643b863a7ef850e3f690d515dc63a2f08ba615d8cba42c457743e90f1157cba62258bc232d863a0148bca34f906e763452f7ff9131143c1e62f28bd21ee8ba61719e2a55f8025120c89a2f080326f294d61208529051c8e6791413f2c28aee26788f902cc14604f80b2078450b4348507017903913ac96e5b944d71999b1d134de7a28044c33009e5d12cdfb6400448f2d1a66d120c5b216b8b71036cb46036440731d8ae6101446f11b89764854127049927511fd1ca4bd41034c3810248d446f36a846d009d412009953d11bd74e25e977d05fc17e524446b014879910ce356486441711f8c11104cd5a827440f3679eca1c6440726aa1662c6a2450fbc1a21a343cb805a1a10f0d4c2582439b0bd94710d7c3c20d786ce29b83060e483629508fd50e4d4a237c94a50e1c3ea1e7436f52a8dde52943132a78f7e038a4250c1c05e0409f65088c2ca0e141bf10a841e0a6410304081be94e96ce37c96d1040c1be0e5a4420db810294e8b0e7da8d6219683d60c183ca37390120a48bed06bc65a07c4007001801e08841771228c1d055c42a2ea841e2f38d3e0a6410306f83d67e78b0e84b81be94e83d60c481761978d660c181027d083ca2db81ae05787a616da4fa226a73205581664cd417706f83d605da6d9040c3d680281020e441bf06f835e2db83720e580020f082aa15aa12e0e684d10f0c35e0eccc5a58343ab28f8d627bf439b2a18e6a39583990e9c29201141bf2db81b20d7839600083de0e99f6a2fa927a3738d1635a81be070a46e4048cfa3218c6a22643a70d784760e5439b83981850e5cb6e15b43937e182921e5860e270438710e82c5)))) (q (q (q (ReplayFast.packedGroup 6 0x22805a0bb82da34386fa195872e93b860a3b342030b0803d06dc2ae2069dfe4a6412b080864d040cc9e14a40c703192560e1932204a8fda04041739d2a7a9031c12a031915222692360cd80527e883f68d2a0824c092e6330882a4b681721f19a2e88d9d71031d31e0e1932207d837205f805222680c60618d6e7cba5a64ac8cce0da923600c81b64b990aa3989dd649d9e623d0a2c24bda6269aa40c70bf83864c8837205f889a014931e48d83620cb81b603192e639892b2798a1a28a48a3e11f438736d812738a8396049437711788990cbc1f600c8899087c12638a420f1e38899049c17e006c126083818e3b5832e0878376014889a07f99a20f98cc268b801a0e18cb232387465e243870d897fa5e386e2233a0be06197b23988e6a7988e56853a1e29f9819a5b4959e77b85aa5d6839a0bd4377049818e22681fe01491fa3309ada487432f063889a07f83f201499a1087c126083889a01492e645480324c7420f66483763b5889a08381660cb8362087838a507421f7758a9682291ca25683865d597ae032821d0e1c7a23f8a3590cbc89a3b5820e059999204980520cb83e6781941e0ab9a962b699a1083c12610c417f083818605f856d0d2e18a09e8eca2d18139083d3ba1ad834a0e183a6011808a002856e56297e20d291168689dda0c097de298a60e08380068d98415083ddda333a1a23588a3e5f78d9e2d982f62269216059a4665f08b4612387e604883aa3149fc60a89d96256820e4a687f2398a74a90194950e1c3a60d280460578392525a53a4c382fa0ec92160f7927a0e143b30aa889a4a68e6a395a3ca5f743935f8834a226a6963a98e7e4c38e66001845e48540af28084b1018c0ae01843870e183de04980460a4888e2b7a1020618cfe5eaa4fa1de8cd274f438704997e5005c0168fe435b00583c90c4c0160c4434f0058e310c5c0168ff41d700581d50c0c0160c54057005805509fc0161784273005a63901bc01601b425b005a4fd094c0167b24243005a28908ac01680541930059fe105ec016344403f005803d049c17a04997b65eb8dda5ec41273b59fa21b38006663860a05e822a04982ae820860e0908cd25d794f65fd8c5644f81925e44243559959a52f8c5644f819255c4127049932108ad98e182817a33f80520fd9b9505ed98e1839fa20fd817a83d840505ec3f63c48ed6663860a7e886ce001824205e94aa4c8975e683979105ed98e0fd9fa218282423c48ed61b38006226825208a817a05c874508acb2e4c694a20ab92a505ec22a3768179094d57249d956668393ed090e2425e19ece172417b0e294a505dd7f23159759001c0061839f6d001c0060028385001c0067faa76d041cbaa99640ef28d8a4e0d64083005840d001c38600583ea7db849e0228902004800a014860a00d8006096827204180ee09083921f3808205d802a3f787fa05e8b9e88c856e14a82961fc829105dc01603b808a0049ff609f90820a48b460578d461be82ea6f740832988179001c0360fa9f6e127808a240800a014860a883834e00181760c0830a0db801602280122c18b0e26d88f6094808200f81521c1a71505dc3ea7db860a022800a127890200d80060d3a20e0d68a9e05d83b27bc88f50ecc0520db41771279f6e0faa02a31c860a02289020d3a20e00782961b4817505ec9b60db4007005834e8838012127817a3de80061fd83021b4a02a12292010e4c25a54a436f7da856d0bbda926e1866e6c742db6a490226c7429f00d80a909bd87262b8666625421b686866667e41e3623989260f40370a4821a00d829e014856e2d9808a7a1a3be057800a226a1a27769f2e367821228f8a622928c8632e8c0a0b69d961bf8a0a23c86ce0d782b60788429086c15e226803610b829e014856e2d9808a7a1a3be0028c927f282928689dda1be8a4a0869bde9db84f21e48dea2d1826d00dc29e00d42db226808a1c89bde2bb837a7f182ea3de82e201991021e483590a7c016014856e0229ede0048c0e32e9fe23218dcd00dc0360229e868ef9c0e014856e002889a0a791023248cba302a5422d19fc628fa1a20a4429f0229e868ef9c0e7b7800a01488e623b9c026ffa54227f82ee979883270140371e49b1d006c612529400b00280361e9400f19a9b85002c00a00d801a022889a113800e82c829e182860e112429f56a91fe667400f00d889a016829d002c036330801a002964a79c800e1e9409b6b1855665d400f022889a13286021b2901a31a400b00580360068d1e588800a592808a004800e209889a0a7882a05780522878c1602682bb00580122ef83c90a7c0363309b81042c6fa042426f3b29bae1e941e701f8aee0de84b20ba410b6bb9d0219a9d4d026e4ca2a190b60aa8306786836d00dc05215b8792057808a0069fb633080522268292524800200da1a2776821228f8a5a1008d6242d829e230874a2829fc611682a27668e427658aee2f687223b1821a925a74a079a2ca0ff8a7e09b810a) (ReplayFast.packedGroup 6 0x7768d9e037808635b8d622968a6228f8fda265a3ba2e086c218584ca137843a02f8081015c052007879a7768d9e021889a037818e06f8d6e35a8d6201585b20a38c1a0f9870e265a52647f868212886cd007c08628f80de06f8d6e3588a5a01480f20c9879a0c086023068c0294983e6010a4221118112007934a06b404321b806201040f3014879a0378616014889a037818e13883e647f9a05023c0520ce808e0bd40eb96d8d3e1498c166f24087037889a014808603c80ea0c99f6a3f6846a37480020628c163008c1a10f817606383e647f86168b085be795996905dc05277588f62ac80420f98061010c04205d9955062c89a0148545054da8e7909a85024c0362d9818e8bd8ece2d0865a04e809200040eb01480ea03cc0961e640eb0218c06330a62a77599922fd8c0e302889a01480ea751a45e07e8ece2398aae0f040eb0218c0e2fd8c06330a62a7758b42664a1a23f6805203c83e603a8602047900a53b40f33308b663b388d20a181323d48b12074800103accc22d080862e78b9a3748cfa2628419021c08603a8106014841e10999066f240eb0019fa2093408701480861e6409354281f1021cdd202496420219dd62d099920258fda01484c27da8d9606480ea55f82420c88c428ab83f6009a2f603c8a9682288da28040f32259e8234f86ce54283e606a83921619a7a0e59a6103ac08622680ea37480963f68052365819226d957e31089a61b080ef68180521618289024c09603a80520249bc903accba7b3a339024c08677599927da8dd20c88302365819209683f631086162ac84f9021c0960148cc20219bca1018321021c0960248085025e1a290c8dd1024cd06183818d021c0922a5a1a20218dc69698d9634f800206284e2132834d021c0520248aa21308cc222680960f9a1a23f680ea47f80862df9f6a0c08d96090802679381aa65b40eb22680520fd9631025c0922a58cf20649f69024c89a01480920fd818e07f9a05024e1a22e28b922ba8dc637b8087014889a90c8cc258c405b736992e7388eaa70e404f305830100fc05e4e6403727280361b38036272920d00dc03600f8d4e022a40a303845a021804b1e480a900dc04a00f89ca00d9e821318c0e27489ca34f404b00f8d4e27289d601f804e016840e13284e2127809235389ca00d9e8266d8262063832a22598ba60698be61f8096012404f00f807e35380ea145804d03ac9ca275805b03b82dd013ca4a00f840e13284e22918a362938af21078d4e01f80ea03c805a013a5d61a086d634780920a880362bf8afa2728ae23718cc2889895a62d815218081d607b876e2848e5233983ee629994620ea205075c9ca27583d60b741532c089d6293861a0758209016cb022be805903cc4ca1388a4629289ce90c8c4d03ae5d61a080922c08afe8ba871d016c1520e9403f62a89ca275803e01f989e02282e900fc05a03a8246137803e305a4e103ac05a2be8ae227280367a089063a789ca00d9e82627808a057844e628982e604984262988aa20e82b24b3405b016827a627405b01d89ca00d9e82016983a588989d016d89e014823a091805a3a78792696403f2b889ca00d9e822be890600f403700d9fb602289ca8859dd601140d727298820ec87fe102403700d808a627403f63089ca00f84c65dc403f60c88aa62e403700f80ea00d806a226a3260dc40376278a36291886e03a803e00d889a0dc800a014841e2bf8a4a69480d503aca4628da422113886d00fca4628d803e59d886d00fca4628d84e6218825e063803710789ca2758a4628d80f2268899e226841600d80768e88e2e7aaa2ae300886e03aa422043803e0b9813662081e21b382ed078d83a14f81e100dc41622680f22678afa2918ae228d89068c9806a21b844e10b803606c442f10294b9105c08a03c899e011440b60c853a62242ef10282ed03cca4628d88669398861021c9ca110808601f843a03c86ce9c2841503cc07e03b89ca60d985605780f220b42ef02a98550a1ca362b899e22e08046057828609e80aa1e482ed086c21a66f442b0b49e090f0c42a3d4a1160b1886a0f0442b1979f367baa105106dede3219a322209591012c83a2f8804a38844176169836277986d0e9ca4e29189d60e9440f303807e11444070fd818d052cb5e2728b3e05243ff0ce80010fccf661a49f6a0408a4a1df43ef5a896461d894650facb6268143e774a8d7e74d414b329a71605285210f7cd6276583a9028cb3e028408f197808d0f4c96e0fb417705d94f10f2c4d212c424f12b801106fc1be004423f08f801106ac24e482918206a91ad0ecd882622853e63041b734981b50e9c0be00f439b1a0a5d5055c15600443973aa84b50e4d8ea63689de639438b094871d0e1df6a049437360b8eb262a409b0269aed0aec08a30582920ae81250d2c34a063436b62c866661d43376e184d66d7432f23788c50b0c22a375405b0cb889a016811a0b0432f226808a181805a8b68b9e8ab82c3226815e)) (q (ReplayFast.packedGroup 6 0x12811a8bd80760e2813a023868603584c5015c00605c404301f839e0fe81b201780862d08042015408701f81b23678b660218a362a5941e00183620e7808a05983fa01799a28809a960ab92bd022c05e45491e680d91e9021c07e0e783fa2e281b1015c0560638cc266b407f01f800605c83f901fc00606c805e3678b660a9859a491944e0e0816606d948a6688a9604840530c2815a0d5400f011800722680aa02680aa1e4829e0018875002c17e0c19389001c89a001815e0a486fa00380aa00280ad003c0aa0a487061be800602287920498b660258dce28f8a6229285b26eb8d46100808627d8352057808a29f82d9002c0aa226800a01f87a5002c0aa1be815e1e4800e02280aa7eda6827668602002805214a40af1e48335007cc067a3401b0078019001c00602a409b226800700187a5024dcee1559a35023c6823bb40737639c2a1549ced014ca7e0368ec9012c0363bc400f6d7800e6a440130b38201001c0aa01f829e01280120018e19004c292002808a014809a049817e868835e2d183a9001c04a0a7807e004800601c813686281f602b40731088e89001c08e01f829e012809202a808a41d80720018ece923949204940730a49076002815e02280527ba853602682b60aa86ce3258b460eaa1a1004c0aa004808e0a4800a0228052351856e2d1a1a252483dd004c07e0a7804a022801205780520a4866217b807202b81f607ea18a09481361fc856d02bc07202a800a0a4808e01f829e012808a0149f228958d462ef856e15a89f68689dda001825621c90ba9c48cfa14087f2170903e9db409b0148211023c08e01f829e012815e0268479023c07e0a7808e7038552753408f02380aa057807e0a480ae1be826e1c08706002829e012808a2479052086836a199834a05895b670280060959bfe7008dae0b8990a20d89fe5d640af01f829e0128e19023c07e0a7804a023809b38680931be8291023dbde057407f0a7804a057808a0ae9fb602a80ae02e80be0a486ce01f809a0248556042407f012829e02a800a02b829203780be0229fb623d9b1601f8e420b881e60ba90568b2829603e87220239492170a3d5026c31a02640df02b808a7ed829e02a800a23d8a3e0e140bf02b808a7ed829e02a800a23d80520378a3e0db40af02a800a022829202b80bd037cb4612c40af7ed8126950a1a22d18a3e02b40bf022a2ae7aa804a0ae8c020a4829e02380de02f9d4d037c11a332825613f40bf0ae9cd614f9c9502ec04a0a78ee60ae829e05782921be80ba65d8e426869a167909a1102eda1a19a99f9024c53a1559c91023ddda04940871be870204a40631a08356133a4cd00ac08a99d843e1a0957e00a870d015c7e20178c99013c4ea5bf40431ec916a05b937d00ac42614782c1000c01e014804201389a6239826a00a81729f7a3622508b7e3b399060c08b9e2e8819619680560148b6600081220248545015cba23b386463d481f100ac0520108b4201388e6007826a269862223288da2629dd600a8de201580620fe8c35018cdc23658d9e33a8b662a99df280c820607e8002196881e10a81f20d18af5015cb667daa12e28f8a622928d62421813a2c481820fe8132038899500ac01e013826a014804226988e6262862200a824a07ea4b6177404f0108b420079e462e38a3e2908aa609883fa3749f6a36ea785010cdee0108a3e06382628cc8b8d010cb92098818d00ac136328402737d9689007c89a014808628f8d6235a8d6e0078cc20519e4647288d60099a32776a59a00a8c2e3019e923479f5e07c8d4100ac01e009808628f8cc24728d6a68c9dda966814601481be00a8c0e0c5402b30b8899009c08635a801e3309dd69798b426648a3e05180de35b8d62292889a0148b661e6810618083020478c0630383e601884ba37a9dda0ff8dcd007c05200780261e6804e010801e009804e014889a00a83e9013c41e013402b014879a18080de0218a3e35b8d6a2928fda2d980ba06381fa04c8b4279191ca12588ca92d8b1237085dd009c01e037808628f8d6e35a8a5a2928a623f680522d9802a009990606381fa04c99922d09dd6791849a2ac9db2232817a1e68c1613e8615009c89a0218d62007802a01580de28f8d6a3f680527399bca1078c1606480ea2cf83ca1328dce00980ed015c05293b814a03a402b007889a0148d9e1e6802a02e83f281086860fa402b014a67602f8189007c0de0218d6e3588a4a0148b6600780560238d9e776832600a9bca8ee899688082c500acd9e01483f20408b3e810802a54282c6194408f007808635b8d620234057007808635b8d6222680521e680560ce8002373a4321514057014879a007804377685b2062401f06f80de0218a3e2968052007999277580560c0879a3068c02180811e0f98041015c01e0218fda0378a3e47281ee35a80521e6828e0f981aa0549a81007c1be0218d6a29680520078d9e77683221e6805602f8c9e7bb8ca60fc8b7a91640bf014879a) (ReplayFast.packedGroup 6 0x7b6805a1da8051006c03602983620218082243805e775801a1d58e661444027003818600d812600b807a009803e00883d2029402700b802602c9dd602140b32338035009c026017a7de01f402f009805e02c803e02b800e264a076003802602c803e2aa805e02b899201e818600485620298362104802e043926297e8c6677b91ca82286a902cc126009800e2a98822017802200d818602b80a606783621dd83ae39f8e66472a0be021402704980c6003807a017803600481860be80822cea01201c8b3e2a5a08a78180b20089dd6982808649c802a05a8026069875e033a30a05082a23988e6e03086ee3d08f3a214823502ecb3e017846634a80c902dc99e00f409f2db821d01ac09e01a9dd604540ab349941d028c022049408f2a8803d00dc036004c12600480a600880829e0817e37e8009004c012020807a03186da00c808e021800e6488232299802a00f941e53384f5007c89a02e801d004c092003801201e80aa507401302080320ca839e01e87ca0bd8b3e8478011023c1260039fea2d080c601e808e02980a202ac0823498df659e8031029c12e01f40a3053941d023e74e00840874e8805e025404f01e941e013808602a8566023404f5078dda02880a615980b5006c01a01340d700692bd032c01a56f40bf0068e9902ec01a1f840b7006920502cc01a0fe40af00696fd02ac01a5bd40a700692c9028c01a4e5409b006955901fc01a5124077006972101cc01a5c2405b0069689010cd6e0c7a10900eddd6008c01a024938a00680925c9801a00e802250780760d980924afa03601e403b9f7800d008c00e2cfa01e006800e024803e78183e21188282006800e2a5809a472a08a0249e060f884622568b3e01d80aa4af80220168072012804200689ca2ce83662d9819a0ee83b60898e3638e8342399887a0e38fa22c482a24448d9a00e822a0c09e160c5404b00690d1010c01a012800e78183e211880722a591ca822801a01040230039e060f88b3e2a580a277a8d6286b811600880a601f864655181c501fc01a08a83023378c9e01f821502ac09a00380760d9809200f801a78183e22a591ca822894211892be2a380aa006a08a2508186142a6ea173830102ac01a1d0821606194825bf409b00680920039e060f88462822895a2cf80762ce8d8e0d9803e4af8a8e032809682f822e3988e6a39d8a2a2898a2e0d08f2a3958ffa0cfa7b6211409700696f1024c6c601e407701d8081023c01a4b1408b0069725021c01a4e4407700680760214027006802501dc0761b6801a4e2800300680022264077022801a06ea0da829807657d81c207a408b006808700996cd01ec01a20f403f00f801a5b940130068a962cf9e060fe814e3c68a962cfa08a781801209d8079007ccc2007400b0068009020c01a10d40330069389001c00600c407f001858501ec0060834077001a7a901cc00660540630019d35016c00660740530019a75012c00663840470018455010c99e066812620f86c65bf96e6068944a9c1894203180b60614037006846100bc01a162402b00696fe01793a9007c00674b401b001801a01140132e082662e240030078002004802a11885ea085402b001805a67b401f001801200081b2017801e2fc802a1c5970e3518092763402b0018012000801e2fc805e010805606c802a147802e0d68006017843e3068c1617c9cee67b816647a868a479401f001805e010805606c8002004802a2a98d9e2d9a2ea330801e7a384a6123912a00d870a0cb93b500dc29a5c3402b001802e2a98d9e7399d46303802a3129e86145871a1c38dc609c85d20de8652298806100ac0067519ce600a81ee335996a1249a6900accc21458b4217180b24b4401301081b22a9862200a8012186800673c8d9e16c85ae3758a6229680e2433827d004c00601781b200a84261888002010861a14685b216b8dd62968d6243380125c38d4601c40132a980122cf9efd00ac006188800201081b22a98d9e2d9802a2cf80366f2a66e18681067a183c677c892e0de837e2658a620c440372cf884a0b4807500ac006188800201081b22a9805e0129bca00d805200a970e72c9d8e1529a3500ac00618880020129bca06c80422a98036014864a01d802a186407718884de2a990060d54053001841e3678b6696d8d463058686347843a08a80520e2404b4848006000805e012970e01cda36016c166118404b188804206c8aa6088804a9a188d6791404b188804206f822200081b218680062a98d9e3128cc2020871a1c3830a11c80e604f8356979839a13e400306c800214c80062d98d9e01081b201d8136060807a8629f922a981220638b42507804a07e805e01f808601c8cf296d8d46193a07a076a1a212585f23588006158889634f8bfa0164087001970e07685f26b289de736407f00181368628b6636781b20108aa6048818e2d0941e012805e23c92121c29f360b595bd01dc0062a981220638b42507804a05193e1012c00664181fa))) (q (ReplayFast.packedGroup 4 0x39f8e660dd4013029836200481860bf81268a483a29f680ad004c092012808a0498d6e7cb803600680d62a9830e00c8002004809a034a6ee84b8b9a2ba8af62e09f5a213a21a79f8061006c0920499f2e016808a029801a02b8fe2023802202580b6791402336384d9006c12602480769bb80be005c00200c400707d8005000c002005805e01f80368ac8e7e3998376020401301e80ba02a4003004805e01680020494017006802a009801600389ca2a581260108021005c026003802e00e80523c4856200581260cc802203d803e2a89de6010a73201a86ea0118899005c0260038016049803f0c78d6e0cc80222a8880e957a5fa0108af62ff89d2090a1b5005c03a00b8026019a13e00380523c4831e158823e0058d6e00881de2a8880e0f382f22bd81ce072806e9de401700d804e00f9dee47080165e18ab603f9ead013c05e0134067009800e00b803a0148066442a1c204940530c78aa60f682be7d8a04a0ef82ca055801500ec00e0288b0a2bb863e2e1402f0098476049401b003809e2d7890e009856200680222a8831e35ba5a67ca8aea2bf8b0e785401b020801a0298ebe00d401b049808600e80a6158801224381ee00d81a6009805e0068cce) (ReplayFast.packedGroup 2 0x7a1b18006002812601d800e01680320128002026808a00480c693480722a483668228302007894219181869ba82f5004c0069f78009003c1260158007003809200d8012025808a0018899004c0360048016026401302280a600c8012))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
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
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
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
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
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
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h16 h28 h30 h56 h64 h78 h86 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27626 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [7,26] [16] 1 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z826 u78 78),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1784,(zp false [3,9] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z184,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z184,Z184⟩,⟨(R Z1041 u92 92),(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1993,(zp false [3,17,18] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R Z2838 u120 120),(R (R (zp false [24,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z357,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),Z357,Z357⟩,⟨Z1232,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1232,Z1232⟩,⟨Z2203,(zp false [5,24,51] [] 0 0 (by decide)),Z2203,Z2203⟩,(zb 0 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1500,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1500,Z1500⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [14,22] [16] 1 0 (by decide)),Z35,Z35⟩,⟨Z925,(zp true [14,28,62] [] 0 0 (by decide)),Z925,Z925⟩,⟨Z1858,(R (R (zp false [9,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1858,Z1858⟩,⟨bk113.2.1.1.1.2.2,(R (R (R (zp false [18,27,29] [] 0 0 (by decide)) u28 28) u30 30) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1101,(zp true [22,26,28] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2041,(R (R (zp false [3,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z2041,Z2041⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (zp false [27,33,51] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z385,(zp true [11,14,26] [] 0 0 (by decide)),Z385,Z385⟩,⟨Z1284,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1284,Z1284⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,39,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 7 5 (by decide))⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1575,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨bk109.2.1.2.2.2.2,(R (R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [25,35] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z980,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z980,Z980⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [20,27] [40] 1 0 (by decide)) u28 28) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.1.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1159,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1159,Z1159⟩,⟨Z2067,(zp false [5,9,51] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R Z3076 u28 28),(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z402,(zp true [11,25,31] [] 0 0 (by decide)),Z402,Z402⟩,⟨Z1341,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1341,Z1341⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1592,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1592,Z1592⟩,⟨(R Z2482 u128 128),(R (R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [31,35] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1005,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1005,Z1005⟩,⟨Z1969,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),Z1969,Z1969⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z335,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z335,Z335⟩,⟨Z1187,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨Z489,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z489,Z489⟩,⟨(R Z1385 u28 28),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.2.1.1.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R Z773 u95 95),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1731,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [17,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,26,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [3,27] [40] 1 0 (by decide)) u28 28) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z188,(zp true [41,62] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1065,(R (R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1065,Z1065⟩,⟨Z2000,(zp false [3,17,51] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [24,29,51] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z365,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z365,Z365⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zb 0 5 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1514 u95 95),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u109 Z2328 109),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z932 u86 86),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1875,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1875,Z1875⟩,⟨Z2628,(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),Z2628,Z2628⟩⟩,⟨⟨Z244,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z244,Z244⟩,⟨Z1108,(zp true [22,31,38] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2047,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),Z2047,Z2047⟩,⟨Z2999,(R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u95 95),Z2999,Z2999⟩⟩,⟨⟨Z389,(zp true [11,14,47] [] 0 0 (by decide)),Z389,Z389⟩,⟨Z1304,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1304,Z1304⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1579,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z985,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z985,Z985⟩,⟨Z1939,(zp false [23,57] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [20,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zp true [7,19,41] [] 0 0 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1163,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1163,Z1163⟩,⟨Z2080,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z2080,Z2080⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1351,(zp true [28,31,62] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk43.2.2.1.1.1,(R (R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1665,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1665,Z1665⟩,⟨(R Z2486 u128 128),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z161,Z161⟩,⟨Z1019,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1019,Z1019⟩,⟨Z1979,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1979,Z1979⟩,⟨Z2807,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z342,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z342,Z342⟩,⟨(R Z1196 u95 95),(R (zp true [25,35,61] [] 0 0 (by decide)) u126 126),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,20,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95) u128 128)⟩,⟨⟨Z501,(zp true [11,35,41] [] 0 0 (by decide)),Z501,Z501⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨bk45.1.2.1.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 26 0 (by decide))⟩,⟨⟨Z808,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u124 124) u126 126),Z808,Z808⟩,⟨Z1756,(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1756,Z1756⟩,⟨bk113.1.1.1.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 59 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [11,31] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1837,(zp false [3,51] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z193,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z193,Z193⟩,⟨(R Z1089 u86 86),(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z2020,(zp false [3,18,51] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2946,(R (R (R (zp false [27,29,33] [] 0 0 (by decide)) u28 28) u30 30) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 3 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1518 u95 95),(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk45.2.1.2.2.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z941,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z941,Z941⟩,⟨Z1884,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z1884,Z1884⟩,⟨Z2664,(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),Z2664,Z2664⟩⟩,⟨⟨Z257,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z257,Z257⟩,⟨Z1148,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1148,Z1148⟩,⟨Z2051,(R (zp false [3,29,57] [] 0 0 (by decide)) u30 30),Z2051,Z2051⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u95 95),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z393,(zp true [11,19,41] [] 0 0 (by decide)),Z393,Z393⟩,⟨Z1315,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1315,Z1315⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 13 0 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1584,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z990,(R (R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z990,Z990⟩,⟨Z1956,(R (R (zp false [27,33] [40] 1 0 (by decide)) u28 28) u92 92),Z1956,Z1956⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z309,(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z309,Z309⟩,⟨Z1167,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1167,Z1167⟩,⟨Z2088,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z2088,Z2088⟩,bk109.2.2.1.2.1⟩,⟨⟨Z459,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨(R Z1355 u92 92),(zp true [28,35,62] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1675 u95 95) u128 128),(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [35,41] [32] 0 1 (by decide)),Z173,Z173⟩,⟨Z1028,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1028,Z1028⟩,⟨Z1984,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),Z1984,Z1984⟩,⟨Z2829,(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),Z2829,Z2829⟩⟩,⟨⟨Z347,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z347,Z347⟩,⟨Z1201,(R (zp true [25,37,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨Z2176,(zp false [5,20,53] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩,⟨⟨(R Z508 u78 78),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1466,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk109.1.2.2.2.2.1,(R (R (R (zp false [9,27,29] [] 0 0 (by decide)) u28 28) u30 30) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 28 0 (by decide))⟩,⟨⟨Z812,(zp true [14,22,26] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1773,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1773,Z1773⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z906,(zp true [14,28,47] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1849,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),Z1849,Z1849⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120) u124 124),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1094,(zp true [22,25,26] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z2029,(zp false [3,23,51] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2965,(R (R (R (zp false [27,29,54] [] 0 0 (by decide)) u28 28) u30 30) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z381,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z381,Z381⟩,⟨Z1270,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1270,Z1270⟩,⟨(R u43 Z2225 43),(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 6 1 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨bk45.2.1.2.1.2.1,(R (R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [22,26] [16] 1 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z968,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z968,Z968⟩,⟨Z1888,(R (R (zp false [17,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1888,Z1888⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z267,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z267,Z267⟩,⟨Z1154,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1154,Z1154⟩,⟨Z2058,(zp false [5,9,23] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z398,(zp true [11,22,47] [] 0 0 (by decide)),Z398,Z398⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [6,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1588,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1588,Z1588⟩,⟨(R Z2457 u16 16),(R (R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u28 28) u92 92) u95 95),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [28,47] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z996,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z996,Z996⟩,⟨Z1965,(R (R (zp false [27,57] [46] 0 1 (by decide)) u28 28) u92 92),Z1965,Z1965⟩,⟨Z2754,(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),Z2754,Z2754⟩⟩,⟨⟨Z328,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z328,Z328⟩,⟨Z1178,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1178,Z1178⟩,⟨(R Z2099 u120 120),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30)⟩,⟨⟨Z475,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z475,Z475⟩,⟨(R Z1359 u92 92),(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨Z750,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u78 78) u126 126),Z750,Z750⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [17,18,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z179,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z179,Z179⟩,⟨(R Z1037 u92 92),(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1989,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1989,Z1989⟩,⟨(R Z2834 u120 120),(zp false [23,53,57] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z351,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z351,Z351⟩,⟨Z1212,(R (zp true [25,38,61] [] 0 0 (by decide)) u126 126),Z1212,Z1212⟩,⟨Z2198,(R (zp false [5,23,30] [] 0 0 (by decide)) u95 95),Z2198,Z2198⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩,⟨⟨Z512,(zp true [11,37,62] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R Z1489 u30 30),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk109.2.1.1.2.2.1,(R (R (zp false [9,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨Z822,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z822,Z822⟩,⟨Z1779,(R (R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u124 124) u126 126),Z1779,Z1779⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [7,31] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z827 u78 78),(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [17,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z185,(R (zp true [38,59] [16] 1 0 (by decide)) u124 124),Z185,Z185⟩,⟨Z1042,(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1042,Z1042⟩,⟨Z1994,(zp false [3,17,23] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [24,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z359,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z359,Z359⟩,⟨Z1233,(R (zp true [25,47,59] [] 0 0 (by decide)) u124 124),Z1233,Z1233⟩,⟨Z2204,(R (R (R (zp false [5,27,29] [] 0 0 (by decide)) u28 28) u30 30) u92 92),Z2204,Z2204⟩,(m.conC 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1501,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z1501,Z1501⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [14,26] [16] 1 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z929,(zp true [14,31,38] [] 0 0 (by decide)),Z929,Z929⟩,⟨Z1859,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),Z1859,Z1859⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [18,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1102,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1102,Z1102⟩,⟨Z2043,(R (R (zp false [3,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2043,Z2043⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (zp false [27,39,53] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z386,(zp true [11,14,31] [] 0 0 (by decide)),Z386,Z386⟩,⟨Z1286,(zp true [26,35,62] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 8 0 (by decide))⟩,⟨⟨Z592,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z592,Z592⟩,⟨Z1576,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1576,Z1576⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [25,37] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z982,(zp true [14,41,47] [] 0 0 (by decide)),Z982,Z982⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [23,27] [40] 1 0 (by decide)) u28 28) u92 92),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1160,Z1160⟩,⟨Z2076,(zp false [5,9,53] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z3105,(R (zp false [29,51,57] [] 0 0 (by decide)) u30 30),Z3105,Z3105⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,25,37] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1342,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1342,Z1342⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 14 3 (by decide))⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1625,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z1625,Z1625⟩,⟨Z2483,(R (R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2483,Z2483⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [31,41] [32] 0 1 (by decide)),Z158,Z158⟩,⟨Z1008,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1008,Z1008⟩,⟨Z1972,(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),Z1972,Z1972⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R (zp false [23,27,33] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z336,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z336,Z336⟩,⟨Z1190,(R (zp true [25,31,61] [] 0 0 (by decide)) u126 126),Z1190,Z1190⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [5,17,30] [] 0 0 (by decide)) u95 95),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z495,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z495,Z495⟩,⟨Z1401,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1401,Z1401⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u28 28) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 25 1 (by decide))⟩,⟨⟨(R Z774 u95 95),(R (R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1742,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,26,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,29] [40] 0 0 (by decide)) u30 30),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z189,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z189,Z189⟩,⟨Z1068,(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1068,Z1068⟩,⟨Z2006,(zp false [3,18,23] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z366,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z366,Z366⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(m.conC 11 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1515 u95 95),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨Z2329,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z933,(zp true [14,31,62] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1876,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30),Z1876,Z1876⟩,⟨Z2648,(R (zp false [18,29,39] [] 0 0 (by decide)) u30 30),Z2648,Z2648⟩⟩,⟨⟨Z247,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z247,Z247⟩,⟨Z1111,(zp true [22,31,47] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2048,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),Z2048,Z2048⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u95 95),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z390,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z390,Z390⟩,⟨Z1305,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1305,Z1305⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zb 11 2 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1580,(R (R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [26,31] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z986,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z986,Z986⟩,⟨Z1943,(R (R (zp false [24,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1943,Z1943⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [20,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1164,(zp true [22,47,62] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2082,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2082,Z2082⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1352,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1352,Z1352⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨(R Z696 u30 30),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1672 u92 92) u95 95),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,⟨(R u49 Z2505 49),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z164,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z164,Z164⟩,⟨Z1021,(zp true [19,35,41] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1981,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),Z1981,Z1981⟩,⟨(R Z2809 u56 56),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z343,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z343,Z343⟩,⟨(R Z1198 u95 95),(zp true [25,35,62] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [5,20,27] [] 0 0 (by decide)) u28 28) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z505,(zp true [11,35,47] [] 0 0 (by decide)),Z505,Z505⟩,⟨(R Z1410 u92 92),(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [9,24,27] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 26 1 (by decide))⟩,⟨⟨Z809,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z809,Z809⟩,⟨Z1768,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u28 28) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,26,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1840,(zp false [3,57] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1090 u86 86),(R (R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u86 86) u120 120) u124 124),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z2021,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),Z2021,Z2021⟩,⟨Z2958,(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u28 28) u30 30) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1254,Z1254⟩,⟨bk43.1.2.2.1.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(zb 5 0 (by decide))⟩,⟨⟨Z559,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z559,Z559⟩,⟨Z1546,(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1546,Z1546⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z959,(zp true [14,35,62] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1885,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1885,Z1885⟩,⟨Z2670,(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),Z2670,Z2670⟩⟩,⟨⟨Z261,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z261,Z261⟩,⟨Z1150,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1150,Z1150⟩,⟨Z2053,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u28 28) u92 92),Z2053,Z2053⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u95 95),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z394,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z394,Z394⟩,⟨Z1316,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1316,Z1316⟩,⟨(R u107 Z2241 107),(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 13 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1585,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u95 95),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z992,(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z992,Z992⟩,⟨Z1959,(R (R (zp false [27,51] [40] 1 0 (by decide)) u28 28) u92 92),Z1959,Z1959⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z310,(zp true [7,22,31] [] 0 0 (by decide)),Z310,Z310⟩,⟨Z1169,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1169,Z1169⟩,⟨Z2090,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z2090,Z2090⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z463,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z463,Z463⟩,⟨(R Z1356 u92 92),(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,17,23] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z175,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z175,Z175⟩,⟨Z1031,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1031,Z1031⟩,⟨Z1985,(zp false [3,6,33] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2830,(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),Z2830,Z2830⟩⟩,⟨⟨Z348,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z348,Z348⟩,⟨Z1203,(zp true [25,37,62] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2177,(zp false [5,20,57] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z509,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z509,Z509⟩,⟨Z1477,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1477,Z1477⟩,⟨bk109.1.2.2.2.1,(R (R (R (zp false [9,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨Z813,(zp true [14,22,28] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1774,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1774,Z1774⟩,⟨bk49.1.2.1.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 61 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z908,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z908,Z908⟩,⟨Z1850,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120) u126 126),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1096,(zp true [22,25,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z2032,(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),Z2032,Z2032⟩,⟨Z2982,(R (R (R (zp false [27,29,57] [] 0 0 (by decide)) u28 28) u30 30) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z382,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z382,Z382⟩,⟨Z1279,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1279,Z1279⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [22,47] [16] 1 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z970,(zp true [14,37,62] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1889,(R (R (zp false [17,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1889,Z1889⟩,⟨(R (R Z2680 u120 120) u124 124),(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z270,(zp true [7,14,19] [] 0 0 (by decide)),Z270,Z270⟩,⟨Z1155,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1155,Z1155⟩,⟨Z2060,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u28 28) u92 92),Z2060,Z2060⟩,⟨(R Z3047 u124 124),(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z399,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z399,Z399⟩,⟨Z1338,(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1338,Z1338⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 13 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1589,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1589,Z1589⟩,⟨Z2474,(R (R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2474,Z2474⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z999,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z999,Z999⟩,⟨Z1966,(R (R (zp false [29,30] [40] 1 0 (by decide)) u30 30) u95 95),Z1966,Z1966⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [20,53,57] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z330,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z330,Z330⟩,⟨Z1180,(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),Z1180,Z1180⟩,⟨(R Z2100 u120 120),(zp false [5,17,20] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z478,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z478,Z478⟩,⟨Z1360,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1360,Z1360⟩,⟨bk45.1.2.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨Z752,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z752,Z752⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨Z180,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z180,Z180⟩,⟨Z1038,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1038,Z1038⟩,⟨Z1990,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1990,Z1990⟩,⟨(R Z2835 u120 120),(R (R (R (zp false [24,27,29] [] 0 0 (by decide)) u28 28) u30 30) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z353,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z353,Z353⟩,⟨Z1213,(zp true [25,41,47] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2200,(zp false [5,23,53] [] 0 0 (by decide)),Z2200,Z2200⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1490 u30 30),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 31 1 (by decide))⟩,⟨⟨Z823,(zp true [14,25,26] [] 0 0 (by decide)),Z823,Z823⟩,⟨Z1780,(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1780,Z1780⟩,⟨bk113.1.2.2.1.1,(R (R (R (zp false [17,27,29] [] 0 0 (by decide)) u28 28) u30 30) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [7,35] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z829 u78 78),(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1807,(zp false [3,17] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z186,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z186,Z186⟩,⟨Z1044,(R (zp true [21,28,37] [] 0 0 (by decide)) u86 86),Z1044,Z1044⟩,⟨Z1995,(R (R (zp false [3,17,27] [] 0 0 (by decide)) u28 28) u92 92),Z1995,Z1995⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z360,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z360,Z360⟩,⟨Z1235,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1235,Z1235⟩,⟨Z2205,(R (R (R (zp false [5,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),Z2205,Z2205⟩,(zb 0 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1509,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1509,Z1509⟩,⟨bk109.1.2.1.1.2,(zp false [9,33,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z930 u86 86),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1867,(zp false [9,53] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [18,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1105,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1105,Z1105⟩,⟨Z2044,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u30 30) u95 95),Z2044,Z2044⟩,⟨(R Z2997 u126 126),(R (R (zp false [27,51,53] [] 0 0 (by decide)) u28 28) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z387,(zp true [11,14,37] [] 0 0 (by decide)),Z387,Z387⟩,⟨Z1287,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1287,Z1287⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,9,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z602,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86),Z602,Z602⟩,⟨Z1577,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1577,Z1577⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u95 95),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [25,41] [32] 0 1 (by decide)),Z87,Z87⟩,⟨Z983,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z983,Z983⟩,⟨bk109.1.1.2.1.2,(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.1.2.2,(R (R (R (zp false [20,27,29] [] 0 0 (by decide)) u28 28) u30 30) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z296 u86 86),(zp true [7,14,62] [] 0 0 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1161,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1161,Z1161⟩,⟨Z2077,(zp false [5,9,57] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z429,(zp true [11,25,47] [] 0 0 (by decide)),Z429,Z429⟩,⟨Z1343,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1343,Z1343⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u30 30),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u64 Z1634 64),(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2484 u128 128),(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30) u95 95),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [31,47] [16] 1 0 (by decide)),Z159,Z159⟩,⟨Z1016,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1016,Z1016⟩,⟨Z1973,(zp false [33,53] [40] 1 0 (by decide)),Z1973,Z1973⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u28 28) u92 92),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z340,(zp true [7,28,37] [] 0 0 (by decide)),Z340,Z340⟩,⟨Z1193,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1193,Z1193⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,17,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95) u128 128)⟩,⟨⟨Z499,(zp true [11,31,62] [] 0 0 (by decide)),Z499,Z499⟩,⟨(R (R Z1407 u92 92) u95 95),(zp true [28,47,62] [] 0 0 (by decide)),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 25 2 (by decide))⟩,⟨⟨(R Z775 u95 95),(R (R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1754,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z1754,Z1754⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,14] [16] 1 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z190,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z190,Z190⟩,⟨Z1082,(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1082,Z1082⟩,⟨Z2017,(R (R (zp false [3,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z2017,Z2017⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z372,(R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z372,Z372⟩,⟨(R (R Z1251 u86 86) u120 120),(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 3 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1516 u95 95),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [19,47] [16] 1 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z934 u86 86),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1879,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1879,Z1879⟩,⟨(R Z2650 u56 56),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z255,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z255,Z255⟩,⟨Z1114,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1114,Z1114⟩,⟨Z2049,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),Z2049,Z2049⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u95 95),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z391,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z391,Z391⟩,⟨Z1306,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1306,Z1306⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 11 3 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1582,(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [26,41] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z988,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z988,Z988⟩,⟨Z1949,(R (R (R (zp false [27,29] [40] 0 0 (by decide)) u28 28) u30 30) u92 92),Z1949,Z1949⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z300,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z300,Z300⟩,⟨Z1165,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1165,Z1165⟩,⟨Z2084,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2084,Z2084⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,26,41] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1353,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1353,Z1353⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z165,Z165⟩,⟨Z1022,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1022,Z1022⟩,⟨Z1982,(zp false [3,6,9] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2827,(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),Z2827,Z2827⟩⟩,⟨⟨Z344,(zp true [7,31,37] [] 0 0 (by decide)),Z344,Z344⟩,⟨(R Z1199 u95 95),(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2155,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),Z2155,Z2155⟩,(R u64 (zu 63 0 [62,61,59] (by decide)) 64)⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u45 Z2312 45),(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 26 2 (by decide))⟩,⟨⟨Z810,(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z810,Z810⟩,⟨Z1771,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1771,Z1771⟩,⟨Z2522,(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),Z2522,Z2522⟩,(zb 59 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [11,47] [16] 1 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,28,31] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1841,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1841,Z1841⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1091 u86 86),(R (R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u86 86) u120 120) u126 126),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2025,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u28 28) u92 92),Z2025,Z2025⟩,⟨Z2959,(R (R (R (zp false [27,29,51] [] 0 0 (by decide)) u28 28) u30 30) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1255,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1255,Z1255⟩,⟨bk43.2.1.1.1.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,(zb 5 1 (by decide))⟩,⟨⟨Z565,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z565,Z565⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z960,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z960,Z960⟩,⟨Z1886,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1886,Z1886⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [18,39,51] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z262,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z262,Z262⟩,⟨Z1151,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z1151,Z1151⟩,⟨Z2054,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Z2054,Z2054⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z395,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z395,Z395⟩,⟨Z1317,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1317,Z1317⟩,⟨Z2242,(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),Z2242,Z2242⟩,(zb 13 2 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1586,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z993,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z993,Z993⟩,⟨Z1962,(R (R (zp false [27,53] [40] 1 0 (by decide)) u28 28) u92 92),Z1962,Z1962⟩,⟨Z2731,(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),Z2731,Z2731⟩⟩,⟨⟨Z320,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z320,Z320⟩,⟨Z1175,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1175,Z1175⟩,⟨Z2093,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2093,Z2093⟩,(R u64 (zu 61 0 [60,63,53] (by decide)) 64)⟩,⟨⟨Z471,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z471,Z471⟩,⟨(R Z1357 u92 92),(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [9,17,27] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨Z177,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z177,Z177⟩,⟨Z1034,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1034,Z1034⟩,⟨Z1987,(zp false [3,6,57] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨Z2831,(R (zp false [23,29,54] [] 0 0 (by decide)) u30 30),Z2831,Z2831⟩⟩,⟨⟨Z349,(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),Z349,Z349⟩,⟨Z1204,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1204,Z1204⟩,⟨Z2178,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u28 28) u92 92),Z2178,Z2178⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨(R Z510 u78 78),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1487 u30 30),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [9,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 28 4 (by decide))⟩,⟨⟨Z820,(zp true [14,22,31] [] 0 0 (by decide)),Z820,Z820⟩,⟨Z1775,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1775,Z1775⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,23,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 61 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z923,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z923,Z923⟩,⟨Z1853,(zp false [9,17] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.1.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120) u126 126),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1098,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1098,Z1098⟩,⟨Z2035,(R (R (R (zp false [3,27,29] [] 0 0 (by decide)) u28 28) u30 30) u92 92),Z2035,Z2035⟩,⟨Z2992,(R (R (R (zp false [27,30,53] [] 0 0 (by decide)) u28 28) u92 92) u95 95),Z2992,Z2992⟩⟩,⟨⟨Z383,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z383,Z383⟩,⟨Z1281,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1281,Z1281⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,30,53] [] 0 0 (by decide)) u95 95),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 7 1 (by decide))⟩,⟨⟨(R Z589 u28 28),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1573,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1573,Z1573⟩,⟨bk45.2.2.1.2.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z971,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z971,Z971⟩,⟨Z1890,(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),Z1890,Z1890⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z277,(zp true [7,14,31] [] 0 0 (by decide)),Z277,Z277⟩,⟨Z1156,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨Z2062,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),Z2062,Z2062⟩,⟨(R u64 Z3057 64),(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z400,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z400,Z400⟩,⟨Z1339,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1339,Z1339⟩,⟨bk43.2.1.2.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 14 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1590,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1590,Z1590⟩,⟨Z2476,(R (R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2476,Z2476⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1001,(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1001,Z1001⟩,⟨Z1967,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),Z1967,Z1967⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u28 28) u92 92),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z331,(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),Z331,Z331⟩,⟨Z1181,(zp true [25,31,41] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R Z2101 u120 120),(zp false [5,17,23] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨Z484,(zp true [11,31,41] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1371,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 21 3 (by decide))⟩,⟨⟨Z755,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z755,Z755⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨Z181,(zp true [37,62] [32] 0 1 (by decide)),Z181,Z181⟩,⟨(R Z1039 u92 92),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1991,(R (R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1991,Z1991⟩,⟨(R Z2836 u120 120),(R (R (R (zp false [24,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z354,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z354,Z354⟩,⟨Z1215,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1215,Z1215⟩,⟨Z2201,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z2201,Z2201⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1497,(zp true [31,37,62] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 31 2 (by decide))⟩,⟨⟨(R Z824 u78 78),(zp true [14,25,37] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1781,(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1781,Z1781⟩,⟨bk113.1.2.2.1.2.1,(R (R (R (zp false [17,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,25,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [3,27] [40] 0 0 (by decide)) u28 28) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [17,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z187,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z187,Z187⟩,⟨Z1045,(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1045,Z1045⟩,⟨Z1996,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),Z1996,Z1996⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [24,29,39] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z363,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z363,Z363⟩,⟨Z1244,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1244,Z1244⟩,⟨Z2206,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z2206,Z2206⟩,(zb 0 3 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1513 u95 95),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨bk109.2.1.2.1.1,(zp false [9,51,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z931 u86 86),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1870,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1870,Z1870⟩,⟨Z2626,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u95 95),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,11,41] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1107,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1107,Z1107⟩,⟨Z2046,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),Z2046,Z2046⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (zp false [27,53,57] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z388,(zp true [11,14,41] [] 0 0 (by decide)),Z388,Z388⟩,⟨Z1302,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1302,Z1302⟩,⟨bk107.1.2.2.1.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u86 86) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1578,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),Z88,Z88⟩,⟨Z984,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z984,Z984⟩,⟨bk109.1.1.2.2.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(R (R (R (zp false [20,27,30] [] 0 0 (by decide)) u28 28) u92 92) u95 95),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zp true [7,19,25] [] 0 0 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1162,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1162,Z1162⟩,⟨Z2079,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2079,Z2079⟩,⟨bk45.2.2.2.1.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1350,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1350,Z1350⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u30 30),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R Z2485 u128 128),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [31,47] [32] 0 1 (by decide)),Z160,Z160⟩,⟨Z1018,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1018,Z1018⟩,⟨Z1976,(zp false [53,57] [40] 1 0 (by decide)),Z1976,Z1976⟩,⟨Z2787,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z341,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z341,Z341⟩,⟨(R Z1195 u95 95),(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95) u128 128)⟩,⟨⟨Z500,(zp true [11,35,37] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 25 4 (by decide))⟩,⟨⟨(R Z776 u95 95),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1755,(R (R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 59 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,26] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1833,(R (zp false [3,29] [46] 0 0 (by decide)) u30 30),Z1833,Z1833⟩,⟨Z2574,(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),Z2574,Z2574⟩⟩,⟨⟨Z192,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z192,Z192⟩,⟨Z1083,(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1083,Z1083⟩,⟨Z2018,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),Z2018,Z2018⟩,⟨Z2942,(R (R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u28 28) u30 30) u92 92) u95 95),Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1252 u120 120),(zp true [26,28,31] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u95 95),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1517,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z1517,Z1517⟩,⟨bk45.2.2.1.1.1,(R (R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 34 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z936,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z936,Z936⟩,⟨Z1882,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1882,Z1882⟩,⟨(R Z2651 u56 56),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z256,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z256,Z256⟩,⟨(R Z1119 u30 30),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2050,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),Z2050,Z2050⟩,⟨bk43.2.2.1.2.2.2,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u95 95),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z392,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z392,Z392⟩,⟨Z1307,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1307,Z1307⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1583,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [26,47] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z989,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z989,Z989⟩,⟨Z1955,(R (R (R (zp false [27,29] [40] 1 0 (by decide)) u28 28) u30 30) u92 92),Z1955,Z1955⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z308,(R (zp true [7,21,28] [] 0 0 (by decide)) u86 86),Z308,Z308⟩,⟨Z1166,(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1166,Z1166⟩,⟨Z2086,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2086,Z2086⟩,bk109.2.2.2.2.1⟩,⟨⟨Z455,(zp true [11,26,47] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R Z1354 u92 92),(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.2.1.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 17 4 (by decide))⟩,⟨⟨Z724,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z724,Z724⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u95 95),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [31,62] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1027,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1027,Z1027⟩,⟨Z1983,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1983,Z1983⟩,⟨Z2828,(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),Z2828,Z2828⟩⟩,⟨⟨Z346,(zp true [7,31,38] [] 0 0 (by decide)),Z346,Z346⟩,⟨(R Z1200 u95 95),(R (zp true [25,37,59] [] 0 0 (by decide)) u124 124),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2175,(R (zp false [5,20,30] [] 0 0 (by decide)) u95 95),Z2175,Z2175⟩,(R u64 (zu 63 0 [62,61,47] (by decide)) 64)⟩,⟨⟨(R Z507 u78 78),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1412 u95 95),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨Z811,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z811,Z811⟩,⟨Z1772,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1772,Z1772⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z894,(zp true [14,28,41] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1847,(R (R (zp false [5,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1847,Z1847⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120) u124 124),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1093 u86 86),(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2028,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),Z2028,Z2028⟩,⟨Z2962,(R (R (R (zp false [27,29,53] [] 0 0 (by decide)) u28 28) u30 30) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z380,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z380,Z380⟩,⟨Z1257,(zp true [26,28,62] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u86 86) u120 120),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z967,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z967,Z967⟩,⟨Z1887,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z1887,Z1887⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [18,39,57] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z263,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z263,Z263⟩,⟨Z1152,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),Z1152,Z1152⟩,⟨Z2056,(zp false [5,6,39] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z397,(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z397,Z397⟩,⟨Z1327,(zp true [26,47,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk43.2.1.2.1.2.2,(R (R (R (zp false [6,27,29] [] 0 0 (by decide)) u28 28) u30 30) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 13 3 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1587,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1587,Z1587⟩,⟨Z2435,(R (R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u28 28) u30 30) u92 92),Z2435,Z2435⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [28,31] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z995,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z995,Z995⟩,⟨Z1964,(R (R (zp false [27,57] [40] 1 0 (by decide)) u28 28) u92 92),Z1964,Z1964⟩,⟨Z2734,(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),Z2734,Z2734⟩⟩,⟨⟨Z321,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z321,Z321⟩,⟨Z1177,(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),Z1177,Z1177⟩,⟨(R Z2098 u120 120),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨Z472,(zp true [11,28,41] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1358,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2294 u124 124),(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(zb 18 5 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨Z178,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z178,Z178⟩,⟨(R Z1036 u92 92),(R (R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1988,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1988,Z1988⟩,⟨Z2833,(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),Z2833,Z2833⟩⟩,⟨⟨Z350,(zp true [7,35,41] [] 0 0 (by decide)),Z350,Z350⟩,⟨Z1209,(R (zp true [25,38,59] [] 0 0 (by decide)) u124 124),Z1209,Z1209⟩,⟨Z2179,(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),Z2179,Z2179⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨(R Z511 u78 78),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1488 u30 30),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [9,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(m.conC 5 (by decide))⟩,⟨⟨Z821,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z821,Z821⟩,⟨Z1778,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [17,24,27] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z924,Z924⟩,⟨Z1856,(zp false [9,23] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1099,(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),Z1099,Z1099⟩,⟨Z2038,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z2038,Z2038⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R (zp false [27,30,54] [] 0 0 (by decide)) u28 28) u92 92) u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z384,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z384,Z384⟩,⟨Z1283,(zp true [26,31,62] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨bk107.2.1.1.1.1,(zp false [5,33,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 7 3 (by decide))⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1574,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z1574,Z1574⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [25,31] [16] 1 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z979,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z979,Z979⟩,⟨bk45.1.1.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z286,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z286,Z286⟩,⟨Z1158,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1158,Z1158⟩,⟨Z2064,(zp false [5,9,39] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u64 Z3063 64),(R (zp false [29,39,54] [] 0 0 (by decide)) u30 30),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z401,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z401,Z401⟩,⟨Z1340,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1340,Z1340⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1591,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1591,Z1591⟩,⟨Z2479,(R (R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2479,Z2479⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [28,62] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1002,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1002,Z1002⟩,⟨Z1968,(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),Z1968,Z1968⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u28 28) u30 30) u92 92),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z334,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Z334,Z334⟩,⟨Z1184,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1184,Z1184⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [5,17,27] [] 0 0 (by decide)) u28 28) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z488,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z488,Z488⟩,⟨(R Z1383 u28 28),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 22 3 (by decide))⟩,⟨⟨Z772,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u124 124),Z772,Z772⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z183,(R (R (zp true [38,55] [16] 1 0 (by decide)) u56 56) u120 120),Z183,Z183⟩,⟨(R Z1040 u92 92),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1992,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z1992,Z1992⟩,⟨(R Z2837 u120 120),(R (R (zp false [24,27,39] [] 0 0 (by decide)) u28 28) u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z356,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z356,Z356⟩,⟨Z1218,(R (zp true [25,41,59] [] 0 0 (by decide)) u124 124),Z1218,Z1218⟩,⟨Z2202,(R (zp false [5,24,29] [] 0 0 (by decide)) u30 30),Z2202,Z2202⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,41,47] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1498,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1498,Z1498⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 31 4 (by decide))⟩,⟨⟨(R Z825 u78 78),(zp true [14,25,41] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1782,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z1782,Z1782⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [17,27,33] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(m.conC 6 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
