import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599029) (lf 57349) (lf 57349)) (node (lf 10671562897) (lf 105563317338136) (lf 10671562897) (lf 10671562897)) (node (lf 105015911309471) (lf 131956428636256) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826971) (lf 134152230699056) (lf 1826971) (lf 1826971))) (node (node (lf 92918464454789) (lf 3440925) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716705222823) (lf 9371954882630858309662) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455598217) (lf 14966718512) (lf 114912455598217) (lf 114912455598217)) (lf 7852564517)) (node (node (lf 9346855575561) (lf 3424597) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289668611578937106450) (lf 139650460008506) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 131405666967695) (lf 6789068428839538032652) (lf 131405666967695) (lf 131405666967695)) (lf 9224444023324234301610)) (node (node (lf 954862087250813060) (lf 7084306408210998558736) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651826838) (lf 123157516910646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237781) (lf 114359142055956) (lf 121510599237781) (lf 121510599237781)) (lf 132507057660081))) (node (node (node (lf 4630585349) (lf 17114783935) (lf 4630585349) (lf 4630585349)) (node (lf 3557105701) (lf 109961363914776) (lf 3557105701) (lf 3557105701)) (node (lf 12953575609) (lf 1004410478170505224) (lf 12953575609) (lf 12953575609)) (node (lf 761933) (lf 104465953177656) (lf 761933) (lf 761933))) (node (node (lf 2885787659) (lf 3227943) (lf 2885787659) (lf 2885787659)) (node (lf 8560118009301034123428) (lf 8264961092519480180776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893214411) (lf 14966882372) (lf 13893214411) (lf 13893214411)) (lf 7449927719)) (node (node (lf 9731956877) (lf 3162467) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 131955086458956) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434569) (lf 96766418878476) (lf 62127843434569) (lf 62127843434569)) (lf 1080994218402152652)) (node (node (lf 12282224791) (lf 138548129792016) (lf 12282224791) (lf 12282224791)) (node (lf 101717107974313) (lf 138550948364346) (lf 101717107974313) (lf 101717107974313)) (node (lf 974919) (lf 97867541135396) (lf 974919) (lf 974919)) (lf 13724936101522781798452))) (node (node (node (lf 13221798021) (lf 139654084690112) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774343) (lf 7084306415907579953182) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377247941) (lf 950363984509779982) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 129755526299716) (lf 1826975) (lf 1826975))) (node (node (lf 139277) (lf 3178809) (lf 139277) (lf 139277)) (node (lf 2885984269) (lf 8265069178910537269288) (lf 2885984269) (lf 2885984269)) (node (lf 100344237589254090412032012) (lf 1071972723750453328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 108807456308923179341512744)) (node (node (lf 114910844559497) (lf 3457393) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973625493) (lf 2064508) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461298487312) (lf 6493920524759159963662) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 9372026984762366017742)) (node (node (lf 14563877013) (lf 8265006115321614434320) (lf 14563877013) (lf 14563877013)) (node (lf 11585104749883086422042) (lf 138551351017536) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1630359) (lf 127554489745446) (lf 1630359) (lf 1630359)) (lf 8523800691))) (node (node (node (lf 13745036271623) (lf 3244303) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999399) (lf 6863008537417445982238) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 1004417077119418404) (lf 15503777927) (lf 15503777927)) (node (lf 1892581) (lf 8781713142954398154832) (lf 1892581) (lf 1892581))) (node (node (lf 9961593097067841052682) (lf 3227973) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 62126769446953) (lf 138550545711156) (lf 62126769446953) (lf 62126769446953)) (node (lf 130305886822541) (lf 93467615510536) (lf 130305886822541) (lf 130305886822541)) (lf 1080992018976014504)) (node (node (lf 5704458261) (lf 3383707) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 123157382692916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353737) (lf 90169885884436) (lf 132506252353737) (lf 132506252353737)) (lf 62129454063665)) (node (node (lf 156132396138508) (lf 123154966773776) (lf 156132396138508) (lf 156132396138508)) (node (lf 35738356244511) (lf 8855365009061525962828) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008925627771322520) (lf 134151828045866) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 16980599027)))) (node (node (node (node (lf 1161938600137375748) (lf 16980484317) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15100797073) (lf 1245208) (lf 15100797073) (lf 15100797073)) (node (lf 864796144299327646) (lf 9372081019704308629600) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056395) (lf 8560226095687728234544) (lf 2056395) (lf 2056395))) (node (node (lf 92919001391241) (lf 3359007) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160359) (lf 98967321215016) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668971721) (lf 1062965522348212272) (lf 128107668971721) (lf 128107668971721)) (lf 15638241477)) (node (node (lf 44531361898505) (lf 3424599) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617462112403) (lf 123158187999296) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532684431) (lf 6493992581253686394892) (lf 131405532684431) (lf 131405532684431)) (lf 7584194637)) (node (node (lf 1677910023) (lf 8855193839290336739344) (lf 1677910023) (lf 1677910023)) (node (lf 31339772813337) (lf 139650191573046) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206549) (lf 6494001601647080685604) (lf 134705007206549) (lf 134705007206549)) (lf 8892402629997261095088))) (node (node (node (lf 2483200005) (lf 17114833121) (lf 2483200005) (lf 2483200005)) (node (lf 98967322140804) (lf 9298077831044803428376) (lf 98967322140804) (lf 98967322140804)) (node (lf 12953526449) (lf 950350790235832332) (lf 12953526449) (lf 12953526449)) (node (lf 16980386013) (lf 134152767569976) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476770955) (lf 3195179) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034107016) (lf 7600923341861002149928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893197963) (lf 15571083368) (lf 13893197963) (lf 13893197963)) (lf 15638257863)) (node (node (lf 97316511015049) (lf 3178857) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412517) (lf 131955220676686) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434513) (lf 97865930522636) (lf 62127843434513) (lf 62127843434513)) (lf 1957999)) (node (node (lf 31337759285257) (lf 9297969740255699828752) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107875993) (lf 8265042170506912530496) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777875) (lf 107763145932836) (lf 1777875) (lf 1777875)) (lf 134706483601589))) (node (node (node (lf 2617368583) (lf 3227907) (lf 2617368583) (lf 2617368583)) (node (lf 126455112851590) (lf 100066161770526) (lf 126455112851590) (lf 126455112851590)) (node (lf 1026937276964864197) (lf 14161182740) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1585320401457348696) (lf 134154378182736) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112709673787531) (lf 3506491) (lf 112709673787531) (lf 112709673787531)) (node (lf 7315267621) (lf 123156577386536) (lf 7315267621) (lf 7315267621)) (node (lf 114912724082829) (lf 6493884492663606050824) (lf 114912724082829) (lf 114912724082829)) (lf 132506789404873)) (node (node (lf 3422724115) (lf 3277173) (lf 3422724115) (lf 3422724115)) (node (lf 828761849185206420) (lf 100067638165556) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912858316945) (lf 96766553096206) (lf 114912858316945) (lf 114912858316945)) (lf 1144046262788341966)) (node (node (lf 119309428007049) (lf 8265042144118633463824) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911211163) (lf 112163608428616) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 8707655929791062081578) (lf 6510288981) (lf 6510288981)) (lf 16577880247))) (node (node (node (lf 40134926082057) (lf 3408145) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 7084387480700872769566) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 950356289538883622) (lf 57729796874309) (lf 57729796874309)) (lf 1990887)) (node (node (lf 87420906365063) (lf 3424585) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 123157516910646) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707800064226900869260) (lf 101164197019656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449960523)) (node (node (lf 83418980840614172431630340) (lf 83572547584016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 7084387493895012302902) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265082710607389065360) (lf 93468420816916) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 132507192107217)) (node (node (lf 156136825323532) (lf 138548129792016) (lf 156136825323532) (lf 156136825323532)) (node (lf 69823350956063) (lf 123158993305676) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 9002812845468741419056) (lf 679963) (lf 679963)) (lf 17114816747)))) (node (node (node (node (lf 1138823) (lf 14093884496544902398014) (lf 1138823) (lf 1138823)) (node (lf 15101075609) (lf 7527091320773662916632) (lf 15101075609) (lf 15101075609)) (node (lf 1581121) (lf 139654889193596) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 8781695110963702595632) (lf 1810525) (lf 1810525))) (node (node (lf 6198790635083801870468) (lf 3522847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 113260972589096) (lf 128104984289445) (lf 128104984289445)) (node (lf 7969930299079227113608) (lf 1062965522482430002) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906676901)) (node (node (lf 44533509398541) (lf 3318163) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816619585683) (lf 139650862661696) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 6567788564747913576460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507057873101)) (node (node (lf 3691241495) (lf 102264245534736) (lf 3691241495) (lf 3691241495)) (node (lf 35737953542185) (lf 9371846811632964010042) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406036) (lf 6494019616045590200356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846332147))) (node (node (node (lf 10000343173) (lf 17114603713) (lf 10000343173) (lf 10000343173)) (node (lf 125356406513796) (lf 123155503644696) (lf 125356406513796) (lf 125356406513796)) (node (lf 11953940561512800755716) (lf 14161117196) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1135030266232471756) (lf 107764890763326) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 13624270987) (lf 3178801) (lf 13624270987) (lf 13624270987)) (node (lf 12483649674) (lf 7527172394363048755240) (lf 12483649674) (lf 12483649674)) (node (lf 59928820162635) (lf 15973736558) (lf 59928820162635) (lf 59928820162635)) (lf 16040911015)) (node (node (lf 9731940489) (lf 3309929) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 1736788) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 9002839847275296391180) (lf 62128917192781) (lf 62128917192781)) (lf 13503584177088541540430)) (node (node (lf 10330573028832560988168) (lf 100065222246416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845495992488) (lf 112163071557696) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1777815) (lf 130852890460196) (lf 1777815) (lf 1777815)) (lf 134705544077493))) (node (node (node (lf 13355786375) (lf 3326211) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 116558836432926) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276964839556) (lf 1062965520469164052) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1843417) (lf 130857722298476) (lf 1843417) (lf 1843417))) (node (node (lf 918813498284261508) (lf 3375425) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 138549740404776) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 81372987424776) (lf 121510062301381) (lf 121510062301381)) (lf 132506789388457)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 105565196386356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085573265) (lf 9002803819577788989454) (lf 123709085573265) (lf 123709085573265)) (lf 62129856946257)) (node (node (lf 483355) (lf 8265060158517142978576) (lf 483355) (lf 483355)) (node (lf 855786745484361882) (lf 8265096218100487585864) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288921) (lf 101166478721066) (lf 6510288921) (lf 6510288921)) (lf 1144050111280365750))) (node (node (node (lf 79791760605869319544422404) (lf 3178773) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 9371810767442782191646) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 1044957720237375526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7315726437)) (node (node (lf 113810124955783) (lf 3490125) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995911824) (lf 139650191573046) (lf 105564995911824) (lf 105564995911824)) (node (lf 1695823) (lf 127552476479496) (lf 1695823) (lf 1695823)) (lf 16846266603)) (node (node (lf 99516071190661) (lf 83572547584016) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322675) (lf 105565330604086) (lf 135802505322675) (lf 135802505322675)) (node (lf 696403) (lf 96766955749396) (lf 696403) (lf 696403)) (lf 16175194321)) (node (node (lf 10551960982613777399822) (lf 86871619387416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216672799) (lf 138552156323916) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 8707691961886615994416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372081034555501134010)))) (node (node (node (node (lf 1089541) (lf 17114816759) (lf 1089541) (lf 1089541)) (node (lf 123158188507288) (lf 7822284261949826400280) (lf 123158188507288) (lf 123158188507288)) (node (lf 175926223028280) (lf 1004399483054063624) (lf 175926223028280) (lf 175926223028280)) (node (lf 794717) (lf 104465550524466) (lf 794717) (lf 794717))) (node (node (lf 7379454317793767399558) (lf 3309861) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716705222793) (lf 138549740404776) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443753096) (lf 1062965522885083192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9003074085041038983332)) (node (node (lf 10035389090457605750796) (lf 3473761) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1089971177462849682) (lf 1638472) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53331750412365) (lf 93467883945996) (lf 53331750412365) (lf 53331750412365)) (lf 139104396091597)) (node (node (lf 12282175639) (lf 116557896908816) (lf 12282175639) (lf 12282175639)) (node (lf 94298575369917379513745432) (lf 123157785346106) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 974937) (lf 96768029491236) (lf 974937) (lf 974937)) (lf 9224480056519836713138))) (node (node (node (lf 11074117765) (lf 16175079617) (lf 11074117765) (lf 11074117765)) (node (lf 1324114368224616454) (lf 9372026936926361485336) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 125907840344261) (lf 1062965519932293132) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 130854635290686) (lf 778271) (lf 778271))) (node (node (lf 1155085) (lf 3195187) (lf 1155085) (lf 1155085)) (node (lf 128655344099466) (lf 8855337967672552390696) (lf 128655344099466) (lf 128655344099466)) (node (lf 44535388872717) (lf 1071972722542493758) (lf 44535388872717) (lf 44535388872717)) (lf 1908841)) (node (node (lf 14026940557) (lf 3162479) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025331) (lf 139653010145376) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750363153) (lf 127552744914956) (lf 53331750363153) (lf 53331750363153)) (lf 132507192058063)) (node (node (lf 12416393367) (lf 9371783738148436525072) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 116561118134336) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 96768163708966) (lf 1827015) (lf 1827015)) (lf 1103514964915290292))) (node (node (node (lf 11208417415) (lf 3227913) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061863) (lf 138549069316126) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503794375) (lf 1004403882979688484) (lf 15503794375) (lf 15503794375)) (node (lf 942181) (lf 8781695118660283990078) (lf 942181) (lf 942181))) (node (node (lf 1171471) (lf 3522881) (lf 1171471) (lf 1171471)) (node (lf 4362477585) (lf 112162266251316) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301325) (lf 8560027915313891016712) (lf 121510062301325) (lf 121510062301325)) (lf 1080992019110461608)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 112162266251316) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912724066449) (lf 127552879132686) (lf 114912724066449) (lf 114912724066449)) (lf 62129856716849)) (node (node (lf 12550660251) (lf 8265069165716397735952) (lf 12550660251) (lf 12550660251)) (node (lf 1126002723126591642) (lf 9372026963314640552008) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368537) (lf 114360618450986) (lf 14564368537) (lf 14564368537)) (lf 8523833459))) (node (node (node (lf 110510650499207) (lf 3408153) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121824421) (lf 112160789856286) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 950357389721616432) (lf 110514274869385) (lf 110514274869385)) (lf 7852630117)) (node (node (lf 927828394321764490) (lf 3293521) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1080969475564830864) (lf 123157785346106) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 100949364644900102929465358) (lf 78074720927756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040943819)) (node (node (lf 810731505810817156) (lf 8855148803294062952464) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 9371846809433940754486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 9002803822876323872788) (lf 1744981) (lf 1744981)) (lf 132507057856721)) (node (node (lf 10671546511) (lf 92369177608216) (lf 10671546511) (lf 10671546511)) (node (lf 140200686117051) (lf 123159127523406) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056413) (lf 114361021104176) (lf 2056413) (lf 2056413)) (lf 1711436586065756268))))) (node (node (node (node (node (lf 90117) (lf 16980599021) (lf 90117) (lf 90117)) (node (lf 12953313433) (lf 112160387203096) (lf 12953313433) (lf 12953313433)) (node (lf 140200551866551) (lf 9298240000213807661152) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728715) (lf 8560145030894435418160) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499205) (lf 3473693) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121824393) (lf 131951999451166) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906181) (lf 950367285326413872) (lf 128107668906181) (lf 128107668906181)) (lf 6778560549)) (node (node (lf 26939175854093) (lf 3490133) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289920813158069854226) (lf 109964048269376) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 131405532717255) (lf 81373255860236) (lf 131405532717255) (lf 131405532717255)) (lf 1941613)) (node (node (lf 1237015) (lf 7379454313390888255504) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9298167919530025418806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 127553281785876) (lf 134704738771141) (lf 134704738771141)) (lf 16175145169))) (node (node (node (lf 1409392645) (lf 17114718399) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599102173188) (lf 7600977376260437671960) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953575601) (lf 1044957718224109576) (lf 12953575601) (lf 12953575601)) (node (lf 1024093) (lf 114361557975096) (lf 1024093) (lf 1024093))) (node (node (lf 2885804043) (lf 3260711) (lf 2885804043) (lf 2885804043)) (node (lf 8560081976655523119240) (lf 100066832859176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772262603) (lf 14161674320) (lf 15772262603) (lf 15772262603)) (lf 6912794663)) (node (node (lf 97316511015053) (lf 3195235) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638579221) (lf 1671244) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523123217) (lf 7674638245168773726220) (lf 44535523123217) (lf 44535523123217)) (lf 1135039063399416012)) (node (node (lf 12282159239) (lf 139647641436176) (lf 12282159239) (lf 12282159239)) (node (lf 101717107974297) (lf 139650460008506) (lf 101717107974297) (lf 101717107974297)) (node (lf 581655) (lf 101166076067876) (lf 581655) (lf 581655)) (lf 13724904574675183108148))) (node (node (node (lf 7231862348606289805445) (lf 138554573062336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 7379454321087469649950) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 1004407180038225934) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 127557308317776) (lf 1843297) (lf 1843297))) (node (node (lf 5167521805) (lf 3277113) (lf 5167521805) (lf 5167521805)) (node (lf 7315218469) (lf 8855364989270316662824) (lf 7315218469) (lf 7315218469)) (node (lf 100344827939109294114947084) (lf 1071986467847127148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13282128667113555558440)) (node (node (lf 14027202705) (lf 3482023) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 2080894) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912858317001) (lf 81373390077966) (lf 114912858317001) (lf 114912858317001)) (lf 1144046262788374758)) (node (node (lf 12416393353) (lf 8855301925681393827856) (lf 12416393353) (lf 12416393353)) (node (lf 105015911276715) (lf 7600977402648716738632) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 129753513033766) (lf 2023575) (lf 2023575)) (lf 8523800679))) (node (node (node (lf 22541129293831) (lf 3293455) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112241161) (lf 7084369466302363254814) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035941177416278150) (lf 1044957720103157796) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1925349) (lf 8781713156148537688168) (lf 1925349) (lf 1925349))) (node (node (lf 9961593097067841052678) (lf 3260741) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 62125695639569) (lf 102266795671606) (lf 62125695639569) (lf 62125695639569)) (node (lf 130306960629901) (lf 6789194527430081380360) (lf 130306960629901) (lf 130306960629901)) (lf 1925227)) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 131953475846196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085524113) (lf 91269397528596) (lf 123709085524113) (lf 123709085524113)) (lf 13577312605488510795824)) (node (node (lf 1279072873453092876) (lf 131951059927056) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823350956091) (lf 113263388508236) (lf 69823350956091) (lf 69823350956091)) (node (lf 761939) (lf 6789203556619568693296) (lf 761939) (lf 761939)) (lf 16980599019)))) (node (node (node (node (lf 1106053) (lf 1139548161054703836) (lf 1106053) (lf 1106053)) (node (lf 15101075615) (lf 138548666662936) (lf 15101075615) (lf 15101075615)) (node (lf 9371810785588751548574) (lf 138554572243056) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1663131) (lf 8707800048277673082928) (lf 1663131) (lf 1663131))) (node (node (lf 110511187435657) (lf 3408159) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402121) (lf 100066832859176) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013001) (lf 1071972721602969648) (lf 119311039013001) (lf 119311039013001)) (lf 15638241445)) (node (node (lf 44533509398543) (lf 3359067) (lf 44533509398543) (lf 44533509398543)) (node (lf 133602945179827) (lf 131954281152576) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297862) (lf 90169349013516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389501005)) (node (node (lf 3691192343) (lf 92368640737296) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 105565599039546) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 6789149506826970382372) (lf 134704470204565) (lf 134704470204565)) (lf 8255348851))) (node (node (node (lf 4630683653) (lf 17114833089) (lf 4630683653) (lf 4630683653)) (node (lf 125356406538405) (lf 8855364980474223640600) (lf 125356406538405) (lf 125356406538405)) (node (lf 1581241) (lf 950356287794053132) (lf 1581241) (lf 1581241)) (node (lf 14832804045) (lf 8560226100085774745656) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3244331) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 8265006128515753967656) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 15839420524) (lf 15772246155) (lf 15772246155)) (lf 15638257831)) (node (node (lf 114908697059465) (lf 3211625) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 1687630) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 8707664920497642422284) (lf 53331750395977) (lf 53331750395977)) (lf 69826572574799)) (node (node (lf 10330428896601853558792) (lf 9371756716550672252944) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703145) (lf 8855337980866691924032) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827033) (lf 114360215797796) (lf 1827033) (lf 1827033)) (lf 139104664461525))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981128999046) (lf 102265185058846) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 954875284611965060) (lf 14966489108) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1585320401457348688) (lf 129757942218856) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112709673787525) (lf 3522875) (lf 112709673787525) (lf 112709673787525)) (node (lf 7315267597) (lf 9298167911833444024360) (lf 7315267597) (lf 7315267597)) (node (lf 130305886871749) (lf 76974940848136) (lf 130305886871749) (lf 130305886871749)) (lf 132506789404841)) (node (node (lf 3422773267) (lf 3252619) (lf 3422773267) (lf 3422773267)) (node (lf 1098979476296319140) (lf 9371765743541136310324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709085573321) (lf 7231916388498450808846) (lf 123709085573321) (lf 123709085573321)) (lf 1144045712696983758)) (node (node (lf 7969822186296669536392) (lf 8855337954478412857360) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610987) (lf 8265069196502723313736) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385289) (lf 6789203553321033809962) (lf 5973385289) (lf 5973385289)) (lf 17114783975))) (node (node (node (lf 79790579942186610048679940) (lf 3457297) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 8264979101420431556638) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 1004399485067329574) (lf 44535120437257) (lf 44535120437257)) (lf 1990891)) (node (node (lf 113809185431687) (lf 3342667) (lf 113809185431687) (lf 113809185431687)) (node (lf 132504104607913) (lf 131953610063926) (lf 132504104607913) (lf 132504104607913)) (node (lf 8707854109071898132620) (lf 8560117987306438590472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449960491)) (node (node (lf 99516071190675) (lf 7526956208386795044880) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 8264979114614571089974) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609906966672) (lf 9002776801278559600660) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507192107185)) (node (node (lf 1302559) (lf 139647641436176) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 9298167931624653324364) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 101166881374256) (lf 1007691) (lf 1007691)) (lf 17114816699)))) (node (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 1204359) (lf 1204359)) (node (lf 15101075601) (lf 8264961083723387158552) (lf 15101075601) (lf 15101075601)) (node (lf 35738356228145) (lf 950340894362599432) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321749) (lf 8781713125362212110384) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379382255801213173892) (lf 3178789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 123156577386536) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560226109437932765320) (lf 14161477688) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443547845)) (node (node (lf 44533509398537) (lf 3375457) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213631667) (lf 112163608428616) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 91268860657676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104127639757)) (node (node (lf 10268893331) (lf 105562780467216) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542169) (lf 112162668904506) (lf 35737953542169) (lf 35737953542169)) (node (lf 9002984002601856041108) (lf 93469494558756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662515))) (node (node (node (lf 11074084997) (lf 16980517089) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 9371954879332323426328) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266820) (lf 14966423564) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 794719) (lf 114361960628286) (lf 794719) (lf 794719))) (node (node (lf 11476885643) (lf 3244337) (lf 11476885643) (lf 11476885643)) (node (lf 15704998059) (lf 7600959370658021179432) (lf 15704998059) (lf 15704998059)) (node (lf 42336231399437) (lf 16376291444) (lf 42336231399437) (lf 42336231399437)) (lf 16577781927)) (node (node (lf 97316510998665) (lf 3342697) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987297813) (lf 131956428636256) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 104463000387596) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735787)) (node (node (lf 10330573028832560971784) (lf 9371765723749927010320) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 864792845495992472) (lf 8265069192104676802624) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728711) (lf 134151425392676) (lf 1728711) (lf 1728711)) (lf 1135041812513980628))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174565) (lf 123155906297886) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 1098994317488193556) (lf 1630279) (lf 1630279)) (node (lf 1843409) (lf 134156257230956) (lf 1843409) (lf 1843409))) (node (node (lf 112159850864778) (lf 3408193) (lf 112159850864778) (lf 112159850864778)) (node (lf 4362477609) (lf 139649252048936) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323589) (lf 6125057697579801018376) (lf 130306155323589) (lf 130306155323589)) (lf 128108474212521)) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 8265042163909842763828) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 132505178595473) (lf 104463134605326) (lf 132505178595473) (lf 132505178595473)) (lf 62129856946225)) (node (node (lf 3959676955) (lf 8855355968876922372112) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078634) (lf 8855446071655795523656) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973286937) (lf 9002839863767970807850) (lf 5973286937) (lf 5973286937)) (lf 2056315))) (node (node (node (lf 79791760605869320014209030) (lf 3277077) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 7600959365160463040542) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877768) (lf 1062965521677123622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7852597349)) (node (node (lf 711647915559436422) (lf 3359055) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131954281685160) (lf 105565599039546) (lf 131954281685160) (lf 131954281685160)) (node (lf 61028331806735) (lf 129751499767816) (lf 61028331806735) (lf 61028331806735)) (lf 15906726091)) (node (node (lf 117108257235077) (lf 86871082516496) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418983) (lf 9371810780636921724982) (lf 135801968418983) (lf 135801968418983)) (node (lf 1745107) (lf 7674638249566820237332) (lf 1745107) (lf 1745107)) (lf 16175194289)) (node (node (lf 10551960982613777367054) (lf 92369177608216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11732696719620923932726) (lf 139651667968076) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1827037) (lf 9002839867066505691184) (lf 1827037) (lf 1827037)) (lf 2072701)))) (node (node (node (node (lf 872488965) (lf 17114816751) (lf 872488965) (lf 872488965)) (node (lf 123158188507280) (lf 105563317338136) (lf 123158188507280) (lf 123158188507280)) (node (lf 175926223028272) (lf 1004403881100640264) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369941) (lf 127555295051826) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379454317793767399556) (lf 3326245) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521225897) (lf 139649252048936) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663051) (lf 14161526846) (lf 1663051) (lf 1663051)) (lf 1892455)) (node (node (lf 10035389090457605750792) (lf 3490145) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1089973376486105234) (lf 113263388508236) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 62127843434573) (lf 8707628891700623392780) (lf 62127843434573) (lf 62127843434573)) (lf 139104127590605)) (node (node (lf 10671546515) (lf 123154966773776) (lf 10671546515) (lf 10671546515)) (node (lf 11511056563710617616424) (lf 9371954898024021098554) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 729111) (lf 8560081973902582349860) (lf 729111) (lf 729111)) (lf 2007157))) (node (node (node (lf 13221601413) (lf 139654890127584) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192706764806) (lf 138548666662936) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 112713432342661) (lf 1098994316951322636) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 134153170223166) (lf 1843423) (lf 1843423))) (node (node (lf 1140957195) (lf 3309875) (lf 1140957195) (lf 1140957195)) (node (lf 3288686629) (lf 109962437656616) (lf 3288686629) (lf 3288686629)) (node (lf 59928820162573) (lf 1071979319612260414) (lf 59928820162573) (lf 59928820162573)) (lf 62129453998121)) (node (node (lf 114910844559501) (lf 3285391) (lf 114910844559501) (lf 114910844559501)) (node (lf 99517816152213) (lf 1966192) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843385361) (lf 129751768203276) (lf 62127843385361) (lf 62127843385361)) (lf 140203907735759)) (node (node (lf 101715094462601) (lf 7379562399781945344016) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576115755) (lf 8855446067257749012544) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023647) (lf 8560081975002093977638) (lf 2023647) (lf 2023647)) (lf 9298262528114529304756))) (node (node (node (lf 13356032135) (lf 3293449) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 139648580960286) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 14161313828) (lf 13490512007) (lf 13490512007)) (node (lf 876647) (lf 8781713133058793504830) (lf 876647) (lf 876647))) (node (node (lf 43432789811215) (lf 3547567) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583834161) (lf 116560312827956) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323533) (lf 6494001586253917896712) (lf 130306155323533) (lf 130306155323533)) (lf 8855486620552901755048)) (node (node (lf 1677893651) (lf 3506557) (lf 1677893651) (lf 1677893651)) (node (lf 34638441930791) (lf 8265069185507607035956) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353741) (lf 129751902421006) (lf 132506252353741) (lf 132506252353741)) (lf 62129722695761)) (node (node (lf 12550627475) (lf 8855364976076177129488) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 138551887888456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 127554758180906) (lf 15101272265) (lf 15101272265)) (lf 8523833451))) (node (node (node (lf 92919001325703) (lf 3424537) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335525) (lf 113260301500446) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 950360688256548912) (lf 128107132035271) (lf 128107132035271)) (lf 7315693637)) (node (node (lf 927828394321764486) (lf 3342673) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1080969475564830864) (lf 131953878499386) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 100949364644900102929432590) (lf 7674485122781442850828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040943787)) (node (node (lf 954846693886673028) (lf 86871082516496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 97866467393556) (lf 64327135043605) (lf 64327135043605)) (lf 132507057856689)) (node (node (lf 12819095695) (lf 98966247473176) (lf 12819095695) (lf 12819095695)) (node (lf 106115691372703) (lf 131955220676686) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810587) (lf 127555160834096) (lf 1810587) (lf 1810587)) (lf 1711436586065756252))))) (node (node (node (node (node (lf 155653) (lf 16980549869) (lf 155653) (lf 155653)) (node (lf 15100797081) (lf 123155503644696) (lf 15100797081) (lf 15100797081)) (node (lf 140200551866527) (lf 138553498501216) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056403) (lf 8707718983484380266544) (lf 2056403) (lf 2056403))) (node (node (lf 92919001325701) (lf 3490077) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289447) (lf 138549069316126) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502109321) (lf 950373882396278832) (lf 119310502109321) (lf 119310502109321)) (lf 15906709733)) (node (node (lf 44531361898509) (lf 3539285) (lf 44531361898509) (lf 44531361898509)) (node (lf 11289920815357093109778) (lf 112163071557696) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 113813078204559) (lf 9002677717688710758412) (lf 113813078204559) (lf 113813078204559)) (lf 68727060930637)) (node (node (lf 1677910035) (lf 7600815242275805528080) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 9371954895824997842998) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 129752305074196) (lf 134704738771093) (lf 134704738771093)) (lf 16175145137))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 8855355973274968883224) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575601) (lf 950337596096102412) (lf 12953575601) (lf 12953575601)) (node (lf 15101305045) (lf 127555697705016) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3309863) (lf 9597722763) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 7379562412976084877352) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758980235) (lf 14966980688) (lf 13758980235) (lf 13758980235)) (lf 16040927463)) (node (node (lf 114908697059469) (lf 3309923) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864371) (lf 139651667968076) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192783) (lf 8707655913298387664908) (lf 62128917192783) (lf 62128917192783)) (lf 1135037413930598604)) (node (node (lf 6715326495144419672198) (lf 8264952072126085890064) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719529) (lf 7527172407557188288576) (lf 106115288719529) (lf 106115288719529)) (node (lf 974871) (lf 8560118002699601379364) (lf 974871) (lf 974871)) (lf 139104664576213))) (node (node (node (lf 1006706695) (lf 3162371) (lf 1006706695) (lf 1006706695)) (node (lf 100066833784966) (lf 8264898036627138740254) (lf 100066833784966) (lf 100066833784966)) (node (lf 125907840311429) (lf 1004392886789505044) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517712) (lf 129756331606096) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5167521805) (lf 3359035) (lf 5167521805) (lf 5167521805)) (node (lf 7315218445) (lf 113260972589096) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939107644646129676) (lf 1099008066416705644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13282160193960348811304)) (node (node (lf 7674638247921714299016) (lf 3178869) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702591025301) (lf 139654889193596) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085573325) (lf 90169483231246) (lf 123709085573325) (lf 123709085573325)) (lf 1080995317913796814)) (node (node (lf 14563877001) (lf 105562780467216) (lf 14563877001) (lf 14563877001)) (node (lf 105015911276699) (lf 8265060189303468556360) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002143725928598) (lf 134151559610406) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800631))) (node (node (node (lf 22541666230281) (lf 3326223) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061861) (lf 8264961087021922041886) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 1062965521542905892) (lf 1646665) (lf 1646665)) (lf 1990885)) (node (node (lf 87420906365067) (lf 3293509) (lf 87420906365067) (lf 87420906365067)) (node (lf 62126769446929) (lf 105565330604086) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898132676) (lf 96766150443016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449976939)) (node (node (lf 5704425477) (lf 3506559) (lf 5704425477) (lf 5704425477)) (node (lf 105015777091763) (lf 138550545711156) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178546321) (lf 6567806583544469602324) (lf 132505178546321) (lf 132505178546321)) (lf 132507192107241)) (node (node (lf 156136825372692) (lf 9298239956233342550032) (lf 156136825372692) (lf 156136825372692)) (node (lf 35738356211743) (lf 8265096220299510841420) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 97868346441776) (lf 1007709) (lf 1007709)) (lf 16980598971)))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 1138821) (lf 1138821)) (node (lf 12953264273) (lf 139648178307096) (lf 12953264273) (lf 12953264273)) (node (lf 1144019871287689374) (lf 139654083887216) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056347) (lf 8781587024572645507120) (lf 2056347) (lf 2056347))) (node (node (lf 110512261177481) (lf 3440927) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716705222821) (lf 102265856147496) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035209) (lf 1098994319367241776) (lf 128107132035209) (lf 128107132035209)) (lf 16443613413)) (node (node (lf 26939175837705) (lf 3440987) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816485367955) (lf 1572928) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191291231262545068174) (lf 8707601870102859120652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 110016824881924623630630988)) (node (node (lf 2080563219) (lf 98965710602256) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558553) (lf 9371810782835944980538) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 91270471270436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7852679219))) (node (node (node (lf 4630814725) (lf 17114734817) (lf 4630814725) (lf 4630814725)) (node (lf 125355601207428) (lf 113259898847256) (lf 125355601207428) (lf 125355601207428)) (node (lf 1581233) (lf 950357387305697292) (lf 1581233) (lf 1581233)) (node (lf 16980353237) (lf 8707800052675719594040) (lf 16980353237) (lf 16980353237))) (node (node (lf 10403045515) (lf 3309867) (lf 10403045515) (lf 10403045515)) (node (lf 1342130966965346314) (lf 8855301938875533361192) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1053955576194228362) (lf 15839518828) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16577847527)) (node (node (lf 11879456911) (lf 3228009) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 138552290541646) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 9002812825677532119052) (lf 62127843418185) (lf 62127843418185)) (lf 13503521126143666995278)) (node (node (lf 10330573011789929414664) (lf 6863008529720864587792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288703129) (lf 109964048269376) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777863) (lf 127554355527716) (lf 1777863) (lf 1777863)) (lf 139104664461493))) (node (node (node (lf 10134560903) (lf 3293443) (lf 10134560903) (lf 10134560903)) (node (lf 126456052375686) (lf 105563719991326) (lf 126456052375686) (lf 126456052375686)) (node (lf 1026932878649892996) (lf 950373880517230612) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1585320401457315920) (lf 130857453863016) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79174300680324) (lf 3277119) (lf 79174300680324) (lf 79174300680324)) (node (lf 7315169293) (lf 9371954888128416448552) (lf 7315169293) (lf 7315169293)) (node (lf 112713566560397) (lf 6493893499862860808200) (lf 112713566560397) (lf 112713566560397)) (lf 128108608430249)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 102266661453876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 132505178595529) (lf 7674638246268285353998) (lf 132505178595529) (lf 132505178595529)) (lf 1974385)) (node (node (lf 1269787) (lf 109960827043856) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8855365006862502707272) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 97867943788586) (lf 5973385241) (lf 5973385241)) (lf 17114783927))) (node (node (node (lf 79791760533807327459983364) (lf 3490065) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 102265185058846) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1004403883113906214) (lf 57729259970569) (lf 57729259970569)) (lf 133056612319460)) (node (node (lf 113810124972175) (lf 3391821) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030800529) (lf 1490998) (lf 132503030800529) (lf 132503030800529)) (node (lf 8707854107422429315212) (lf 107761266884616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7181262891)) (node (node (lf 117108257235091) (lf 8264825971336519286800) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669479) (lf 102266795671606) (lf 135802102669479) (lf 135802102669479)) (node (lf 8855446076609906933904) (lf 6567833605142233874452) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16175194345)) (node (node (lf 10551960965571011592206) (lf 86871619387416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216705591) (lf 131955086458956) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 7674674293757002055728) (lf 614427) (lf 614427)) (lf 16846315707)))) (node (node (node (node (lf 1204363) (lf 14093884494345342271550) (lf 1204363) (lf 1204363)) (node (lf 105563720712336) (lf 100065759117336) (lf 105563720712336) (lf 105563720712336)) (node (lf 1441187619047669808) (lf 1004392885984198664) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321741) (lf 101167015591986) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454313395251101828) (lf 3195173) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262138234951729288) (lf 14966784056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443547813)) (node (node (lf 10035244958226898321416) (lf 3408225) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 837769598330101906) (lf 113263120072776) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1712209) (lf 8707610877302113878028) (lf 1712209) (lf 1712209)) (lf 139104396091621)) (node (node (lf 10671562903) (lf 109960827043856) (lf 10671562903) (lf 10671562903)) (node (lf 31339638497305) (lf 116560715481146) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002017000365523092) (lf 8707628904894762926116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880243))) (node (node (node (lf 13221568645) (lf 16980517057) (lf 13221568645) (lf 13221568645)) (node (lf 1324087979945549830) (lf 131951596797976) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 11953940565911115702276) (lf 950367282910494732) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 778319) (lf 127556100358206) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3309873) (lf 13624500363) (lf 13624500363)) (node (lf 15704875146) (lf 7822320299542938452008) (lf 15704875146) (lf 15704875146)) (node (lf 59928551710733) (lf 16376389748) (lf 59928551710733) (lf 59928551710733)) (lf 15503777959)) (node (node (lf 114908697043081) (lf 3244397) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973740197) (lf 1835104) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418129) (lf 107761535320076) (lf 62127843418129) (lf 62127843418129)) (lf 132507192090831)) (node (node (lf 10268893333) (lf 8264979093723850162192) (lf 10268893333) (lf 10268893333)) (node (lf 864792845495894168) (lf 8855365002464456196160) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023635) (lf 93469628776486) (lf 2023635) (lf 2023635)) (lf 1135041812513980596))) (node (node (node (lf 11208351879) (lf 3178761) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 131951999451166) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 1004393987374891044) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 134156391448686) (lf 843877) (lf 843877))) (node (node (lf 112159649513604) (lf 3440961) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288670225) (lf 102266661453876) (lf 3288670225) (lf 3288670225)) (node (lf 114912724033677) (lf 6493992579054663139336) (lf 114912724033677) (lf 114912724033677)) (lf 132506789159081)) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 107761669537806) (lf 123709085556937) (lf 123709085556937)) (lf 62129856913489)) (node (node (lf 10671579283) (lf 112159850332176) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078618) (lf 123158724870216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272277) (lf 104465013653546) (lf 15101272277) (lf 15101272277)) (lf 8523849851))) (node (node (node (lf 79791760605869320014209028) (lf 3293461) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 109961766567966) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 14161362986) (lf 114912455614661) (lf 114912455614661)) (lf 7047258181)) (node (node (lf 7600770206283894702214) (lf 3457359) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131953274978448) (lf 113262180548666) (lf 131953274978448) (lf 131953274978448)) (node (lf 100949364644900102929465414) (lf 134149546344456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15906726059)) (node (node (lf 117110136316053) (lf 6715326490739862650896) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642742935) (lf 8265042165009354391606) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990867) (lf 8560081965106489327636) (lf 1990867) (lf 1990867)) (lf 132507191877809)) (node (node (lf 10671579279) (lf 7379454317788934766616) (lf 10671579279) (lf 10671579279)) (node (lf 106115691405495) (lf 8265096221399022469198) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810643) (lf 104465416306736) (lf 1810643) (lf 1810643)) (lf 68727732084845)))) (node (node (node (node (lf 1409359877) (lf 17114816703) (lf 1409359877) (lf 1409359877)) (node (lf 123158188458128) (lf 7600959361861928157208) (lf 123158188458128) (lf 123158188458128)) (node (lf 1441187619047669808) (lf 14161084424) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 761941) (lf 129754318340146) (lf 761941) (lf 761941))) (node (node (lf 1138699) (lf 3162407) (lf 1138699) (lf 1138699)) (node (lf 128104984289417) (lf 98967321215016) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302231115) (lf 14966833214) (lf 5302231115) (lf 5302231115)) (lf 7449944167)) (node (node (lf 10035389090457605734408) (lf 3514795) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1089973376620322962) (lf 116561923440716) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 44535523155985) (lf 6567833600744187363340) (lf 44535523155985) (lf 44535523155985)) (lf 9298240007368016167116)) (node (node (lf 12282159251) (lf 131951059927056) (lf 12282159251) (lf 12282159251)) (node (lf 11511025036863824265240) (lf 131953878499386) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 679959) (lf 8707655926492527198244) (lf 679959) (lf 679959)) (lf 68727329169461))) (node (node (node (lf 11074183301) (lf 139654890127552) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707719) (lf 139648178307096) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 14161133582) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827023) (lf 114362363281476) (lf 1827023) (lf 1827023))) (node (node (lf 5167489035) (lf 3359031) (lf 5167489035) (lf 5167489035)) (node (lf 3288686605) (lf 7600977385056530694184) (lf 3288686605) (lf 3288686605)) (node (lf 59928551661581) (lf 1099000917779185732) (lf 59928551661581) (lf 59928551661581)) (lf 13282160193960349040712)) (node (node (lf 11879456905) (lf 3342703) (lf 11879456905) (lf 11879456905)) (node (lf 134702322573477) (lf 138554572243056) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192721) (lf 130851279847436) (lf 62128917192721) (lf 62128917192721)) (lf 140203773485263)) (node (node (lf 10268876937) (lf 7527136352371890192400) (lf 10268876937) (lf 10268876937)) (node (lf 11585104751532957909018) (lf 123158187999296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826967) (lf 8560118003799113007142) (lf 1826967) (lf 1826967)) (lf 1135041811574325428))) (node (node (node (lf 7305658333200028598407) (lf 3326217) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 7527082316872943042590) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 14966620196) (lf 15503843527) (lf 15503843527)) (node (lf 942183) (lf 8707908152260916215888) (lf 942183) (lf 942183))) (node (node (lf 9961376916589078724614) (lf 3178821) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7583703057) (lf 131953475846196) (lf 7583703057) (lf 7583703057)) (node (lf 130306960629957) (lf 6789149491433807593480) (lf 130306960629957) (lf 130306960629957)) (lf 1049465172316979368)) (node (node (lf 5704425491) (lf 3539325) (lf 5704425491) (lf 5704425491)) (node (lf 65425170178103) (lf 113261777895476) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709085556881) (lf 130851414065166) (lf 123709085556881) (lf 123709085556881)) (lf 62129722695729)) (node (node (lf 12550627467) (lf 116557896908816) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 129753781469226) (lf 15101272217) (lf 15101272217)) (lf 8523833403))) (node (node (node (lf 110511187370119) (lf 3375389) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 116558836432926) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 1004403883784994864) (lf 114912455614601) (lf 114912455614601)) (lf 7315693605)) (node (node (lf 927828394254614662) (lf 3375445) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 1523770) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 6493920523659648335884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16846250155)) (node (node (lf 954862087250813074) (lf 9371657637358869921808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 101165002326036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16175177937)) (node (node (lf 105014032031887) (lf 100065759117336) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117047) (lf 123159530176596) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 129754184122416) (lf 1827019) (lf 1827019)) (lf 1711436586065690716))))) (node (node (node (node (node (lf 90119) (lf 16980549853) (lf 90119) (lf 90119)) (node (lf 12953313425) (lf 131951596797976) (lf 12953313425) (lf 12953313425)) (node (lf 140200551833759) (lf 139653010145376) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728667) (lf 8781505959779352690736) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111941) (lf 3522845) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335497) (lf 139648580960286) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 1044957720908464176) (lf 128106595131529) (lf 128106595131529)) (lf 16443580645)) (node (node (lf 26939175854089) (lf 3359063) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619602099) (lf 113262583201856) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717199) (lf 6272631652368769122316) (lf 131405532717199) (lf 131405532717199)) (lf 8389533805)) (node (node (lf 2080579607) (lf 8264898028930557345808) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558581) (lf 138550679928886) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206597) (lf 134150351650836) (lf 134705007206597) (lf 134705007206597)) (lf 16174948529))) (node (node (node (lf 4630618117) (lf 17114833137) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 112160387203096) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581247) (lf 950340894631034892) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 129754720993336) (lf 15101305037) (lf 15101305037))) (node (node (lf 10403029131) (lf 3326247) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034123400) (lf 7527136365566029725736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15772278987) (lf 15570985064) (lf 15772278987) (lf 15772278987)) (lf 16577798375)) (node (node (lf 9731956873) (lf 3342691) (lf 9731956873) (lf 9731956873)) (node (lf 29140480991253) (lf 123159127523406) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412305) (lf 6789203536828359393292) (lf 53331750412305) (lf 53331750412305)) (lf 1135039063399366860)) (node (node (lf 1253401) (lf 98965710602256) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 7600959383852160712768) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038938879508502) (lf 104464611000356) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664576181))) (node (node (node (lf 2617319431) (lf 3195139) (lf 2617319431) (lf 2617319431)) (node (lf 126456052383911) (lf 92369580261406) (lf 126456052383911) (lf 126456052383911)) (node (lf 125908377182341) (lf 950356288330924052) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 130855843250256) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 630797) (lf 3391803) (lf 630797) (lf 630797)) (node (lf 3288637453) (lf 116559507521576) (lf 3288637453) (lf 3288637453)) (node (lf 130306155323595) (lf 5239505895649074839560) (lf 130306155323595) (lf 130306155323595)) (lf 13282160193960214593576)) (node (node (lf 1204243) (lf 3195253) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 7527091336166825705524) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178595533) (lf 93468018163726) (lf 132505178595533) (lf 132505178595533)) (lf 1144046262788374734)) (node (node (lf 14564139161) (lf 7527172381168909221904) (lf 14564139161) (lf 14564139161)) (node (lf 138001528610995) (lf 8855355999663247949896) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777753) (lf 96768432144426) (lf 1777753) (lf 1777753)) (lf 17114783987))) (node (node (node (lf 40133852274697) (lf 3375377) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 100066161770526) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 1099000915631702052) (lf 40136939708425) (lf 40136939708425)) (lf 1925351)) (node (node (lf 113809185431691) (lf 3342661) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124835161333628944) (lf 113261912113206) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8117504253868195217548) (lf 8560081958509419560968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315742763)) (node (node (lf 5704687637) (lf 3539327) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957927) (lf 139650057355316) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609906966728) (lf 6789167512429386874900) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16175194349)) (node (node (lf 156136825372684) (lf 9372026932528314974224) (lf 156136825372684) (lf 156136825372684)) (node (lf 69823350956087) (lf 8855446073854818779212) (lf 69823350956087) (lf 69823350956087)) (node (lf 761883) (lf 8707664940288851722288) (lf 761883) (lf 761883)) (lf 17114816755)))) (node (node (node (node (lf 1204357) (lf 14093884496544902529118) (lf 1204357) (lf 1204357)) (node (lf 15100747921) (lf 98966247473176) (lf 15100747921) (lf 15100747921)) (node (lf 1144019871287656606) (lf 9372081028500401651824) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9224371956932425629850) (lf 8707908134668730171440) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261243017) (lf 3490079) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 105564391079976) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769540) (lf 14161428530) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906676933)) (node (node (lf 44531361882121) (lf 3539291) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213615283) (lf 138551351017536) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297806) (lf 6494001588452941152268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104396091627)) (node (node (lf 2080563207) (lf 100065222246416) (lf 2080563207) (lf 2080563207)) (node (lf 31339772715033) (lf 109963645616186) (lf 31339772715033) (lf 31339772715033)) (node (lf 8117540287063797563540) (lf 8560036937906308562980) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577896691))) (node (node (node (lf 9463472261) (lf 17114734785) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682362613892) (lf 116558433779736) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1613893) (lf 950360685840629772) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 8707908139066776682552) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476787339) (lf 3506477) (lf 11476787339) (lf 11476787339)) (node (lf 129205167022219) (lf 105564391079976) (lf 129205167022219) (lf 129205167022219)) (node (lf 1679437) (lf 15973638254) (lf 1679437) (lf 1679437)) (lf 16040911047)) (node (node (lf 14026940559) (lf 3260777) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864357) (lf 139651802185806) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 101164465455116) (lf 44535388905489) (lf 44535388905489)) (lf 13503584177088541573198)) (node (node (lf 10330573028832560988180) (lf 8264961079325340647440) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101716973658265) (lf 8265060184905422045248) (lf 101716973658265) (lf 101716973658265)) (node (lf 2023641) (lf 129753378816036) (lf 2023641) (lf 2023641)) (lf 139104664330421))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 113260301500446) (lf 1384489) (lf 1384489)) (node (lf 1026937276696404100) (lf 1044951121959649300) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1843421) (lf 134155988795496) (lf 1843421) (lf 1843421))) (node (node (lf 918813498284261508) (lf 3350935) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1351139264657915916) (lf 131952670539816) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 130305886871693) (lf 78074452492296) (lf 130305886871693) (lf 130305886871693)) (lf 132506789388489)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 9371783757939645825076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912858284177) (lf 8707655914397899292686) (lf 114912858284177) (lf 114912858284177)) (lf 62129856946281)) (node (node (lf 253979) (lf 7600977371862391160848) (lf 253979) (lf 253979)) (node (lf 138001260109995) (lf 113263120072776) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 9002812842170206535722) (lf 6510288969) (lf 6510288969)) (lf 16577781943))) (node (node (node (lf 79791760605864921497911300) (lf 3522833) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 105563719991326) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 14161330214) (lf 57729796874249) (lf 57729796874249)) (lf 1876069)) (node (node (lf 113810124955787) (lf 3457357) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607889) (lf 138550679928886) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854109071898083468) (lf 114358336749576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040960235)) (node (node (lf 117110136283283) (lf 8855121781696298680336) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841255) (lf 9371783759039157452854) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609772716176) (lf 6789194534027151147028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 132507192074449)) (node (node (lf 10551960982613777399830) (lf 8855148807692109463576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705567) (lf 9372026965513663807564) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 8560118009296671146032) (lf 1007643) (lf 1007643)) (lf 16846250171)))) (node (node (node (node (lf 80273610948740) (lf 115457101795695841518534718) (lf 80273610948740) (lf 80273610948740)) (node (lf 123155906756752) (lf 102264782405656) (lf 123155906756752) (lf 123155906756752)) (node (lf 1441187619047669808) (lf 1004393985495842824) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389402717) (lf 8707691962986127622194) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379454317793297612932) (lf 3260709) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 1376296) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 1044957721445335096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15369543845)) (node (node (lf 10035389073414974177288) (lf 3440993) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1089973376620331187) (lf 131954818023496) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 44535523156041) (lf 6494019602851450667020) (lf 44535523156041) (lf 44535523156041)) (lf 132507057823949)) (node (node (lf 10268893319) (lf 113259361976336) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 8855446063959214129210) (lf 35737953443865) (lf 35737953443865)) (node (lf 729171) (lf 6789194542823244169252) (lf 729171) (lf 729171)) (lf 16846315699))) (node (node (node (lf 10000375941) (lf 16980385985) (lf 10000375941) (lf 10000375941)) (node (lf 1324114369164148775) (lf 9298239960631389061144) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 117111747322053) (lf 1044951121422778380) (lf 117111747322053) (lf 117111747322053)) (node (lf 1040479) (lf 129755123646526) (lf 1040479) (lf 1040479))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128655344099466) (lf 8265042157312772997160) (lf 128655344099466) (lf 128655344099466)) (node (lf 59928820162629) (lf 1062965523287736382) (lf 59928820162629) (lf 59928820162629)) (lf 9076870068535266164902)) (node (node (lf 11879456909) (lf 3309933) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 138553498501216) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 114358605185036) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735783)) (node (node (lf 10268893321) (lf 102264245534736) (lf 10268893321) (lf 10268893321)) (node (lf 864792845361676440) (lf 113262583201856) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728663) (lf 6789194543922755797030) (lf 1728663) (lf 1728663)) (lf 1135041812513849524))) (node (node (node (lf 13355835527) (lf 3211529) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 1294366) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 1004399484933111844) (lf 13893181639) (lf 13893181639)) (node (lf 876645) (lf 8707908142365311565886) (lf 876645) (lf 876645))) (node (node (lf 112159850864772) (lf 3506497) (lf 112159850864772) (lf 112159850864772)) (node (lf 7583703081) (lf 105565196386356) (lf 7583703081) (lf 7583703081)) (node (lf 130306960662733) (lf 90169080578056) (lf 130306960662733) (lf 130306960662733)) (lf 1080992019110461640)) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930803) (lf 8265060178308352278580) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579145) (lf 114358739402766) (lf 132505178579145) (lf 132505178579145)) (lf 62129856913457)) (node (node (lf 10671579275) (lf 9298077826646756917264) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998013082) (lf 131954818023496) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368585) (lf 107763548586026) (lf 14564368585) (lf 14564368585)) (lf 8389615675))) (node (node (node (lf 92918464454791) (lf 3375385) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999369) (lf 9371846796239801221150) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 14966669354) (lf 128106595147973) (lf 128106595147973)) (lf 7047258149)) (node (node (lf 927820697673220230) (lf 3211601) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 131954281685136) (lf 116560715481146) (lf 131954281685136) (lf 131954281685136)) (node (lf 100948774286038799349235726) (lf 6493893502061884063756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846282987)) (node (node (lf 117110136283269) (lf 6862900443329807499280) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 109963377180726) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728659) (lf 8707655917696434176020) (lf 1728659) (lf 1728659)) (lf 16175177961)) (node (node (lf 12819095707) (lf 8264898033328603856920) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 8855446074954330406990) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810635) (lf 107763951239216) (lf 1810635) (lf 1810635)) (lf 14020088513050675347548)))) (node (node (node (node (lf 2483101701) (lf 17114783983) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 8855337958876459368472) (lf 1351717) (lf 1351717)) (node (lf 175926222979120) (lf 14966390792) (lf 175926222979120) (lf 175926222979120)) (node (lf 8389369933) (lf 134152364916786) (lf 8389369933) (lf 8389369933))) (node (node (lf 1006739467) (lf 3211559) (lf 1006739467) (lf 1006739467)) (node (lf 6789194545579406164104) (lf 7084369471799921393704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12175328513094859710474) (lf 14161576004) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 7047274535)) (node (node (lf 79724190736521) (lf 3539297) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 6789194529629104635916) (lf 53331750412361) (lf 53331750412361)) (lf 1135039063399416036)) (node (node (lf 10671546503) (lf 1179664) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719541) (lf 9298239979323086733370) (lf 106115288719541) (lf 106115288719541)) (node (lf 778263) (lf 6789203550022498926628) (lf 778263) (lf 778263)) (lf 64328208916533))) (node (node (node (lf 13221666949) (lf 139654889996480) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 92369580261406) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111478853765) (lf 14966439950) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 127556503011396) (lf 2089183) (lf 2089183))) (node (node (lf 1140957189) (lf 3408183) (lf 1140957189) (lf 1140957189)) (node (lf 7315267627) (lf 112161460944936) (lf 7315267627) (lf 7315267627)) (node (lf 100344827939109294114947140) (lf 1062965524495695952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13282160193960349040680)) (node (node (lf 14026940553) (lf 3408241) (lf 14026940553) (lf 14026940553)) (node (lf 134702322573461) (lf 139654083887216) (lf 134702322573461) (lf 134702322573461)) (node (lf 101553901283135817486237712) (lf 134149814779916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203773452495)) (node (node (lf 12416393365) (lf 7600923328666862616592) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957843482) (lf 131954281152576) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023623) (lf 107763280150566) (lf 2023623) (lf 2023623)) (lf 2023543))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 98966650126366) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 1004410480049553444) (lf 13893165191) (lf 13893165191)) (node (lf 1594336947366314084) (lf 8781695128555888640080) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 9961593089371192508422) (lf 3195205) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416572945) (lf 1474612) (lf 35737416572945) (lf 35737416572945)) (node (lf 121509793800333) (lf 8560036922513145774088) (lf 121509793800333) (lf 121509793800333)) (lf 1080992019110232232)) (node (node (lf 3556974613) (lf 3359103) (lf 3556974613) (lf 3556974613)) (node (lf 34638307680295) (lf 8855446060660679245876) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178579089) (lf 134149948997646) (lf 132505178579089) (lf 132505178579089)) (lf 62129722499121)) (node (node (lf 837756402512576650) (lf 8855446040869469945872) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244535) (lf 8265069198701746569292) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564270233) (lf 130853293113386) (lf 14564270233) (lf 14564270233)) (lf 17114833147))) (node (node (node (lf 110512261111943) (lf 3391773) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402149) (lf 123155906297886) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 14161412144) (lf 128107132035269) (lf 128107132035269)) (lf 7852564549)) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 138550948364346) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967751) (lf 6567707499954620760076) (lf 131405666967751) (lf 131405666967751)) (lf 15772246187)) (node (node (lf 954862087049461892) (lf 92368640737296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 116560447045686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 104463537258516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16175177905)) (node (node (lf 8191210140077751713934) (lf 102264782405656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117023) (lf 131955623329876) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056415) (lf 130853695766576) (lf 2056415) (lf 2056415)) (lf 1711436585663037532))))))
set_option maxRecDepth 524288 in
private def p33651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc0bc9007802a03527ebc5750fce1e62447c88f1fae106a802c63f0fd61014412500381da1432800c5730c5616427ffc5730b213ff621b858c9ff7152425084e69ff31a1438f4ff78ae616327fac91d12353fce0a883149fe317447ec86489fdf07440f24fed90fe21e27c9c1cf030e3e4c0f7409b830e3ee204cc0990016026a7f5c59b0c913fa60b08fa98ae23ea27f3c30707a13f963eb87fa9fc70bfc70c4fe1860e0f527efc7330e6e19b27d5c6371f553f764b089129f57192448989611112257c7d549558c6e25527d6c6231f593ebe2e685711f5d3f6e73b8fd98832246c7ebc91d11ad3f564898fd392c2257a7e8c30706f93f3e08081e29f9b18dc3e283e710213f2e31b87c507e220427d6c3e91f593f262e886489f8f20447e2c95f12c2234420c49558c2e3e5c7d889550b32255c48a86489f87074c3eb863903220bfc1f583bd118e255c44581ee9f831f141f38fb09f7f115c24b4fbd9d4a1fea7ddc95712a93ee631c83e103a607ba7dbc959120215fa7dac903123a256c3fd4fb39d4a39da480c94d12011b1e30e85710b9215fc3638e769f6318dc3ea8f97102225544ab89629f5f15fc0d788ff91fe255c43c4fad8c6e1f547cb895512ae222c4b18fab83de16944084fa98afe24044a6888103c93a9675289549f4f1e6c3fd4fa5923a223a7d1cea703c921fe4ab887e9f430f9473e8f9f88323e764448f9b92c223427ccc1990f9a0df27cbc7d50ff53e560e78e7d1f2707947c8c88912c221f27c7c62b086e163a74cc4a91d313e360548ed29f1701bc44ec89d129e2152359c6b50d6617127c4c6fb0e850ec61d8836d1ebb171435a8f5c9f0f19ac0aa831a9f0b199c7c1c04f04913e0601b80d49eff048c0664f7d8dea3dee05482b69eb70d6c3508f5a81af02cc30740d381a6003406b4f798d621bec773824c9eef1bd41594f758052088a7b9c77b0d0a3dc635582850db13dbe00882489edb1a2475b86d69ed71a4c3da4f698d560a1478e4f67816214147b2c0f300a617127b1c151067e3b827b0c773084a0be27afc6250b213d7602d82489eb7094c11b4f59815e0ad27abc4bd0869239648888e49eab3c644494f5381aa3d4626784e30c1d3d3e0a88f4d806e05e27a5c0a905613d2622d80169e8f15ec2194f458cce19ac126801306393d0e0088015049a19a418e4f418bae171279fc6850db13cf6459892d929624b279dc6ef0e3d3ce60ee81db002d211642280089e6f015415a866704993cd635082369e67076c1ea4847908e0022798c6910e3d3cbe3ab86be9e1b3c341734f2d89c21142795c67f0af610d2794c5d70b213c9e26e84cb0c1d22de4a788b69e4b18242754f2380b617124a4c93b12913c8635882489e3f15e43d14f1d80aa092278dc0af0e913c664a7889c924f010434b822e91431a9436c484b90962282429c65f10a6249a78bc03904613c5601e8f138d2a08c2788c0570a121abc2314f0f8de21bcc3074f0d913a253c4584f0b8cda005c121866d002e1f3c784c1a307013c1e18d8f05802a0ada781c69104613c0634a87930462003c18c4eff8f261ed2454c95111513bf613c8efb045a3ba633086631dd13bee005800d0492199c15a4ef985660ac4331800d04593bde37a82b4860305241804ef5916e253c4604ef380821a5c2264ef190462102777c0410d2e113a43ac6f5056d213e0b4884f10e93bb637a87209173254445c4eeb81520ad2774c2491dcf004415a44ef8b620e02274c4ef0bee13a2772c4a509d53b8e2ef849691c3252c4704ee18f260c6a76fc0410d2e08b276ec6ff016a0ada76dc6950f260c6c00782309db3054418d4ed78cc60ad276ac0af1da71bec15a4727862a0c5c007866504611c8e39186630e4d3b4602482389d9f25844444ecd8d4a1b5a07dc6890dad03e607c801101f52fee54189e301b62fea765c793067a1ee24eec9a713ba1e744f44ec9808e3b1e34f82389d8b0a9c14f868b0dad3b0e05a860e9d831e4c34387b29d7f02c43074ebd94ea291c35d8a828dc31e0c36fc6e10cc21b7a75dc63b0ae617542e24cd984ba094466c4e9b8c7a3a6a75cc0a901993ade24184770b893ad637d87449c5f1bf415a4df19be21d843af8e2e9be337bc3ad8df09d673aac3a04eb18fde1fb43364eaf9d1207fc0eb80168933116422d824c892712642d684929d5b20844204eab8df21bdc3074ea98bbe072a363c9150d8b255c47f46558d8e19543624ea790fe3a964ab89149d4712a42894ea18c7e171440c860e9d3f0ebc0ba81ca8b3f16942cf88109d3b18f422b84a10a86143274dc4570a213a6622b863b0a96143274bc7e510153a5625084e49d271fac3cb831a9d23336c671826119cd1d2637d82b88e8f1d2433387469d1f20444b2c88f123a2592746c1d1077923de37f860e87a7237c4a888f687a30f4c30683d09d17003415a4e89833607540ff4e878d0e1b5a742c7130e3619b2741c2e50a6a030c08c4e7d8c72073c73e4e81870e0f7c17f83609cff14dc29884309cfb0f947394e7b8eaa1d447254e79875e072a73bc6330b92184c3244e759cee39d45b8838916a139de50d8a15070e283a73ac393071a2d22739c19103dd2fe6319863517f139c630a8533098139be319853d0ba21932736c5d10c8939ae05380ab0c1d39a63318e67807a08c2732c1510631) (ReplayFast.packedGroup 6 0x192286fc57d0d8a245432350dd8336005a86dc7d51021436683587faa1af1c143b1495992b21fea86ac30902ad434e349844c8f7b128428547b78f7a19943db50d1893a13da867c19b02ad4336358824ca1973aac3a250c98b2a3bcc1a950c78d121132847c6231fc9408e47f81aca043049c04089429e1308f4784501981520352807c0410d2e08c227ac49d09e9403643f893c9fd70c1c1bc4fe99fee3ea601f844c9f27128428644c7898e183a7abc159200139b61c78e6c9d9300c401a858e9d5f068c02885c49d3f05642c94cd9807a164a4b0c19d002d255e1c9908e92a318747d4494f8c6640624a6c633201d252e31c8f92928f18747f448898c6622224a1c6411d5d24f631190209277153480649398c7a408a499c6331fd524963118f96924719ec7ab492184b6336248ec2631d91236e2ec8e9e83e318e40f8464d8c66193227bc63509ed15fe2b8857e8c9718cc32548118c6e20420f6c63903d907ce31c81f2902718dc409480f8c6e203a40bc637102d13f631a84fc89f718d427d44f58c6a13d227cc63509f1232e46d88ca90db24744364885923a2212424c94b109121664a5885892132544484484792a2211a477c951128d237e4a888de912b254444a48ed928623ba435c94310d5169e4a685a6919f255c476485192c22142462c9611189127e467849e9223233c49e490f919e24ca47dc8cf11f5239e46788e691f3244447c48639222218a42dc91110b5233649d88cc918724ec4614873927621ca32fc94f0cbd21164a78844921b253c49c485f929e217a32fc9210cbd242e492865e9213248c32f45f1921e17c2475c90d0be1214648585f08b4f24242d3449f91d6127a004c851001121264248008a09f1f740e9904e8c8b18cc32250c5832207be31c81ee8c8f18cc32350c387860acc33582b1002a0c6a7fec5d70c563ff240ac63710291636316858c9e5700ac7954ecb8d2a3b2a76dc33d1db53c0619e8f00a1831ac475a4ea38c7a3a8a3ccc5750f31055e2bb81568b2b15cc2ca458f8ae6163a2c9c5730b25143631e850c8a1f18f4287450b8c7a142a288c63d0a21144e31e8512904b18fc412504b8802412a7ebc7c71fad3a263208e8883ff19040ff501788b21712736c18b0ba218cc0d890171cd942fe25084eaa17b00bc04850bb8cd21b622c6c5730f56163285cc6a70db942de31e84570b8942d619883331b4542ce463888a991b15ec6464fb78f3a3eda858c6231fdd42b63ce90aca027073c80950af92b623c648e88f09f6f15c43118fb69207240c4ad46db8d161b6a7dbc7fb02ce3eda7e4c6331f9142b63118fa88c9318cc32450ab8942189c2a284e4a15318e40c381eea14f18740b08fee9f3705647ff44179f36105a852c7e30fc219b2851c5fb0c1a202a474c94d11d1105620a9065036121ee43d894d11aa1062850c91f1fde221e46d888692bf258431b895f1021427e3ee863707da1f14408509d8c32426e3ee909983a20fbc7d5cfab0b36166474750978fba0fb4816509582721392801c64108ae153c801502b8bb240aa849c0cb002d15f62b8857ca123030c0f3508f82be419c20f4faf82c23eba846c87f11a5422e468841aa11320142744fa982ce3ea2843c03d02f542160b381e4a1070d2c838834ca1030cac0f2484d8012244442650578806415a83fc619039e406e31c901aa0571ebc815507d83ba3b4a83dc187035d16462b9862d0b2141e60ee9077894a183a83ac307069539ce31c83f11ce541ce2b881590afd41c601e822ca01b115c806506f90fe21a2481c91d120521be46d886e91e72584479506d8fca3f820d9c02f019906ae0d9859b035541ae2f785e503c941a62ab84e8a0cf06bc832d01511a93ff62b98ffca0c7030c28e81189f1f15cc7c75061807603324a0c9431281415e18390568b1b10f42c64f298ae618b43d78f28a0631f348189004a06b173481a502b8ae618b48154e919b7609dc748505f80aa091248dc91b123a235c20f505d8a9a3a6a82dc7190c5e202a82cc16103c93e7e31c8f9ea0af0e8c7cc50558ae640aa7cec3e1030e10647ce8fb8a0a73eec46950518c46057c8108fed035d40c63f5840303b240c4825504f87de3a3e31b8e8e9f8f18dc7e3504d82ee05bc00b504b8c8206840ec81fea093074481050478b8216fc1be50458c5a202a819c4a10c1d0dee31986170faa40ca1bcc3790b860dea821c885123a256a747ce8f03dd41062fc85fb07a940fe2018fd0917f22fc463c957118d22f64b088bc920f258448385a6a07b1f1c3e5866ca07717bc7e545918bb2164246cc8db11b123d64a188f4a0731c642af84eaa06f019c0d8503582c206ba809c63907e2404a819c8111faa1922818ced507ad40be1ef8418a05b0bfc746502b82ea1642322c5cf0a6e1912814c5750c1d409e35586daa04b39ac00b50238aa61442810c15f03c9407e03381aca03b1a2c11550138faa404c7394feb8b9e14e43234fc98c323f22444c8d111ae258448e888912363fac0f74f5f8ae63d7a80dcfc9030e247c0f7889191b6224280cc6190ba23f240d79017922e40564a6887aa02725947e54f9f9f3e07ba808c7d51f89403e46888d712c22474444891b03de179c3244fc587ce3f147e64f9b9f36257a7f8c6370c323fc2806c73b0a153f767ee8888a0171fa43f3866ca013)) (q (ReplayFast.packedGroup 6 0x483a92dc6191fb21922716cd211b320b346fe4e2b806a1a24243844c9bdb38b46f6875d1c55496637a86910e41495e01c80d4a4ab18b43178450a447119436b4cdb827e15aa669ccdb04d2097413a8cd299b7488c137825719b5488e9118cd4a4a71a541a187b8a4a3376c6d682bb1bf5493e6d68d39058e37ea926c18b2339492e6d582c11a6d49261a98151063948be924922f1a320b0c685522f858a48ba924cd3b1b5e0b046ee5247824604ec2865245801a00540bd52438016004c0bd52418eca3cfa91fc1f5015a03ca91ec1bd012148ee6fa8da7059238da91cc033246f1a4411652359c6a0eec6ed523390de247a918c695045548be1668d929c2f00e41144d9f818226da693c2bb057e0af46cf8e1723de349a916ce6b220948ae43f81e0a4533a9c0f352278df60aca912c07b002d488e1318d88a4434624824521f851e08a290ec01502fd486e73591f301994866348822aa42f00dc0bf41e9818226d20f0c1e10bce07a28d4c6d5235103c630a864681df03c40778016a23f00ec88f5215807a1652909c03d0082163a908c6630e89483e12687cb0d6220928c0d1810c9148361d58adea24b222c06186212249481e2ea8625240a1e4c7329206a4171a343da52039fee480c7ff520983b2085a903c7b50d26163a902cfff1fee0544901c03f02f139ce2fc85fb07ad25961f889651ce548062b286d5092d47fe359824ca3fb3a248fd81ff1286182c22f850ca3f717040cf850d23f312a400b51f78c1607fa7c7c5d71f1d47d633386d6a3e700dc01d858ea3e3020403b8016a3df00e478151ed814a03da8f5c5d10c9147a6487889aa3cf182427251e587ee07641ea4fdd9fba4312075c45f01d614328f1c66b0f7142ce85983bca1c3184c87050cf83aa433a8f0c1872345002605f8008a3bf1b0403791dd90b624c28edc5010ad547660c5894ea3af00bc06745618bb615828eac7e507a9474e0ed8318a35b062c8d651d182be059c51751cf8f2e0c6286ec19f21b947365c3879d1691472e2b1808d0bb6125a7d7c61d03163eba8e4c1cf2151471e38287d70ff9471633587209f6b3ed42bf51c38e161ff28ded1bd238a470c6e351c585760b1c68c51c3858234828decd99237a364a8e0c2bb059237728dfc2c31bf946f615e8d0aa37746ec52483ef15c546ee1f683f1149546e65768afd07d6295a8dbc5e50c9146d6244847b0b8946ce2f091b18d521a9c2e24bfd945e17445fe41af831606ba481c9031f2d46be1ea8e2f07a146b60c38a66a12f02a476b48bf83160bfc1f687c5212e22fc1b051ab83a2188c0f351a988ae153424b51a78a7a192a8a0c619228146961bc833b053d41461c49050a347057c4a7518382be460a8d0c3f5060e41028cfd0152069060644288c882fb0604007817ca33b05844a7519b8d5609328ccc87f2161408e2af81449f9f00340494905830e073c2e681610c3a408c2bf88fd120a3b3c4438fcf03d9465e0af91958712253a004c0c3017610c44738008a32700e406650fb815e005a79bc0af1e6d0fee1fd90faa3231f547db507d860e1fac8b387cd07a241f4412518f8dea3cc27d1c1610c3a073c7d18fc8a31b21fc0f2518ba16246267538fc8a30f0c3c33651858f261ee28c1c389035d460681d8912a2ff151c287517d8d2a1eca7eecfdd1ced25964b28814a2f71e747f251798b8607fa8bbc3eb03a6244c76790c4a2eb1bfc8b9c0b505693f462d885af07ea3f42836c1d920d945c6183906d069a0d2c0a79086a2df1f747d5408780fe021c00b516d8d9a1b4c336516b8dde19b28b4c6d30872123a8b3c30722cb1fac1ea512b81b644ac27c411781b6045a891c1d3224539b6116800b04911cfe0328e6c8e7b1cfc39e866ca2c71a3c2264e73839e39ca8b0c1cf03dd457e23185c4a2bb1f5c428515b8f3a059c6c35131a26207b28acc6690f69158636a8561092d232e1de88cb12b9455e8a091559d4e19228a9cff50c9145463c887b4a29f1c6438a844ca29b0294066514b8fd620928a4c5bf092d451e22b850aa28b245486cc87f1f7643628a1c5eb098545060e781e4a27f256c7fa864aa27b1274428513b8c1613aa27ac45509e944e60758016a1c343842bf5137889e1a3c2754e958a8e3a5289ac3130f3144ce2d685c10395127e24f800892331a5c22848f591ea2462898c5a309ed44be28c84f4a25b0fac0e990c4a25717b40f6480f88ae15aa2d0cfd311e61f54395880f0b4213ea894c6ef0e41449e02782a0a24b21fc0f1512387de42a2890c03b0899447e05280d0a047408c2bf447191d211c288ec61b02c61e742bf511b885e05642c751198c1213b288bc23f0f9e1ada88ac0350125444e3e68407104944460258092a21f004c0bc510da14a183a839c79b20e5442e2729109814a4182883c62110fe233c0f184c18bda1302882c0370199440e251866ca2031f241858798a1ff17bc408503b9d9e3f4c81d8e72a1fb129c39a850aa1f70764183904b07aa0f443f78f58a1f307640ff50f7802a05e287ac6690f6543560ce90d49f371e6c7cd45079d56141c25650f388ae1432878c4a509cd43be2d881fea1db1a3438f50eb8946183a874c0a501a925860d189609d33039c74c50899ffa10dc84450e7830e073c0f650e58c3219240e790e392263b3c0f64fd59faa1922870c6c5122a) (ReplayFast.packedGroup 6 0x19f46628411188a0ce418383b50386104453486ab0bfe18fc31d85f3107e2dcc4054a69971a29a2622c6010bfe18fc32092a707a92ad6662840b0c0217fc01c8335045a425c1ec467d8e2a33142058411063e16e431f863b0be616ac420883f25d61d34005801923e600bc01d803725ce1ddc402877d092e0d44183824b0d362ad433e82231136243c6528ca90d823086237846918412ad66338c63188a317c630857b08d22ad238accc5081610442dc85bb0c7e18ec9758039006e210441f92e70e1e1d9c3bb88050e2a1adc8c38350a3d347a435f52eb882218fc31d8841107e4bac64092e708161c6462e82bb203231da975c33506820d0c9754cc5882218fc320840d19894bae2ff85f310160d4438a822ca5d30aec62e52e7995a32041648c5ca5c318fc31d8767108149d693a8039045a1a4434a92baa5a700e491b52ad8cc608b2662c4111602327265ec2890f1119f633786830d0219f465e8cc500763cb293dc68b14e300e41164a6180ba005a205c40b187e4ab45308411254218042ff863f0c824afc538927b25bd4ab6205841125a549ee19d92ad07b249ec970840ea5a74a8c0968c3e94c3102c61f8a6108224a8c09692be94c34b9c20886010bfe0cd41ea92d314c14b9e208863f0c82103c969c41125a54b3e09680f8a54f0da42074c6d8d56091a205c4110c7e18ec41f840b0822036463686010bfe18fc31d86410be6086c10c83a30386210453083d50672202c3bf8c978efa0512530ca61193931b631f863b0c824a9a62cc6870db9315e3458c6c8817316462b80d90822102c9678691254618ec32092e70066325c11652e7a54618fc31d81450efa210296fc63b0b7a19042d59286a59f316495fcc33190f31741638c80881730cc20892e525524a8c643840b0f061a2c0a28c6d852e4a42205d2a9254616ec31f863b0b7a19042d592bb067a0d1c1bf840b04321d2c6364c87a5524a8c31d85bd0c8216ac95f836f259e4b7c3c4813f190e4aea96fc63f0c821d2c20652cf8f061a2c13f8145252300cc116474b8bfe18041ec874b2579316662b84110c0217fc619929125be4ab41ec92bd1dfa0d2c40292e498374b3c60d8c58a5cb31741668cac98af315c61952dd921a24a262bcc5725434a8464e529188224a4264bc0890431315e2088c572545306e60d826f192d2266037885b113131f6333872098af04f4208863b0b7a19042d58c5718fa4aec62e8c87868e4a1a63ec4110c7e18ec60c4c578c7e18ec1668cad18331dfc4204b8d971a308c1338c62971b09a496e4b738eee3cfa5b4cb6916e6315c1358c1896e709c41328c1496d331f462c8267183529c609392a294d3315c60c826f190d298e355824a94c318fc3208a6114c629a45c68a7094c7298431f864114c62dcc1f78b68a5c7196418152b7809e092a52dca5b256d4b4e1d192d2a5c316ec2de838106fe4b7e9629284a5bb09d460a52db968a2cf43958b2ca5b31ac41234aef968a29641f88aeea5af0cd41ea528b8b7616f49454b0194b618fc3208b11256e4b445804a4f8e56293a5fdc63d0c822fea96aca4d160e036c4c94b01960229341f38a4896030fa41f88ae494b718fc3208a5b16024a661f48a4a94b718fc32083e107c6296a946c63f0c824a3452d929915e14b4e31d864104314b4630085ff1fc14b3e967827704d6318a967cc2304da3052636c789027e072a635d275259e31b463e825304d631aa967d275049e315c62c825904e231549668c1498db093c128826504ce31b49668c1a98d7093c93a8c6b18324b3602792cb8d560922964c101008a01aa963c5f30b560cec19e8ffe9eab3d5494d52a1a5423202962c63f0c820f0c20652c38c820ebc10c4a618c824b0c1f483e707c62982961c63f0c82296c1f28af0a58313cc54852bf8c7e190420752bd8c0217fc2dd863f0b7a19041ea837f081d4aee2ff85f310164a4295cc16b043129a61f883ed14d14ade31f864115e629341f78b10a56b10341be50998c461f5c84c52b3808e4a3a5c6c3eb17194ac60278f20a55f18f4320812901f108de1ad8236a55b18fc320840ca557011c11d52a98c7e18ec42052a7a526103a952c411254718ec320821aa543104c64a529f8eae4a7634e86c0a53701249474425884a4a1631f8641250a103a94cc3eb16014a5e31f8641151a2a6c1f78a3ea52b18f431f87730e8d4a4e1d18218a52318fc31d883ea51f1a8411c5285a50a1032597c63d0c7e190452d8b2f01b6268a946c64123752bd631e864114962bd406d899081eb029407a4ec780923b1a3a5c63d0c7e1bec3a5528b873e0e02944c1cf0c32078a943c1cb04314a1630085ff060e0f623a5c6b10e954a0e42c88b2a50308e4360927f921e229a93ec6b11e3949ee31e8641015e015407e5275a4ea325c63e826918b149e62138e88a4ef0cb46d95275a4ea321c1368c56a4eb09941398c62a4e70d2c2c58348a4e31a4492c88350e4949be779844d006a0aa2936c8e710b922fe1c488be89ef115428f84f689f3149427c4bd78b9e2f5a5e6cbcd178e147c5f04bc38a622f0a935c51b0a422f125e1c5250a6e2f0a5e6c5190a562f32934c73908ba142a933c62b0942151c38b844109c94436317910ca4cb121c3448035089d045e28e8116a4c7173c28f8646a4c3053c0568016a4bf173c326525d80aa))) (q (q (ReplayFast.packedGroup 6 0x4c3e03b823d053d4c36154916d26112e6e1888f0a96d72dac1f783eb17092dae5cd83f116d54c2e3d790c8a6130aa414f86ab1d0d431e23f90c6a60f05441ea53058d2208ba981c5af0b620df2980c7910fe14bfe22d807f092926b6331866b0f691c7638e920a86730ce41f783f113594bf60258090a5f7198c33587b2a5f30de41c0819d06354ae615092b905514bde16e89aea5eb16ac30752f38f264b0a978c68d0d1e165238ec6650cd61c728aec63922b94bbe22d8496a273146407840d181520342073c0e7227113f62d184fca5db1a5411752eb96720fbc57c52e98d1a1eca972c63d08ae3d02893d12705514b867528fe489df16bc2775127a24e024a407c495101e124a96fc457176d4b160278094a5871a543da52bd8a1e144c22b856ea57745b41534ec38c7e1fac76183d6a1933ffc2eb90c8a573013c12651e3a2a21ed418983d4a38f198c8f150538c3e471c829841aa55f002c00680f2a54f176c2a58fbea547414c20f52a18ffa450e2f29142a52f1c143fc52958ca63912949c6cb0da2402a945ce371bba0eec70e5287856e198c11852858c7e15cc31687df1cd549de33186670db949d60c98156a4e3065c02e4e319bee38042bd8d7093b335fc718857b1c75114622d805c80eb125c248868908a101ce29a85310a362762000c073000201d28aec1d322b949ae1a983490f260c72879c54f21e5495e3e687c7063137c630c91809bdb37c46f6524b8c3e471a848c6212121460e0c59182979b2f0c5e652418a4a49aa91ec6871141487e018923ca3f31bd493851bf866249da8c3c2bb237d459e20191669f5b073c7d64b078d262c1a8abc7d51f9944763529240a1bf02a492b50d78066487a84bc0af05613f461cf8fd0a0db1004836503f8b9a447249dc63f1275248e01389229faf1e5433586690e8a1e5c41246138b92184c86f4b2f8baa2cba78ac3471e2916362eb858c9f570c3c7eb4cd382ce334a7d2c7d507d23eaa64ac3bd1192231c7d2896319293ede44781f08a231444287845f23f12fee1838227044a2fea7a0c5731e81167676786390fae3ee40e9859d10a1141e30780b10a0d3ed63e6903e9e5b17042d886d50ee2125a736c199011e236a028c05108f2118a72fd0ad0bde3eda72ec1d90c821f94317860e99a7184c2e49156998b389c729832f1b5d32d63ce8fb4996317543128ff69953397470487531cbd3156147822c9243334c62a89211b1e099c66f4ca1a496376264ac1d318e30fbc4088c678b4a07ba631c3c90c1d308e3e68c2298c3177c2484c5599a6339c6cd82551b75312e1489082988b0a4493d4c2383321712610c1a10701307e0b3861d1f29305616182cd1ba23dec6974bfb86f208f411f8f391d620f525dbc0e7095214325d7c53521ad2cbe312858e960f162c22749478b9a251a3ffc6a50dee19b23fcc7f90bca1ffa580c7070ec52bd62f285ef20352b0e3bb883a957b0d4c34683490f261eca07ec0fd149f270495f80a91dee4b9a4e0cc8125d231da4dcc03b0d1e3cb24d9c9c1175e14bc5d4474b989632d42bd8ca0884b1cac5db433993720fac4d940fd8c0217fc3a5833907ba0f5c580928d073e4a2c07e842505d60ba461f863d0c7e1d1c3208bfb15ea2cbc1f78a4f1961109619c86010bfe1d2c1ee83d716024a341cf928b084a18042ff83dd07ae4a5c55e804f04921aac64a8ca904da317255ecc5d183e09ac64a4425867218042ff874b07ba0f5c94b8b01251a0e7c9458abd158608b43308249009e1092561c033084b32a460f8277192903f631e8641255e03e4174929701fa3c747b48661045a306a07ec63d0c82002c00680fc86730ce43a584250c7a19049678c4286734a545618b0709e60ce43958c150f0e329219cc3390c7e10b45884c15867210b45854b07867218f42168b0696d3036c5934ac38e96109465d4abd8d5609e43458e6c8e9710b43a54a6986760f523a5d2a9254604dc19c874b05da2af45348efd08163ddc37a92d1056a00441224abd85da2a3a534c74b0c0217fc12782f1026e04f45348ef907aa0cd419d92de94d3102c3bd8a688e9718fc31d86410846103420792c50e964a4c95e474b88464b14320863f081e103419c8efd188a0d2c9518137027a102c37a874b05e62a3c3bd8c1a8e971a3411f82ed0cda1e9c38f440ba5ca30ca19cc41125460ce460a874b1962308c20584110c7a16e431d85ab026204e40908ca5187e13cc5b48ac11842125c2488c550eee13845618531157931562058c23026204e42dc85ab182a0ce46528121187e1d2c65884f308222da4610849724f64b9a610c63d0c762b045598c210a563b7c55e84e125cd2da65b4927b24e9308631e85fd0c7617cc5608ab30a5614dc6108abd158613943bb8ca88e970ce460a8cc508221d2c97092bb067a4b9a611cc551845317e15a83d898ab0ce460a92a10816104405492849847308c19c8c152542102c208863b0b7a19042d592a50262048462a8017006e4a1a62ac5b90c7e16f4320805d047a103a611ccc50822180431d85bd0c820c3495c8156982f02a477b4c15881604dc9524b8d98ee0b0c65643398c760ce420892c2956b0c340ab43398672102c208813705e129a65348c5518c6098c60a4a6994d2305c12b8c2294d309541378c708e2b0ad41eb467d809e024219cc715156a) (ReplayFast.packedGroup 6 0xda4a2e5461803619c425e945f88da10c2a2ec27b0489516e0b38d02a8b307444a843e587ca0644a2bc1cf111d3ec62cc8fb0a8ab1bd47ac517da2fa0d32a29c6190c914c4e1bc86690f924c4aa28c1a306f9513e0b0894a83e30fa47e98ecf03e113ee4798ecf09f5513630b864aa89724547dd94498c2e503aa23c3931f3949d60ed9274a26b1f2489a523d8eda48f27a1c36f07863d0c7a282b8a43715cc90d4fa58c2e3e928fdc19b23f541460c59050a34b0e848d2544589461c02970c61725c24dcaa21c33d0f261eeaa09c617282531c60e98fd31d9e1f7463854418f3a2e52a1fc3e90e56205206dc0db165550f63588f88a87702bc95054398e764e029c7c3e515d9167e9c7891e83e7056436341f183e207cc2f7859ea4bf14e492f54378f061ddc2745435834a457a4afc95f11a120567678fd3102620542f78c66a36f1a543dd494d87d2234446b894d1fa63fd48db859ea8671f54a18c3871f8950be1658d0aa85b1bd438f542b9e2a4c7c40553919e264e441184b9b86262e6a6a6c7d50ff933ee67d810d1a9950a66088af5170d509e2bb857506314ff613f9026a303197c3d04bb588ba14325d5d181176a2eaa8c0c53727f91cfe29e873e95eb17440c383f10f8a460457a85e71d1d4e0631e84a10a8e4e043de540b875e502a96fc6ad0fa11b3e2a792de8d931b3c364542580720342364c6c90cd9508e25280b6a7bb4f743d3866d0f5a4f72a10c1bd054d507e76f869726ba113a8bed17d0691507629e864ca6574cac489541b9ca6378415f8e009f2f185c7cb50698e3241a293ac31124e9506603e8ea8a82f128428754158c2e4dcca09cea50ff92b8e1f08ae2a82315dc2ba831ca81f1f5ca06c7070ff9502e0478ea8a813017c0e5517f894245faa03c573226318f4250854724d244c2819c63d20655016221858e9d2b18f4250854724d23a5438b87112051500e21682a8a8033a7436b53ff91be24aa895c4a3056913ee06d912b0b4613ea9aac4a10a86451a944c0670235499e31e9269205144c69339354a05319b47589028893b127406d91309277128449d526388ba24e281cc62f207111c628f847124c52ed629b8bb4a2ab18648aa9288a7fb14945d350258b6e065c81253fb88ba17129fcd1b10db14fde0b0857ea7eb05848a053f39cd603529f8cfff0b2a175c7794bb58a3e2ed29f7cfc727db4f3c20c53eb82a24fa601e817e960f00fc58353e785b6106a9f2c2db140d4f8e444841aa7bf18bc9ef49119222229a869c58f21a63ffa9f0d15311ad4f7e38c8e96a7bb44049edce8510154f66469841ea7af153c24853d58bbe05cc02153bd8f9a15dc0a78151216e4ef29e9c1990f9a100c8a5863f0fca15cc31685d90b8a3ce435784630a06183a9e8c3af05494f3e469887f20d52b8e1f28ae2a79b222420c53cb8f5e3d7a9e4c79b1ebd4f1e3d29134a78b096c95953c39d9e3ee29e0c73d104941163d79044a61718b498553bf81d63ce29dec7cd0806452c1c190c107b54eee347868d1fed4ee601b817aa76f188c385939920861ff27c9c5491f254ed62b28496a7671e6c2c953b187d6406a9d7d18923554eb6333871ea757110c2734cb58c3632d29d4c559086e139a80dc61720354e9e3c28842a74b012c00b53a38bbe156424b53a188364e7e84681e6a73b007c111539b882220fa89bd13709cd4d3e9a789a08cbf197c4a253998c42031c0f352ad807202a495682b4965b2cb406d89a0a72f157c27453958602213e0a4884ea7271ec49c8c4410b294e3e46c841a91770b4c16c82db1311213e42788baa71b0b6420d538b87423ed29c4c0c103cd4e1e208883ca70b0b6c20f53838e0e1fe2950c05501e5010e21f8ec923e6484c021488f911e07ba476c7050c46030c29a81e71106221c476895d254113d628b84f4a70316cc307537f886e175c7a4807909214df617280db1f6d41de4b08f3920ed13f62f684fca6f73ce43075379888232c2238c471122d4dd63db86090bf245442209374a6ef18242fc8ffd086e45449bac68d09c94dce30b8648a6e313fc2e244b5896a1ff27b5c58f1ed63ffa2f5c411108512fe30f87fd0bd612fa9b7c2e1083d4db60b089faa1a31464868536b8ece452a9b4c73b26c54c460cb9310a6cf023c8d450178f9e405a9b2cec903954d8e3e6840322954d860cc83a903954d7e8a58f8d07ad4d760cc808f07523aa28e1c61f23854d6e253903ca6b30f5c37f84aca6af0b9420f53559d62183a829c3e120a5131685784c4a6a719843a24f5f8baa3d7a2a5c5db08ae152c248535187423c229a7c2e5167915462a880eaa69b1b543c44cb582c632d29a5c79b070a0d329a4c6850dad4d1e48e80471f154d1644f88b906094d0e3e58824a6831eac7ff484d909a229299fc4610d6d4cf62a78e9aa677023424b5339830e01a40d851598cc2456299bcda31c2a0c9c6be48cb91963f9299ac6b1054d4cce359824aa66346c436b532f83320e02996c04b01e54cae7e98814a653120423f82a91233010448c44498896112477980350d120aa2993c6630cce1b62992c341007a08ba991c48d0dbd4c8604682a6a63f00f47815249a4920d2a98ec0a501e54c6e33186650fe14c6678a8ef319614c5e122824700b21aca98ac5d51ebe434c5975313849201641be531188b63d028e2c6652389)) (q (ReplayFast.packedGroup 6 0x1c7aa92c04508da01bc8ee8654aa470c94a52552180923b4406e88631149547e377876b0e4107f60fe80ad2a3b51c407c485990b201aaa8dc4d5218d54664968654aa2f1a2489048ad814613cc45682acaa2b215403542398d3e098411c55138276135406953338b8a0db499955118d3a1b044948f19123901b602280210cf611ac25b810900d9543e0518045108954362ec8ff6aa171e1c421550981b6295aa83c90f0d813d1e0158f468cbb052432e41bb808e1a7c131823a812318ac90a404d809a06ec048528184ae1a7c0249280aa0b024ca81c0110199540634f8239809208e2813c285204d3dfe0528f7e98ab00cc62a5163806a458aa7fc0c713a553f625c810f138d25ae06380c112d553ee06080c713a953e63358724a9ef0e4c8d153e3839e18649f154f59dbe164a31ac635039553ce30c81d124530304914864aa9e3015407b521580824852880c21d0436065487c494b8c3a05841f0894aa11743742e24c7b874e1f341c04c7987d231c48454c6998f631e41ac8c688fc31f8488054d98c32030416c94d8a9df05842be54ed87d241fa995d32b1f910626022818903593a3e0c381cf07d23a3a857d0af0ff953ae9cc85ef23854fde30e93f692b324042f78958a0cb057c1c9906503c2220443f901511a606ac089841ea0cb0444087849d883e41940d54117818612744338116a9d305dc02154e78c3a05840f1506fa0de0782a72c62d0c1d3e960e78fa4a9c7410c49254e19d9e4582a6fc87d10fe3f4c48a88110b321922a6ec1cf07d2079c43e8ecf1fa645842d290daa9b702140e554d9a466192aa04c41f02360e14a0454d7859633ca9d4c089039521b643688d6a6ff535c30585fb0ab23e3c9d490f1029e519c064937f2099535e30585fb0ab210ec06584e6a54f20a49538746a7f31a2c9fc545f86763fca93fc67528bd1afe0ec87eb080a0f5a11cc23924fe1afa9a1c24725b24d0aa6ac62b086e1392a69d47f20e9534676e86f501ae0ada7eccfd91f915106a208ba0955b15d418d49c385ca267a4c0c2d3152922ee45d89c3155a0b744c049c385aa0b5c4e154cf9c0e297a9e0c0b101ed381e542879d14f93816335831c95c72b8c52483df1495380e7018e070e9e3812473d00b278101b6473885d00d9308e31f8c229b230b146c853ad8cc24eb29ced2fb21d92f065e08bb90f3a2d42340c681273953366058b630f3a2ffa526caf3149a0fac57254cb833206542045025832640928e0c78705ed178e0c5918302be21dc43c890710fe17a42f181e4a30f461c73d8e430e9e39128c3ce471c9a1d6c7284d939b2647048c38dc69b2736646d782bf1b2542d685a8d7c86530ca4192832f1b410ca66d183291c2953268df90b5a16a38a2a63c29120391cd639a9146a98b0e1c7d053c3839e42b4842859b278621f2842c61d210913ee29484faa59f07ec96754c3918624ba9ffd3ff0d8506e60e381b90b890ec61d89316a81b188ca0654c1850a4b2a64ac7dd03a60fbc64a518b82be462aa5fc7d71d1952f61c38418a2a74f8420d47a38b32454a32fc3930cbe1e8aa5dc7d51f8943ae875866ca9731514a0b54b5a71652d29f7c7c507ce4fba9b7c7dd1f8941263119048a1ff0e449b748cb8fae232a4a6c8d1129a22247e9859921fd3f161c68fc4a2f345e4412481587d220548454e798b6e16a473c54b78e2e19b2238c5cf08aa11c231acec921a503c628c80f10c6a244aa5ad4650f9a49f41c154b38fd61f341eb8f091e7152c697885951ffe13842eb9120a95f1aac78e40b789561c0430680b6a95b1a2422744b7896e11ac21854ab8ea213cc29f43b186d60ec27aac1990bbe405a79fc6ab0f0a1b623bdc77b1e7d387e7aa8222932f042c2798996864f0c9c6b08db306563682193c3271af60ca46c3432786660c9c70f54a98022003404854a7829205a2a52c78d06053dd634083331ee922b606f88631159528e33b82228cbb0d6432e54a18342519430681fe835f0e340d750378ba640da03ec5df1e92005c03e8490a93f012c8f6449d91e63b3c0e7849ca1e3022c2ef862b086e3e3c2ac93d5092205b47a480c921e152762538512a937004c00a80f693971d8423789caa933053c0ef50e3839e438c325549790fe245432554958a660314955c615246748cc08c4fa79f4e3d7a32ecf19116e4aac32e8302a92719d42368001292349b4218548f9d4e42c2a46c03329171a2c11754898aee15cc0bf5487808a006c080806ea90b19d448e843111be227aa17c0af057138b6716942e88e7166c2d18472a907483c92e819f03fd41562ec90548087175c021548187ea51fc18383d106f20d241a5823f047a41343d887a9055e19b2a3fc3f517f508de12c8236a8fb1bf415b547b9c3e36cc1908e28a8f3389c1ac8e1c92bf1f541f481cf111e106c2d2895ea8ef186ca2753c98c4621fc7dd90b127923f92a3ac87d12a642c484793c982b24f22a39c6f50de20f5aa38c50b0a1e117c0794f6f9ede3b4aa37c34325d951b66cb8da504ba362a716d46d1c5a0b1c69d546d859a0b24690542f9b5e50bc716546b8d66457aa34c4111ce90d8e3e28362a27b1bf415946158c2a14cc32546358c6a185489e5467829e05e2944c539251151963e68824a8c73f2448f88d9122a21fc48988c50c321f741f181d1077e106c15e81e6a8bb) (q (ReplayFast.packedGroup 6 0xcf4ac7c3d5244d310615e8c750df6563476a82cb2b1e56446204cb78aea1a94345866c988316d41c285b704660e0462082db08262bac3b38cb6ab230d6c64d4c418b6a0e142db82330702096418f857515460e6c11388c10cda3c6434d82371da23102ac7c385069a31bc91383071ef156361638c5aab171bbc34688050e3d56261508a96ab07194c4214f2f8d3a19cc1398f2e98cb1c0c3778c64aac709f47c1553984b20d6479a4c658aea1ac4124866d044e0d3c3468c64a9e31e1417c546d9e324f129f4c5730b6616a424a849709aa24629d2c5730aee4fa2996c4651ddd4c6633b82570d3e1b0298ac29b0dbd4bd635586d88cab11bc32a516b8d4a45aa967c68909214a86236946ca2d715d4342916aa4d31dac87ec6ef0e893d9e022810700dd365614192cc8897180c2b985f5226e112a68dc0490469343601785771a0f02949d24c638ae615dc9dc4911989206a460e453f8b524bd21e9c43107a614fa410c6a125361a66488872c895313cc94d88a510c6037a207cdfd1a420b146e343d987b20b1c16582bd1b290f661ec8d0d0576346a1ecc2bf0592341a1b8c7b72836277416c8bc083fb07ec09692cf08464abc631821504361774327865309522084206840f03320bdc1788f7f0efe1dcc41983a9217e0dc40fe87b725f60c1c7ac83d903964cb414180b12a720dfa1eccf15245d0dc67bf812d0436085498a81bd06e24c6495080af245d0dc698c82a483fb0bc43b9877f033212a49578f7f03fa16fc1b890fd0a163d64304860b07b107f69578f6724d244dc0fe8eb108960f1c34c827906fd3d8685a8ade9043108c09681fb0436194c32782150bba4b3c4108f6729e112a62ef8bc51ec212a27b3c63d0c063d9a0fec50b03fa5582a78c12d104607f4967881d2ac2208c09681fb0ca6142c30194f09f7f19843318742978f14e429e8bc68953451c7df84a926592f162ef808f1f7d27265e285350a6227225e2c9c70a7a2f12a7ec46b29f9558631e85b30a0a183aaa4c0af01e5318e3c28c62a16b42d48df8d61065e361aa78d4f1095203caa78c05300ae1944a78552b8d0e1ee2a78c63d10421712631c423025a0bda1e5c3cb18c5504e0a8817a8c9b504c326516583b24592a77c2dd2b05524e2368432a90b0294092850129e125361f4894c949b2b8c52649cb8226272aa36c0212909507e0109492a1c7186487152c980364b22870c5c921c150163118d4ca7ef02bcab14c7b833231ea9eec5cd29dd12de33d84b6886b1a0c21a468184d61a023b2c6ef0ec91cd62e693f6894f129c39a4f478cfe3d1a89ac7ed22694f1e0199560a77b3c743338f58a6bf1fac9af53918c5e4f72994c14d27792fee1d08bfaa5570104a0f517b8c564e42224d32908913b0e0ee8ec28c37186c8bd5201811a480289ac7c9278d10d601684349d230a840e182a29b7b14cc9554dbb839e4e226dbc1911f21363e017914c9b171fb489a41c788560ec40e383b699d700f41a0822899cf2d645b18535134d338e315940499bf1d445754cdd99c63374748827304e2337a66ecce319ba36dc13a8dbc99c7339c671825b04ba33aa671cce719c6098c6f74ce784b2098412f8ce69b133624aa4946d04b209846cd4d899b1254ac132826d1b7536266c58d8904e6363aaa4c25104ae5522682c51913b5340611582290cc6003415b4cff9a0234141928cfeab0f075c15850bb8cca42ea0f1c61d017e05940f153a9875e4ea2ac2c7d5276d560e0608118ab032cbc1a28cb0aaff3fdc1a3858eaafb0cec19e8594aaf705e42ca50e182c24382abcc307073e45f28cfc41f233e235289cc08b1d513356139826d19a913d62e784f511e644e2abbc38d233955d60b081aea01b403448a55738af63612ab8c2dd1a4155b60ac879b2ad955be14a9324aad70564ab55189a312429aab6c6232162221c4ae8fe4aad718b42c754a1965e3c54658547b880e528289cc91322710ca6194947aaad30b143fe4cb58b9a32d2aa0c5d90b1d52362ec9540a24b0a5ca4647318b9642b2397c1cf224a458232dc72f0cb61cc2ab3c62d1fed559609c80d28d030cbc34051459f92057c8a254438d2a510aab1c1fb26595586149946ea9e714f4a79555f9fa651d2aaec15f15bd556e9b9859921b5343e6878d1f04a63422aacc8391675115622a8b2aaaaf20dc59e48538d42214aaaad1af056a19ac18c55539fea3f228cdc29f23360aa2aa8c24d1d89465e0c59196aa9f3f4c43f906b1f99553639480d92971105603385d3071a1052aa5c15f093910ee24b849308763d22aa4c2531bdd1f863d387e0a3034fdca77867f2301551e30584e4aa8b1f24189837caa6b54d430a554381861854753cea703c155060ba8592a0fb0fe483e553f8c92166c7dc553d81b2412a08bc51d022d54ee3cd9054a00f00dc803817aa0f70e4c0b1907aa03f174c80f55398b7e142aa35d2131e25416630e90589e473c8ca355537871a3eba7c8c1cf22823e440f755359d4e424247bc8f707b554ce7f681ac9d0322f474051738c820fdc0ec860f22e60f5a625cc4b069554c61c6818b2a5f429c7f69034a4ff008493f532185d24c82a96c089043554ae6de82691b6d54a62ac84eaa5b30da496c51838ba2460aa03c62b280d549e91892150451513e30e944e9fc70f7c7f145e388aa178a3b2c6850eca) (ReplayFast.packedGroup 6 0x48e43ef87d30c4606043fd895b110a0dc41dec7b7103a38ea1b8c6230fce1f7c3f586050bf2176499681591db2079485881cf16da29b46118407208d06063f387df0fd617e4198832503022e545b6932d0f9a2074a924181a1620604a5f42df870a06fc20c932d11a2234c5ca88c510fe3eec0e883bd0c46420484741c787ba3f8c3e6871d034218340ff81c705be1fac3f3837113fe3b641c1837d04f60a043f587e9285e1044416821d15ef04848de49ff86e20f747f1871d034218340ff81c705be10443f387df0bf227fc7b585ad0baa0874097812d2526206c88b878925e2402a4ffc3711fc61c7416f8f2b0fbe1edc0d083dd0c1a07fc20887e90fd620b410e942f025a04844ff8a519bc234fc15e8e0093ff1e7459843719fc61c740d081c705be0f74208860d0c1218142fc89ff145e206c32986511d420dc43e687e70fd617e476c817d07060df435a828920164eec8c343718fd61fa47f1871d03420f7430681ff038e10443ef8a2f0ca250bc3e686090c0a17e475082090fce3dac3db8a511d260054007949b08ba402c1b8841105ed29461c18e1506f928be3ef884293ff0f747f187cd0e3a06840e382df0fbe1fac20887e70c0a17e431f88430ca228bc76c817d07060df4359900b277609ec4ff4a2f9ed61edc51a94cd02be361a4ffc7cd07ba1fa43f5838306fa0a04517471d85be1f7c3f584110fce1fa410c8215105a194c4ff92c326ea1c745178137056648ba517c2b31b2527fe20882df04321944329882d10360f747f181c70f9a1f7c3f587e70fd2182430285f90c7e27fc7af920524063fdc00a814d07060df4359828104f6402c15c868f1b2527fe208821502fa27fc7148d871c9239545178e010eb2057c51a4a2f9caa3924096829b1abe143c72784f30eaa2ca24ffce0707c251020e3c2df1fc61f3479587df0fd61f9c0e385790f3a05f420883b70f6e38a2117c5d51ed5071e16f87eb0fce071c0f583e114a21fac4ff84110fd60edc50b83931af9071e3f387eb145e071c1178a519db2104416f82191fc61f341ee87df0fd61f9c3f485f902fa17540be8411076e0df40ce92030f3630541c8839313f108be20882df045e27b20e3c2df1fc60f74208860d0342071c0ff422f87260edc6be41c78fce1fac30281c71db208ba0e3c7cd0c7e071a517c2df1fc61f341ee87eb08221f9c3f4860d0c0a18fc0ac815f13da06840ff8a2f043a50bc096812121b608a48de422f8f9a1f9c3ef87eb076e4be41be8f1d045e3a4a517c2df0fbe1f9c2fc86511ed628ba16fcfe30f9a0f7479587df0fd61f9c3e985f92a4a2bdcac6932d0f6e361c71483850752059c5288623040226643fd8ac705be4a8a714cd8707ba4be485a8e290722104c700827902ce2b1aac6c79d0fd61f9c1ee87cd2a4a1f7c2fc932d16612bde3f587e707ba3f8c3e695250fbe17e41f0932d28820f843f587e707ba3f8c3e695250fbe17e499687b71b0e059c57b552583323b640df837ca65b17647b55235a46a386a96cc0a91c59305671487b525861a346d18c151c4d3f8e3f587e7062e0f7496c8fe315d927fe0af89fea3ff01548ff4af78fd62bda96cc7eb15f93e6e31187d30bf221fc7dd81e51f361fea91cc81d1c41436e007831b038f0df40e383829e571f7c5a0422f8cc2003c117915921690dc606691bd0d220dc420743b187520ec273cc8d30835385613d8326998723144684cc1834207fa556c577155932fe1f48c6798ce436a17fc38705fe38523d1c7dd07c610647e387a311ad325e1d181ca98cb31943a9875f198131966618759197d2a6e54d83f1147d31062ba857318c9242e1a9880515792396472958c909b012442648e598820af463a82d1017216cc2da890b11ca2ac46578ca72b221d5c35b945504fa09ec6498c3d1cf224440818969192e281a472c90b11ca310415e8c750b6616d45588edf189232bc65386912b22327c0118757045a1adc01993bd183a30f4086952498cb20143d9490b92162ac61658caa9217239415e8c750172180c2ba85f50dea564462b890b0d961b243bc8edf09ce307464f8ca308d612e4558492386b22baa485c2bd18ea4964257918f2b221aac62b88e5188215cc4028c6f183a31246578cb3021a006c9e28047113e229446f885b1e564cb2472c24f25b2096c472923918ca4b62472d2d904a2316c96c825d04b2310405c8c49192632ac6578ca7066a0d0c37286a12b26323c6598c9f0f1a19e42bd890b11ca248a91cd23918394b6663792d92b2a1aac62d8269194d565696c824f1f06316c1338c1ca5b34b64ab18c1d2b2a0af463a92d92b223124127827104ea008c05c8cab1966324c6538335295e564c6478c3d193e052404f80450af6211446e8922ab2b0d0c60e82711925564e30185730bea2464777847f09d556462ba86f52b1f1a4433652d98d564b6413a8ca6a5b33074330824f252132de12e8ec698833104ac64c6584a2316a620c2bd18ea1bec65b8c41066a319496c8c8f1892329c63781490046097434f8ed5187a027c024884d1da14cb6037932d193d4b6613d92d898cb310419a82bd18ea181c302958e9883324c15e8c750df60e14ac6821f05963b5465b8c41244e0ad41e18011013a31246558c3d194e323c632802304e605246378049109a3b1a620c2bd18ea563430386051882))))) (q (q (q (ReplayFast.packedGroup 6 0x15cca724dcf931a28f253dc52514f5372e2ec8d7895b74514a4c48f1a6da2b6a1ecc3d911e135e6316900f28d6559a6b7c62d0b2935b615e8d6d1af20c946b74d678332359c0e54d6b806609f41144d678b5e0df26b2cd651ace374c1958dca9acb35946b583231b9d359619883251ac942cea358ff69b230fbca274d1782aa077a478c8f11a2e0b346c84d179a120b0c68b4f53801e05547a941d38fba074c1f790b3224546568d886dca3171acc8d88d88a2cb005400780cc808718b4021515b98e221f28a2c00d243944fe04682169e0f198c3328f06a25b1a5478b511f8b6e16d41be510f84fe4072782c03304510c5618b83150cd63c1287bd20d055143d61688113020e33ea86dc66121e940b61a192309fbb0fe436c88a10f96452a7b1c68b0db131ee1fe8c7a9cdf14f49198e6e95372a6c1bc4e3b9fd64d8c1838a9b8d622a6a326c7d70c9938663f3878f104937be3598f829b4b07641eb4d7f87a2473c1eb4a9b848e09243e69450865f38846d38a9b065e0cb471d8f631afd2a6e7108da706423862545ca9b1515366e0cb9418997f32fc13582711b3532fe6f782671b49257e311895f197e53744458fbb0596501265fc1cf197d2a365468a3e9987185c9258531227d2b1e1ef902d198652f2546ca8d15922a2c30b83eb03a606447c8912d1fba05644458ecf158e21fc7dd891303ce185c3eb908f0c9251343fe879b0b8e12ec8008abe9f2b0fac73e888b118e52fc17e8fbb0c463e540ac8fa126963f9286cd4c515bd42be3838b20a15b14d438284c2a143002c90682e9044a466a828d06b0ff941267fe8f8f0f3605645ff503f922a05649154dc9922a18526cec7eb07b5260616d898091e30f646ce8dc905823492260c0c3110a23c426090909fc73f4c7fa955a96ff2e045bf86191f87428473b4f9b970239dc5bf4f9982fa504c1a54f2b856a45d415981dd0c1d39267248aae9d2739ac7c04e5585663b0c15a4e49872e0e2c50a4e078c5a4d0263ec3af29b531460e983e127992ffe31190d897fb10148b24bf5867a4bb233dc67b004e10c25f2c0af01ed2abe4fc8aaf071a2a8a5e8c77310492efe3488c5509a62efa44ec06b113a4aca5e0c31f02fd2efe7778edf0522125a5dccc51097631325d8c2c118b52e563308c7c9717098c00d934696bf137c88f4b5b8c5640ca589c68b05221b624cac995164214dc58949958a5614cc4ca4b578c5e139a5a9c047123a11bc00e8f8a95f71864a4b81e0898717b42f790af09852bce3d88ffe90332ff42e485cd146111ce56f8819030220c4795847323162cd240cc81914112b563838aea94fb0cc46c24a2d8baa480a510d2cf0dbd28668a6800b23d9269643e859b29c123a6005910e89eb28c45108a2d09ea289a40cc181105e206240ec5490a15206679584730302207410681d10fbe206428a89a5143223a453e85370a6214f44cc89cd26ee275253eca19134a080c3f387df0fd617e453e8a83265a3f0c76c81bf1f322baa50cc8311802269440c820d0bf220c410187e70fbe286499687b722b6266429a853b0a522f945e88af317e9269640c820d10622b545af89a50a6a14ec2948b5716a62d6c579c81b26a92b565b1853d134d29f60e88b6311d22ffa50cc7e70fd63b640df8f9914fe3f0c5c048199062080c3f387df1032286456f87eb0fce3f0c53e87df0bf24cb43db915b166129f631181592a4a42c443f89150c962e0250cc6230bf228640ac90b110fe24543258a7e94334cb43db8a5f1c0e361c0b38a7c91d31724856461b847e0e02258c00d21ed08be0cc8f23070506067958473030208bc5a8881d10321f9c3f487df0fd618142fc863f096220b410285dd177e28640cc88e9110e257430d908f24962ee43cd8bb1265a4de476c8afa91d30744858908502b24cb45dc44b183a2188c3e985f915aa4cb42ec81591f36079448a887d110e25743fe908f0f362ef43199373289a165c2e78851175a12c47fe8bb0845f3cac239818117162bcc5c5881d10323cac23981d103021f9c3f487df0c0a17e431f882d11d2286c5df893d1102221c480895d207e423c9258bb90f362ec4117920524063ff49bc814d175a19b42e986b320a20e0c5b84b8b83022d4257dc66d0d660e0a579cbbd2316286a56acbc116a22ee4a2c85c9177928665378fc316e123a62e385d5215a28640be815f13fd11ce3f5818115e620bc23987eb15f519160c5919488e706043f58b8b0fd62b5479584730fd620c45cc44738c461f7c3f5860d0c121f4c2fc8645142e057c7e49145122a245c48f879b288221fc7dd88e9202a21bc8a081e10ffa460c53680b90e061c145b683ff03422e4c10381ff1ffa13ac4db80d9171e145480f928900ce1d7423946458fce1f7c3f585f904062e5431187d30ff61ff43cd94410e0a29b42ec8b93039e3e6c7fe89150c8a2e3a5cac95b110a29b46699141172a05649964e2983a64ec21d8c3b10705385634486871fed30561f58b869653244ca2949ff8f6e2f046c3498d8c324882427c00f01291c762e8838d077b0f7c92d4371871a3f620c0c18115bd0b7e0a48023109e52920e3c98d05ca2b720c0c1c71e561f7c0c085790f3a0ef20c0c7eb1e56071c0c082df0832234c43f8a0920922bf216fc181072628220c0c1c71e561f7c3f587e70fa617e416f9239070e) (ReplayFast.packedGroup 6 0x1f2c10e812f1442049c762829f201e12427cdc1d9080a104403a81810d4a3e6c825821d01da3ad41eb4f9b8d4a0764202841100ea06042bc83b3290607547cd8eb501da43e42d885c11f2647dc892868b12324f5c36b51f78d4a3ad407690f923ee44747de51f781da0a7c04091b3827e47ea7cdc075082210140ec818107ad03a6853952f10fe062c48a8f9a80eb104403a82d101d21f9c2cf90fd83f62ad6096821c81d301d41688411156a167c20381a119821b7c17c80e901da47dc8014cc185360a143f4459f8db2167c610c3df15d92ad63528411080a0874096814321f2170435f8eb5176e3b4a03ac41100ea08723f4c7cd080e30822cfc59f2b491b665b68a172aee2e620eac411043901d6208807503aa1a2c45086d90fce1f2c8028a2f07ba1044724959883ab01d436f81d501da400c30587e9080e33023f4c0750fd11f9e3e68407145d075603a81d501d228843f390971b25288680285af0b7e1f2c093812f1441075603a81d528f61fa62088e49076a26046f541fbab4640120eac07501d31a9490888a080eb43f420880750d0a1fa407480e5156a089400b857703aa18fc42188091e1e40f40fd8a2e956b43f43f3c0e51dee104442187e70fbe444a3f4d0fd0fd22ad2517ca2f10492ad603a868521fa2ad437a903d200a0aca55ad0fd28f61f9e35f95a7237901d603a87e701d2039450f8225212e38bc86e8017080a07645348ab4943f048471647e780ea43f43f387e984fe089462b8a1e8fcf104442190fd0fce10141bb47e78fbe45e40ec958680eb43f431f85791b260a54113827f044a315c50f80e901ca437400b857700ea1fa43f3900b22da46ca03ac57903f620942d785bf0f9640f40978ec5288a01d250fd47b0822210c3ef95ab07ba1014ad2891f11b24f9c50f8a34ab5720942e185bf00ba250aad3c0b92b4d43f687e80ed0d4a56ac9a486851d3a44a2ad5c6a521fa03b4ad595ad9f7a364aacccfdb2b3156ae113822518ae1b5cad4c54f1d3a1b3c06a8144ab4f568443f89152b4b15e440c861d0c925662ad0c61d2b41566651895991701568e20285c321f156860f0953f02c2285a87ec6a521fa206c40f88230822210c35287451d6a198c33586d7011a364c14a827f044a308435f863f0af2103c0908e8902f60c741a688072b42005c4a185b71cd556860cf8450ab37132426c860ea2bf004c0c9915e9f7b3e3471648f18af223c24d2cfbd26e525460e79085134a25429a7c6692b350b861708a3e838f4d3c72f81c6a2bb065431f915d0701567e1358d98ab3b37ac6fa835b1b7145768ae911328f618148ccc6b31e39457620381950d6249f412481ff00b6181c611505382b24662821c14109d1127e30e857120a6127c8ae4b97a0861fe250fcaeb03160e34a97919d172d147e28f8a1eab3719ac3a2559983160e34a978af89f2703b47c9505182c2173430e81af10f221fc7dd905087830bf416283c08a0f18c428348f182ce23c2abbc18b2aed21ee1c6887b035d565e0338523023521b61cb8065083e21b408a55958aaa1242ac6c1cf07c24e82ab3c0e900b954fe0e881e6a2d310148804d738ca635ca510ca210db1424e9aa845722d21cf216fc8c705bd367686087451b3a128c3779092aa4b1f241be54eb8c8620ea8add15b23554af60e793b68ad74af42b554e58c12182c1ea54e19f7621fca7554dd861247c2a6dc1d1273152fe71382c91b4552de3aa8dfaa827109ca0954b58c4650348219388a94b410ca06541da2ee5072a4bc1110c95522e0098248a34f18648d3545181820b649d0465f8cbe469aa26c5f90c12139aa20c87d10fe3b3c48a953ea85f07449c4541992262454462887f05bf3eec16f437b87c60deaa09c42d1be94f8620387cd1e1206540ff89430c0e02140b8913318454d3638894b6a45314f4914523f80aa48fa9a2c5572699112e18387eb296911163e693630ece3f7c9cb8439088a1784788844b0b894b5e48a9452a1273ce406584eaa10310b46b8502f8192424a740c2a725ae0a8a4aad3890bde503220bc3e7071a174420b47d98fb2096c9a292b28bcb0f9c2e884190bca3f1227cc72b09f1204e06081e0882f105c20e85e58bca4f823e1c38707be496c817859b0b323a044684679811e0aa232fc2e50b3d0b7e0e894bf0c46423c85891ab21020b7a1bdc7d50c2e17444aa937306f6244c48a891f0f821f0c7e98fbb11b2204c6a684190cf21b9432f44179f9a0e3420b54059c9636b41668d38a15f1c2c85743779e9638b21bac37506ee3c8a9e0c6272065498e02b85b30c1e55849e047398e72498a982cd8919ba00cc98253cd8072522a9d8c0eb09424b3a9bbce01057637829a5c5d9268f15cc8f993f2a497492c6d553418f1e1f4297cd2d3075647ba975c25d1d8f3c3476352cf8016004406a51df808e1a7c8ef4d1f99fa33240d48d1e9e7b3cf417352a3857a376a944c46d1715492e6ec82bb1bf148e614a927a96d737ac69782cb1c4d29ae1868f3294cb2dac5328a6b07da2a02891c0a9224548ce2858ed522ea1432915ce8b045948863418e1ea43b368c6e882bb1bd548366da82bb1b7122b637588aca3db4bac5294c779bd635c41918de49867320463b82bd1865103e20791ed241a0af469d520d9bba47b616582bf1a31473e00a800f01a9448e01780d49ba7)) (q (ReplayFast.packedGroup 6 0xf9452b46d98f4e3eaa072c0e50bc7187459a85c90c92244c767850795da39f452b444594da2a143eb953f069f0b2c3fe42e193862cea072c0e500ea187459a85c9069e071c2e4861d00ea0b848a943bd85a62a5a1a7c201080a1fac0ec94830336192448f88d90822107c1c28b41104e0bdcace8aec85f3198436892b881cb03940e3807505c24f5c20d42e18402066a0e3cc2115f906be5c083df1731039603a820101ca10140cd899f032a43e406c8b35292a536459185270a722cac49d8b1883370b644cf418182e231f2072c7f30bd501d650480e500ea15e40b0819b02fa06041a787cd034220a43db882d1892361c10486510ca653344ee8d810a7614a48328b55216e2d720c0c19b0b9a01d44148181035e397c56f41af8b9a2d9454281cf20f63fb4842418181ca15e40cd807510521edc6c5882d082206040be81610b9a1f3431f81a10412412c0ec864f0ca2194c0e392630b8a311c6268c5305f253344ee90650a7614a46738b5521262d720cdc19b05c206bc03a42e1877a0b841a7ca5712962bf2170cb3b01ca0c1c1de82e1070a100c71d861d00ea0584222888112021cd43cd8feb26c61fcc28385e3069e089c13f82791aea35cc3ad8f3b1aed178e1de80e505c2141c1c28fb5033a060c1838403208e4c0c9b1872902c2173430e857902f600fc0189167039a07944408883202a24044a081ad27ba2c0428a846b09222c62283c41328ee295a170c1610a0e060c0c3938b15060b8420f88d310fe3eec835940c8a0f058430e903510f221fc222c1e5039a459a1dec075035e03940fd861d15fa429c443895d281e2cea0fdc40703f506be4148b4081cb2824072819b905a01d2072c07510520392074c6270a8a42fa072cb4115da05842e6838d1f5e06bc82888790fea3eeca068b3a80eb2824072816100ea10440748181033615e40be8819104e1edc1de91130ee21d9c3b68827034218fc0ec904b1b1608740938121088a141c2d485b3189e309c6268c13092e11bc5dc8bc88337066c504444b8ee643f2074c0e50896101420380e8889728242bc8819033607ec1dec61d166a192448a887f214e2bf20fdc1a10896412a0cdc1610af2206430e8b350c92245c80a81af15d901d603a80e59412295c7d18b3480eb10442bc81fb00ea066c1de82f7080e1f34072812d0db1066e208819b05e601d20cdc3bd082208740cd812d00e9066e0fd81a1080e0e8420887e700ea066c0ff821d026e07340eb87490c3a15e4917890b02b246348924075882207ec3f381a1080e1f342bc8075077a178c36c927d07060cd43f446d98fce068420387cd1d1207fc2fd860d03ae210c3f086d9066a0d0c1c1880b0d621bbcac746d98fc2068420387cd0fd20df43588ecb0492202c00586ef0d223c2a2f1c41101ca08721dec19b26d903960d0822507420df47848309077a039400b43bd8342250a03ac411043a10440fd87e7033601d478d8af680eb01d40fd81a1080e1f340ff81cd077a178c1c187e9066e26046b881611411178e0cd81fb0f9a10443f381d70e92182c3038075034215e431f86b10492016c2e285e120061d1427ac6ef1b2501d6208821d03f6068420387cd033601d427a80e526da0e841be94dd055113d60fd81a1080e01d474481ff039a075c8f882a907420ef68fb887f224907ee0cd80e98db203a4504857902c20e345bf40e98af220640748a31077a28520cdc41103362ad4208819b21fa54bc20884050336210c35f80750e521bec0fd8385076a0a6427a821c8b3f187481a88ff27b913d61688f59056a45d487c800d0b62060c2db85c1028647ec72e8497233e13d20fdc411043a10440cd88430d7e1bec394840503b21faca418bfd061e01d409e81fb14d20bcc7ac9175044e43e439e85b10b6e17040a18e5d092e13d40b08d7d071a2e045e68d8083f704f4152812d0822392487c8183141205844a78b34833740c40cd41d5a1820f5a0cdc1d9080a1fac03a8579103210440cd83b3290607542cf8a2f03f616bc2df87bf01da04bc0938bf9092e0a9c66e8abb158a27e454e85e31545167e0cd807503aa15e435f840508220ecc0ec87eb2906167ca3488431442486420281d90fd6520c2cf8bfd1d96202c3178f9a94431bec20883b30b3e0a9c0198a2126a608c20cdc1d9080a1fac03a84112906066c7de8a9b03f6087409382a719ba39244fc8ac9249a2a8a7dec3b505263a0254dc411043a104403a86bf0df6066c2028843153639247de866124553ef675a80ed21f217047c992591f37437c5b54a9b97fa0c3c394840503b21faca41857910323a04112822700be0234098813f024e113c8ba90f916ae060c39e84f502c206b480a89171f35066e20281d90fd6104403a94830b3e0ed4740819b03aa049c0fd419b80ea10140ec87eb0822520c2cf83b51d021afc0ea80772042066c4218579011a02045108eb523e2198405480b5027e113c5ab8b951f79288607691b321f1167e6c4958880eb104403a818114420b44abb859f080e444c66086a5076e42ec54d87e929160c6aabbca21082255dc55acab5209555de51080752a5f0b44a34841f27af235c7fa8f9a944301d4510936da24a21fc8fb81d115f947de30e908526da0792892c9151f3739dc59a4a21882201d40c0840503b23e6c3f38a2f03f60ecca4185af0b7e) (ReplayFast.packedGroup 6 0x21ee1e891d307ad21ae79c8eaa902f531457444b58fae074430c8633096a1062408d1411f2221fc2cd92d68ff7057c8a047d9871a3e823e0c41715d51e86a4d8e888e5f1cbc505479f8c463f021b0c3e706c2106a3c5c3df158e4f3ca5e46158c2a550ca9a85f1122a05642f7842f1f764ecc3fd45f181861854a9a89150bda233c73845a59f0e3aaa2ccceb121d5105e06190ad11d90d8e1f186190fba537c7f7436191a2553c46941858faa18641f1941929be556c16f896282b73f2448b901512263f4c45e85d10f8a0f9c1c6818b082e06141b18fcd26560d840d8815b0fb1165e9f68fc7083216942cc90668177057c05d44b5a4b6234c46c859710fe3eec2f884b523551cd647a864a897f21fc4678fbb097d1cbe4c68ae0897f4a5c3cd8705097e1ff22f1d00f19b112fe25f906b085e3a7a2eec2d329c24f6221ec43d0b25078e7c7956d1ff902fe0f1815f017d078e0c28b6f131a2d2a0c2c38d23b105961ef887a817f2d3c38e8b4a80c33c3c38f4009902e178c0f1872f00c202fc0b28a09001220cc59d406180c2205c0c285dd0e5e2d0440b87d5196a2822397c06115bd1bb652f839313e1018640b80610bc70fa40e780bf0c3a51422eec20502c9172e1f383e316d915860ac81e080c301840f1cac502c9018618f80611412205c1f481cf017e18740b08905030e4724a3b872f1116223443f86c5202a078c9ee901f0cfe10c447189490f421e2c3e08e8e893b204c846938c80c32824030881700ea02fc07f819b0836234c43f90a71b3e568203ac3e315f9018618f807500c22bb48368a5680eb295c18f806115da01d4200904b01b2282418380bf01fe066c0b080bf093a05940b0861d152e0e84060904703c22204441890110d64f7408c811508d6017c2b08b1880eb01d49c3449f8b6243e20c7c0891301061652f8a851206127a030c81700c2282205fc0bf133e083c0b240bf902e02fc1f4944f141102fe4cf81650412295a030d4bb017d00261c985cd02ce187417293572a96255c469806700c2061443f86c503c21cd49ee879f001105960c785cb02ca177457e4165966a172c0b2818f12a22d322eec7dd07c6059c30e8fef10fa2314746887f11a63f4c40884190b320c94a2c45cb82ca063c03a861d180e2d9c3768ba28b3b18bc9c0418f82ca2cd40c7859d15bd063e59a8e77122a21fc0b2818f04022b7c4cf857d82ce204a0f8c0c113d1063e59a88171cee24547dd86c510fe244c7e988f30b92059430e841123ee17b42f78fcd15da412c10e80d9025e048456f88f1141203b427c85e30afa0e4c595842f234613dc2d18b1921a241a4591418d8b960d2a0b2c817166a251c4818fdb0c3a17248a98e77122a21fc4898ecf0bba0d5418f8a57039e53b40f891612282079c04f818f031a059442288c105a60e724a3c8170bba2cd44a8894b128d254673b891510fe244c46285c90c3a07443ee83e32a7e0efc15e9152929741b457e494780ea4e6a4a2ca5712833e945a0490387d2295a475ca6d1f4a2e8245bc3e3253121e60e781d114d9178e30e8a09168205849ee87fd03c210bc38184bd09d22c8a27ccb3b09f22caa2eecaed0bba2cd440b85c90c3a0f9c0cd91528bbb178c5768b35102e17741008a08817f54c405f48778bbe4d9a40bc07516851f6ea9693608ecb0304690473181124d8231bd01313f9167e06389d08297477400040bf8c6e17342b89537031602fc1c687c507ce167c43b8879202a241c33f88bd1fa61b141b1814b06c11bb60b38fc28dd31f144b246a39eba0dfa0a5c6a3029517963178ffa8bbb0e342f2443989d213ac21c91028b9741cc1a4457f8a8a1ef2182c61d0afd052e3c685cd0c6e18742b891810f421f6c4a28817116e1ba4182814b11d515fe4a389590e6912761cb80650939127e30e879d1f6246421c3c9030afd02fe2e6957481770e1c9f74075893e20a405f80bb00ea2d049e18afc81772bdc24f4075893e20b424f8829017e1bb405d85cb039e307c8428883110e25044ae807512964d8c39482e1133e2d0459d8baf164501d605f85cb039e421443f88d310fa15e405d87b70dda01d424f85dd0eca4d8c6c5872905c2107c1c8899f16822cec54b84fb0e622cac58c854521251d9605f8c1f017647349c789508b9715e405d80bf02ce1bb403a849f040a177423994cf150a2a0c4bd8bff1cbe0b94469893f0b9643fc20f8a75148e0e1c0478a6726c64d743948653228a4ca45d7817f242e29e401f84e90eca10ea4a5cb87239a2bac94b8b7c8ddb01d4107849f817e2cd424f859d99a6295a24fc0bf02ce252c59a8e77122a21fc40940e5818641bc74140bf95be02ee07288291386074454d80ff01ca187441682e116020f84ac68b411676106c44780bf01761f5c9be88d1031e0634462859d093e1bb41df4b0181ca2bde03a8ac5840a295a54dc07501ca2886107899e81cb039430e89c3166a1724324891510fe50ba072c0e5133d253e27880de81cb288403a80e5104e187454d894f07c22cd42e49153156b0b6c59d4a9b80ea080452b4a219296295c0e7861d13860f848928b4110fe079c3eb81cf0c3a231c7dd9569077d270e03a80e5129f415c57e494b80ea24ee100899e91ff2a0c17083e48f4f0e2c7d040e595da1e9c07247f58e121c1c5f847a780ea0814107819b0e93))) (q (q (ReplayFast.packedGroup 6 0x3640d8437b927602ea0d8c52729b1056e57681b102b602fc1f38b350c322b7ca1885ef28a2267a1b8ca5f28662a120d8c1b102b602fc1b88aed0cbe223452b4371836202fc40b41b182b606c45a1434f894a3e3c21b855702da01f20d8c0bb01da17640c78b350362209c0fdc619168218544cf41b1882245a407680bf0176063c59181d9080a1fac0ca86410bb215cc315943924c61e842e2925717f9056e05d820114ae2bb486c80bf817603b481580bf02b6251459a40bf9686056c05d80ed166a415c05d81752056063c20881b11f1e02fc0e9821a817f0ef405f8a67271e4f8a05fc3e5150a291c05f8a7883a7022c0ba85d9075e44cc90041b18a0e2c6476785cf165106be2e7937282b702ec208815b101a03b4815883e82b72cd45a180bb040210140ca90f901b203b40c781d90fd6066c4cf80c129b236f42938b23165618aca1c40ed80122cc205fc38b0bb902ee50480bb01da02fc48280bb01da23dc05fc0ed017602fc0ad94ed28c629b20adc009166202fc05d8a7f01da2e6404d889112ce257c60287af0c5a1f7443c88b71116231c1df81d305fa21fc0c381b108223e740ad904f111e0e143df92b50b620af42b08ffe81db02ec05f80ed035e53b437689031fb106be07680bf01762d8453f8393039e061c1f48f9e81db03b405f80bb29da295a076c0bf01760024598818f14fe073c0c383e922c2222c448887f12ce257c602862d0f5e3a5c38c939917d102fe0d88b42817728240d88b351686518c57e80bb034219040048b310ae610440ec904b043a03640768b35017e18b483687e5226a183c24d8fc9122623cc2b98adf165653dc27b85a3163243442eb90170b1a440c59140bf83624e6a05dc1b1082202ec0ad81af017e39d40e38ff0835f0c7c2d0871d28c62e220adc1b1180e2e045cc81af0fba1f141c68fc68177056c32081b1031e07640fd834f16862bb405d8ade869f1f940048b310c5a15cc3d78e970e1e3cac1eb83dd06e107ee0048b310c5a06c40c78c07170202ec1f3838d16c21ebc74b871917d218840638fc5083217bc9cf415b836207ec0ad834f17462db405d85a0869f002438e837a82b70ee40d881fb16862bb405d815a83f7301c5c094bb180906c620882190362063c59a88270342101c3e68619168228247e48913122a247c462887f1f7623640fd8afd03a21f5ca9f87fd069e107c1c283c106f90d3e3eb834e83f73f2448a887f122623cc4138b4126c607ec82587290e762b7c06c8b2b29ee13f449e441394760e345c341b183622cd45768a091f920e3448d41b183622cd461083708363255c0d8938f14ad06c60c78afd0362104a4acca3b20fe2a124abcb3506e328241b88aec8827209c5a041b18fd6104c1ee8b3500122cc40c781d92906282457685d11f9247640c58915122e057c80a8adf0362017c3f581d905a218fc2b982d329c22a5c5918e810c561b4430784a30eda40f480248898fae0744311838d0832234446988c510fe3eec1df95692a7d063e208818f10811be61b08aec8047008c9ca465f92f653144d345eb950e2e24a628b6689f326dc1b189ea831f2cec37c8009166213e42ec84110bd606644ab8879166a186457e895902b2258c32f8a5718a222241c2899f0836063c0e5496387c2295a4acc8c114ad255e2b985d918461f340cc863f0fce101c357894b108618b44a885a50e8a142422f8e8912863b840b98ffe92a306641d8c3b106f9252e3e68199080e15cc2ec8c2302ea0e8c0e5915d011e3c449f045eb8df2002459884f90bd640ac59a8adf15fa1f0c5764949a98a1f0c53646f99676002459885eb0c5a252c4a4863f09f217642b9895103324d8c61191350d5e255c7038fff0b1e1cf4336880500a23aac37c81cb26c207341c28981083e234c46b887f1fea2cd430c864b03ce14542928531017213ac5f1495780122cc427c8949129617ac4a893630ae6176461186af080606643e6862d0c7e05cc4ab87451d563ce402d81bf0701255e2b985d918461f340cc90b708be4f4a4a8cadf15da531452b481796c2205c53f494b880a1fac0ec84f9032a43e410089490c7e002459885d90ae617ac316860f24c6308c2e287c717fa495c73287a11c0e4d6a4a4c009166213e4208902b1085251e2e78a74920b186443c8fc912262454767887f03ca057c52f809b169923de5188a7f1732511c5b044f9882213e410c45a1920a2db227cc411043a2cd447b8a091296076459a89490c82002459885731f92251c4898355209623cc2d080d901da18b43f2860f093613e45a1494991ee2cd44a48a0912972bf44c68ade929340c4504894791ee2cd45768fc9122e40548c18ade91ef104447b88408b433f244898aed209603640768b3b16862d0459585250b410dee5c4837b170d241650b815b174523de0048b310bd623dc59a8afd1412002459887af0c5a18647e4891510fe3fbc0ac8f291ade3ffc21785ad167618647e4891510fe3fbc48f88d91632536c9c28b2303523e4c2388b2a91ef19042b981d90fd617ac316860f22ea1afa3c5c15f0f1523d67e9895e91e3068c11e837e91db3ac447b866c91831864a208fee917b1e6c7ab488d8c32073c73e888b10fe079c7678913292e0f922fbc701288a17dc7f48ffe8bdb173c32444c58e16031c9db91c30bda1312441c17319c5) (ReplayFast.packedGroup 6 0x2d0a1b1c7cd0fd6498c75d42ffa792285a0d8d3c108be3ce20d7c7eb035e100c2ae86250baa15cc31d81b103460bfc71d9581088641da17fc30726c6100c1d08feb047e36720d8c30708061f349c58f5d070506be2ae86250ae612849e0855103b640bc9d58f38822b02ec05f811516822d0c5918623035e295c4168b3b0412105c4cf41af822a2d0c3e680bf1682188c59180bb0c4a17544168b3b082e267c0d783e115fa4d8c39481b105fe14b428d8b1916563a6497289611d9210fc2a542ff8e0a188c3b184bf127d06c608a8b43017620b455a41af817e2d043118b3b082e267c05d8ab528ae061c1078a08822b02fc05d81151682295c31181cf031f3eb43cd8f5f02b2079447a887c823317bc0c24115901a02fc2088b23107a02fc5a087d5035e28240d080bb0baa08244cf80c3030a21a40c783dd00ea43e406c819b0186418c08c886d022a2cac2978a9700be46a458c418f817602fc5a087d5030a234c104938d133d0616311887f1f7615847d340bf80122cc405f81b081cb0e4c0af935711a6235443f901503c206ac05c806717ba155484440bf831e02ec41980bf14122cec4818a57039e42a476788d127cd02fe05d80bf031e07ec104899f141206840728adf20da01d424e40e5817617544198209133e0b84314863b0726165caa583dd00ea017c03390f90fca076458c9263086e565205fc0bb031e02fc4818a0914ae2c8c0e790a90c42222c43f81fb03c902fe05d82ff017606149e5818f017e2cec59181d301c9061605d818505ff08244cf418582b202fc59d8b2301cb03fc17080e52a7a06120fdc1592796074eaae8a08831f06c405d820503a620cc05d818f1206106c4688b3b14ae50fc0e788151f6e553459541d38176081405f818f1442240c20d88d310fe295c59181cf212106c605d8829168506be10280ba830b01d457e81850835063e10782e0830b234c43f8b230c423fba05fc83301772cd40048b31017e2bf40c2818f017640ac57687c315bd063e05d81af031e267c0e885d90c3254d45a08b2320023e3c3cd81d31631063e0c280bf038e186405d815902ea3fbc7f9887f11a610641c28aed05fe2b7a0c2c0bf15fa0d8c0d88185017606542ec86410ae6063c1d1894b0fd2444c35985f915e6402a0c7c411031e02ec0d880bf07160d8c0c284070f9a19042ec8573035e11cc4a891130e761e84770900103f50e2e0d7899e86c706c40c2818f017606bc30c815902ea3fbc239887f2226245439d864b133e149c595418581760d8c1aa81a700122d0c0c28b4086c702fc57e818f104e0d8c1f18b4286c702ec2ec818f104e0e2c81581af0c320e445a187dd0f460d8c30c8adf03f60c8c7c78e8d163223247fa8932872302fc0d786190176269c27c89eb0fba1e8c19183911d1a262c464935d1fea17b44e6438b817e02ec0d78619031e05640b984f91fde0d8caa1887f17e624541a7893317b90d3e38c82df8aae0d3ca6a41d39fca3a9449941b18822086c0d7c009166202ec10080bb0bb206bc1c581b1077a074c16f438b8176063c8158827035e02fc1c580bf10f206bc0e386190bd645bc1df41af80122cc405d8201017e2bf452b8963017611140cc8355034e00241f283a302ea44e45a08b19283206ba1f2c0bf12c602ec2b985d9088a0f943e6863f10f2066430c8c5111820e140ac87310d460bf456f83310722232c56843e5817e02ec1aa8619034e0f942388440888b02fc57e818f104e02ec81585d9033218642228471a1362d0a222c61914be2a1c1b187a302b20e141c881cb0112291a220c009150a061454343e591d62e8a1dfca670f86297a1c5cb6d12922d3216fc0bf0c3231441c282df077e0e2c1c88b4885bf23040ac86190176063c04481cb2266060c9008fb91d9e244c32485cf16ee1f0c5aa41d3877a06c405f8ae30c3202ec0d3800918a251040e983bf07162e1ca0c86490b363ee416f888a877f2a3456841d38c3206c41de80bb02ea17640c781d32752060c7dc8ecf122619242e78b771f2a2f6a1dec1b1017e2b8c05d8a67150a1f0c52f83bf147e0e2c92d84b50b9e0ef453c43bf817e186405d818f03a629d42e7864922a6245443f8fbb088906c605f86190176063c5b68a6d174239f44a487a71d9e2d34546891303a619242e78b8e82b7157c77240bf836202fc20880ff043502fe4cf80bf166a18640d880bb02b60664076818f09ee0f9459593691686240c4a689410c5a0efa1f2c0bf01da063c22083e51655110659a84f712821102229c63d0f9e4fea05fcb3509ee267c30c81b10176056c0cc80ed0bb202fc22989031f4a25342388adf102210641df8159070a0e4431681cb01122b42238c6190bb218ac56f8811083205641c283910b1e3e3c0e5842f00be02242388aba88a711045a186190176056c07685d90ae64d8c611872908a6126c5914441831e157c0ad80ed017e02ec0c78411168618ac2ec85730c7e1fac20193630f9a3b0c4a887330e6e1d9c18982b50cda0f5c220954689ef06c452b449b8a321cd489743e58c5a154c38c90bf280e032c9d88f38877f1764408841902b20e1489c8634877b43c453a437b8cda1eac220950c836302ec10080ed0bb22cd41bd81b103f72c8c2f8954303f610bcab541b181da18ac0d881d90ae6063c8988b2a83630dec59a815b2096)) (q (ReplayFast.packedGroup 6 0x12c42f8922e8bd7069c2f584a68cbb05f40af800913fd18d66b08d85059a340a1c3c9dd13560e1c4d446218e562c9a30dd2310bc608a22f8c9ad056917be33294f88bdb033405480a707ad172e2ec900f28d6543227ec4fd166916862a484a1277e40ca27ecb43094e20dc2d0821113f613f410980d310721c8c2d185cb12e113f60e785eb09fa2cc22f5c5d5107201d410986270c7610ac21686530ba6177690283288ba726b49ba90ed082e38b22d0c2110b41172e0608d3a8b47168c51b870b1449168e38387091451168610589ec8b3f36bc1908e1c8b37054490b4597a9c603b22b0c0090182031c4de455b9b6234f41608dde8aa338b48de93bb1dd90b7e0e982de8a9b10ac2138e208a9700244e244fd89fa28ea29ac0091759141e638947489fb1e74a71908489f7129c41b8b34884b109458544f98faa1f5c5d144f780122c3a260c009161512fe2ec8199265a3ffc3e4879306f912de0048ad6896b002458444a780122c3224ecdeb058e368a24dc7cf0c3511c611e82a281b712842a480eb01b5111694986d11fbe2092221c5d90fb51106a4c860e887f09fc3c4443b90d61d1220fc08b2769107667281011a91106e0eb81fe883303042cf441781a618ac90d4415837e5082209d0011de510168da86d688031dc40a243e790a6229a1f2c707172e03b2043d16d0aaa021c21d43e38742534a1f0c3a128fd056e064815a87bf104472443bf824245321dec429274d0e4e33a949287230e141944165864605921c6c4bd0cf50e2e08f8d8e87071a3462043718ece562a1b1c33d25e50d8609393f685ff18749ee42e1804212da0fdc05528b9074e2ec8882838f00eca8d41b18a9a129a0d7c403296506ae1d094808337098ca88418f90664a9a0c2c5bd2049059612f865c8233028ca9041158cee4a02076c6231b75039611f8378818713cc41040bf83ba129481440bb8332325a03ad00f294100260768115017620cc08c81af030a03fc05d80e500ea066c08a81af001202ec06181d302ca0b9405f87af279632c40ac842f06c206aa05fc075033606bc05d86250baa00242088e75017e2fcc5c98a27117e2d62061c00916fa2e245b68aeb0c42030c2e581d105ca4e8203ac19b022a06bc07f80bb001220cc08c807503620396102818e80eb04640d780ff0176045441982e10336002407287af27963ff40ac86f900ea2e220d8cb8916da2bac1728c79040a299a03ac0751745066e08a80bb1066066a0d5cbf3181a28f40618535071a441c469841c833704640c28363035e03fc170819b022a02ec20d818f11a621fc0d88159279608140d541b181fe0b8400486f903c2030c5f941ab830a06bc07f82e1022a02ec00484111cea06ac0fd83608357066c08c81af017618942ea8bf3017e30320cdc1af01fe02ec08a8833023206140c781d903360814072419b8fca15cc31d87af208a3c9c65840e5835e03fc05d811510660b8400480e503f61be20c7c2e10e91046608a8829017504560c780bb040a2d0408a8a09030a52ec5a141158c4604540d780bb105a046451384171469046600481af022a02ec416819b01fe0b841c6841f11a621fc0d58bed0186046484841ab835e045431184171645066e31187c116f904560c780bb040a04540c281af01fe02ec0cd82e1105a06c45a0419b801204540e38185035e02ec20d88d311aa21fc80a819b1476104c5d0818b082a1e2c5ed8b651f1e10dc2aa81592b0207840d5810f1c45066e05d819b05fd06c605d81b1147a285caaf9156836300240e994bb11122e8a0cdc1af01760e340c5841f11a623549e49015206e41245c74115831e02ec1028b41017600240d780ff031e061408a81b120222d0a08ac1d90c4a15cc3f5840520661e8408a920717f9045631d86250ae607643f5860f0946129420285d5022a437400b90f900ae3aec81e87b126f1063e1c18185033606bc07f80bb11fe20b41b8818f16810dc605d8625150a2a1c1b8953b0f3d0e0e0c281af05ca1d221b1c3e71685059651a8c0d26de2e7203ac0bb147a2f743c585d316ce01d40b241d387be172c5d141af835e267c10480ba83630e3450441af8336267c10780ba8337295c0c287d9141106160048aec8237385436b411582ee338a072c0bb1066303451e80e516cd036e8178144817f030c29a862126ae234c46b887f0982446c0f0409b82da49d203ac159279500260048b310176189405f863b0822026c0d0820900ea036c0ec904b06c620f206dc0bb0136082403a80bf1676267c5a08afd03a21f5ca5a40758176045404d8209034202fc5a086230c4a175431d882d0ab62d0c10287d5141201d420081d92096501c06c949b01b63eec0c289251a9a02e43cd870309d628b43048fe081b7501c595899f0ae6234c434819b083e565c1c98b1915be3ff480b87b10f520c1c4764075817e2d0405d809b105a2d0c104899f0c462bf403a81d128a1026e05f8b410c46045405d85d50822295c0e7818f16764e1c04d899f05c206bc57e93630e5206c459580db0a5213ec468886710fa4d5c08d81e502b206a45048199281106c63f585d50ae608546118883036106be1f093c91cf1026e05f80bb022a2d040c793871676073c311820f1412026c57e81af03a62b7c0f2839310fe234c9c2409ba792222c04d418f839e188c05d882d031e) (q (ReplayFast.packedGroup 6 0x129605389aa891712948954287850e122a296c10911590e5e1cb8ab28a2f14b428b48c981fe2322387c2750e1d1bb633886ec97d7136c39d441f8bbe107a5f1d3b10f4d111e3d584468cfb09f433e4bcda056372a5e5d2c701f917de33185f6979301dc8104bc7802a3d4a1a7c1d3069d2ab62bb915e8bcf098c8ef44c38bce130a2d2caad0b492f0e2dc9262977f48346c64bb9849e4c125d8cbbf12312d4e1318b52975f0974a804bad8c464e22595c79b0f5e2caa5cbc9551475067e0cf8b3a8e7f1464515419f907628241038bad084e3f2448f886f0c8218644cf8aed172e030416e853d0e7e07643f28e6f023a2a5c1ea83d701b2017c1d5917503fe374c21685b7033e2cc472e919b02c2034c19d8cfc975b41b45cbc99f29e62bf2483c4a10a863a7488590be888f111c6b744678ae2058417f890708ce06b25c7cfd5213d2dfe18f80812141106e84b841b05612dde4a98fe312b527f61f689fc96e317240b08b6fa91e4dca5aec5cf28392d3687d894296973ecca2449a58c2e2692596c4031c752cae8708b30965347c41544b0f82c22812585c53716052c1629c85331749233ea708dc88c8f1c2c06386230c8e24544678fbb2286470a4aac62312a92c063838a06887b175c21e4af78c564e4a4aad1a7122a21fc7dd895495c7512c7e44ad79b222cc2563c00916092b1602780969577042c4cc45cd8b9a0584a9981e0956b014443349bb801226ea559c38f16e12a6e33191f4884b10945884a7580a60692516c643106201d2514c6670cd21fc2510c839094d27fe0858111198d27ee0878cf6898b188c26248ad808a22b24f6c1eb0431260e4c1905d1309277e0c385d121c92776278856693af1a14a8f86a5280249a24b8c8bf12e1271633089c493a74afc6e9470986d61c224e4c6f913bd2716333872493871bd4348922a937b351c1608d4492cf259c66549b783ee08621c9c0210725047e08f949e8a2f2f345e98be70a2e2fda4d5d16503bd26a66eb8d690af637824d3d2f10e3d25c67218cef08da38f2296cbc30a59259e67082c119ad258e4b3896312e1260615e8d3692cf259c67c49719a9204146fc495f8dea257c7bb49679a42042c69b496580223f3a4b1c1110206355a163cc5b18fe0b1c618495f8fca3caa4abc7d918fd25466818d350af634fa4a6c25904ba38923e0c7c119ca34840878df89297340c1918d28929316dc0e5494598ea2ec461849419d0a034a49fcda71baa0b04699493b84fe21ae34592f48f3b1e746fd8deb04ee33923b7c76f1b3233941378dfa8ec71d8c4358ce4926709fc2468033258924963588f6e923700cc027867d1eaa02523d3c00b2a0510763d3841c9223356c15f8d46920b3c349e24903886e03ea47fc0a9232521ae4358df891ef17ecaa347db808e1f6a47acd131a5e097c66548cba2ea1d1c7c48ed5119523ce11582290cc63a2a476c5f91e4923ae2fc911891b317ec89d48d7832a07fa46ac359191d234e4888c9291a3094c71346f78dee1d0a465c6af0a1920b64168f64919314ec4e448c79b620b0c6ef48bf917e38fc2378cec9183146455948bf88d211ac67848919122392a45bccd719e60b0c6704321864236841918d6086430c841968d7a9107220c72242cd859a34ca448cdad0586376a447cb2d14b122366a282c31a8d22267228dab059a34da441cdd9058636aa20ec41d1a4121b60a4884890d704246a44869811e085a433c1c5036e1712429c6a51f11205e008800d012d1f0640b87c085b31fc4980931b0f2e0d3478b42d585b20b54547482d8c82422a410d0dd03fd205e089810d1a6d1d8e3b18cef0216333a40ac3cf0f2e0c72214c429055119f6019867c8fbb00e402084ec8fb7006c03747d991ca30c23e1cdc51b7e15ec6b147c19996044467747a78f46332c0818cce8f47041c0868cf88f3f32cc64f857b18911e763ce8cf104e238923cec27504e633a23c5c2c91c95122e027802f026a122a3b7c76f19ae09d46d6476f84d2099c678436186c238da3b4c69d0d4237021e5c3cb1e951c3e236870e8ec7044c0838d568d331a8434c92b2833711bc0cd428b851652ba32fc48d0cbd1d2606f84f10e891cee09a80d28e6f070c10e465f8ede197a39ac05517c91cce3b08ec68e3b1da4894470f804219d47b391dd253d1c261b685c48917013404a847d09164cca382c533178d1be668289d28ddb1d3c94e46dba90e477436046bd8d22315233dc27d2561197e35282970db5197696e86bc8a5b49045e5852d17bd18863108b38870f0e1c601870917d518d606080c713ad1876332866b0e3d17ae37e87f08bbb3a5c405947d1b2513ee0bc9467260d01d627d80748ba734bc6d182c11ba113f60179504885300bc89343878e0e1c2c5f3407589fa2cd42ee82130bba20e421481a700ea05f459887b70b9a18740b08d87070e17aca6640758bba20e40d386250baa01d431a84b1220a174c21685508ba7069c2ee86350962441403a85d5107218ec21686530ba638b48de9379285918d603a85d50c4a15cc41c863b1ebe3dac4d6879121da486c2f8cf2b245d17760048ad70853069c0af842902fa177441c87b71b0e53342f5821313b917ae16e90808bbb069c32e8429834e18942ea8075094e20e410985eb0e46034c71684290bba069c0af807510721c8c10980d30c6a) (ReplayFast.packedGroup 6 0x78ca9a89a283c742640c48b2500cf05d42ec80bb03320eb42b9863f0f9a0ff463d8eaf00ce1acc12495631cda0d4c3d88632833f06b40cf8afd03c620bc1c283c1144d0e167148aeb19862df20f1c19f105e2bf40f183850783330c5034385835a2bf450181e38fae073c30c85d1275e3f245b792e1122624540ac879b118a3eec1e08384833f2bf484c819f073e22f20cfcafd2132067c51e41ad95fa06b4417854c835b06240f188e7035a18642e488791f1e05647f7881110fe0fac48a91a715d517260d6864d0a9a17240c4862b0c320e9c1fe84bf02b23fbc43f8915234e2cea2e4c64d03c61cba2a6c1e310a2239a0f1c8e7213219340d6818903c615342e485d90b9d172684c882f0f8a28f22a6c189035a078c2a685d9109e17245eb879b234e40048298914922f373c5b348e7894e292c2538a59122e06242ec84a703c6239a48bc64d094e297c4c689f08c9b2d042a6864d031217640ba8f8f122e2bf40c4909d0b9f213c2e7882f17b9245e0c481750bb23e3c2538a6d094e239e4a3884e917b28f47148b8890f3302c5ed8b5d170d214684e8c108c9b2d040d681890c5615342ec905502ea1e6c7c785c915f918ce31f83fd0f9a308c63d80bb1d5e1ad447384628b93213c8478bd712b63fd48d3454d8c86129c0d680ff042d0e161cf834c835b06b4417838515fa153410689e88a9b06242ec81e3109e173c10689cc870b2bf41c284550e5e06240f185c9163111562538879146a11545b143858c9a129c43c8851070a30544ac4385894e21e40c4864303c618cc58c83850756173c2a68a8d28a60fac48b8a15202a4ce2428cb41073e06240f186338fae2c6431987d70c322c642e7945316de244c48a8159118a21fc7dd834d23560f061e087fc8c9b129c5428a8315c627c20d6c189035a176432689eb18222e8c8788bdd0b9e213e97088bd16dd193657e81ad094e4274106897a835b129c0d68c11150e2e8c51e898d1c522d9c3268b88835b06b457e46c5859637e20d6c4a70c32427454289f10ba226340d68a5f0c9b0e7c0cf46338b9e1e6c4d245c98b9e14dc383864c8afb427457e44b3a01a3f220d6c649122606b4638903b16d906b65368b8f14cd06261c7883501e32cc407881890b921864324891510fe15f456f418981e22cc42e486190c92245448f8643094e03fc259838f10561b140c481ac8ae310b469144b395fa247c84e838f10562d0a218c013109d06b62e481ac871f2d041aec0f11662247c2e486190c92245443f80ec831b18bc9ed40f1923e2cc46698adf133e03c4259882f041a247c41a8b310b9218640c681ad919e2d0a0c6c3f5166217241838fd1073e3fac968911f0c922454362893d031a4c4cabc9243007a09240bd819d0d6503c6078899e8313085c1d6830707ea3f447f592d123423f9c0cc893d223e0634359883b1386558c74b8347017503c610684b310a20e3c1278a2b1662247c73b8917202a2454362887f12263b3c0e785c90ae218cc57f8191218a4394504816121c2539c17f919d035a0624013809f0cfe0d744fe948710aa215c42f88df01be03c4218438f923e2cc45158aff0322282454b838f23392bfe73b891510fe4fd450a4a2b966239dc48a86c50b9218641068a2b127b0e7c183893c94570fd41cf8643144620ec8b88b2b1479288e1cf8b2c927b0f840c648518966247c428893d166126ae019803106a524f62e488cf9be22bb2428c80d0c860fd41cf820d107645c45958a0889f3190c3f9883a896724f441789ab127a2cc44678991106a2bfc177820d09f239dc48981cf0b9215c430c863310a2245c80a89150d8a21fc4898ecf039e285c0b0818721ce539c17f81ad01b202e4259805f20462e4a4d5c93d105e288c48f820d1355288e49e8835123e24f4598882f213a28f45b88b44927b2bf449e8a23145608344f14ab3894e2a0a515cb31105628d45b88b3c944724f44158a23041a2cc473b89151f7651244d04a25894e2962511c93d10562cc48c48b311696282a4fec18708cd24f657e893d123d26ae84e89a2927b42745a1491f894e295a467c4a7149503c683580f08303176446d8181244907460b881d08c2b186430a44a780ca129a437c74f1c1901961018064902710aca01406590de28247e4891510fe01940af881290df169c4cf47c58f8a26345d147c59f92245443f8619285e2d3a39fc57316b51afe09f848e8a3f1afc292851e8d7f28ac29b8a1c8bd317a4298873e8bd328942928a228b4f081c253406580ca2b7a22acfc9122a21fc4c6893d173d0ffeaaa8d7e80cb019425341f18f5e35bc76f835280cf0c2ca92406580ca019c41a8b4083173b7cabe406780ca019c5048207105e07641fd8b431f9224547dd887f122e17443198aed03161f144cf80c1119e2eb40f08b230bd23e5c0b085a70f362cc47fe940708aa2c620e8c22506a5067e30c87d71f9224547dd87fd122623142e88b6f02b226943cd93af03a20f041a6411d93fa28f2033ca0913562bf406093ae80cb2cec0cf89ab15662e5c8d3891f10de14f407f83ff10562fe40f88ba105ba53bc818811d03b21fac5fe86bf01b2017c0338065061e45e45ed8ad1085610b437d8f7925752fe64aa89aa972f20ac5cb4ab3a9e626ae103899e915b33940d48dea833f190c0cf44258e9a10920cdc7550335)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171c9819373062224547dd94e113d2403c1b189eb0c561604739872321be2dac5ac8bed0e0e29f49c149eba42a55ea4f4c3a507ea1fcc1fe85b10936175c174883b08e64d8cad6872326921bbc31588130e3e172497843fd87ea0ba41fe883b08e64d8cad6900f09f2265682083630b26178c27d473f8d163b3227cd00f2165079621581d50fe6067c1fa861709f211cc9b1842d0e7e171c2779373124a245473983d710fe07340f381e5017205648de840f25e208aa39fc19f26c610b41fa861b2b5a0ff6391862b0c3a4eb490593bb240a480c3368eb103b61bd41ed43e583aa190c10b41d58bb206641d385730fe6190c0cf83f501760f94106873f09f211cc3e68c7b26c60ff485b81dd03a91cfe3f9819f07ea0e9c0cc83e50bb2083404d80bb0ae613e431f84730f9a308c63d9363082e3c8c78484ff010a077439f8723132a391469b842d0d890f963f983e4939b05cc9b249c38c2e1f545bb87f6935f20141a549a5909e2ba2467c5d1119e295a4c7cb6714be2d2457a8a0e88ab18b43f2842708a926369019205033a0df24bdc62b2a192076250881c8c6f13ec2ca452f8a5e18da4acccdd0b311f163e289a292ab1764493921325da54322bec82b168615f452b4947894e26ba49ec4a71425247e518806513e1232625389e08e0b40ac03a452f8e0a23245e9852f17cd15362a68a84922f129c59b49139ac236a42bd8db291cf0ca47f990b4918b01fc97747c58f8a25ca45ec45d1d4502162b9808487fb0ff43e68f090312129c2b98217013602162ec8017184602140b99132915b0d4c0a8834a90f3080c03289f68a0f141c56b485196720fb457443c18bb215cc1e0484f96720fc452947f9833e2cda2f4c38f0bd11f1e3f58f3907ad1f161f8898e8e5f2e8c5368a1715ea2db2369c19f1591193685d952a8c9706244cd4637932a266a319c6650631091612382450cd2004c18c45e9959a291455090131595173e2538ac88b9300c427d459983122b222a6d429147512ce30c864b0a9a28d222dcfc913e111569028f3324050f9632185d90ae620ec1e0c1990c7e1f347ae8c7a875b0c4c98942e3953a2d8c35d8b5481071d6c3af8dfa80cf019c417818900ee067c04180bb875a05d42ec8307234202ec1a48af303564a42033c077075a06240ba85d9033e53ac033820d05c610b403387eb07f218fc1d685d90ae60f043d883e5010a01ec0db808f241e4cc474883631e720f521f2c3c10fd618fc2b988db0b86065c8a5919b06c60f4482086fb1e550f063f581750bb252341a9900103a23bcc6cd808f241e18cc15342e383120e143cd83c105ea0b8c4c583e5159d0f06575895513610e161a983c106990b8e1fc87eb2686267c59d82e32b3906463458fdc80ef01dc1c2882f01072bb48098b4280ef190c253821708560e140e7819f00ee0f741fc84b280ef0e140cf81890ae6190c0418b7f05d220ec3f58a6b032204fc098812700ee023400b8f391d860f54315830f0e461154288873d044e38b222ac1cf0c32190c28b864b122a21fc22a4191833e190c041883b0fd629ac17483850312064415382a924ba483c113801100b6172422d80db24de147c739957d07a1147e8ba8ed30a25116e1c280830322190c41d819f0fd60ba4153920f0b92090492e81cf0312186422d851f0c96245443f8fbb03ce450405c81450ace16642d7914b1ef21d14377840e8b330564800879b16021fe222dc38501060644321883b033e1fac17482a7241e172412080110552089c92e863f16fe073c0c485730c3247ac48a887f1f76116c31581e7228202e40ac8145115a0b2c3fc879b1f5616541a6859909a60f34207445b8c861c8c06a851708b5172617482a700b606242eb92ff092e10dc28a81390e46282422dc6190c96245443f81cf16d6079c8a081a929ae33920c8c19f0c86020c41d82e9070a064422d8ec50f961a948a5445b8fd60ba413f920f0d56004436b934908a3198c15a8d928323067c321808310761fac53582e9070a2dfc0c486190bae1b342e7829f08a20364097863301ce116c248890313be17a432590e3122a0644a708a1088a356a436686d30bae1fac31f863308a2170c8a587451d6a19ac73985c92afe4d1c23f81448c6729ac00b8f3907aa0f5c18782af22d9173e36686d3033e190c41d863f05d2062413f824d093201647a087c70b921c8c9678e2c8b9315cc315937f0b3115362988a26810710b40cf838529d61fac9a181890b92020c54b8cdd1b12205c9488663056a39cc0c583d081071fac53593430ae6175c2a6813100f2020c00b8f391d860f5431587231c5a2fd41e045c983121b7c7ee85d70cc61a2c70a86851ce64b6415a44138676104c2c9454d99ba2a5a259d01b0c6e283222acdf903ce0b2c72243c1867653d21c2c19f035a129c3218217105e06240e781e3164656145a141e3873e0fd418394e51fce46842af81e303563b7c93941e389ca305c27341ad8312067c321883b0356288a0cfcb41123e067c57e81ad2132073c2a681cf041a0f04591419f95fa42640cf81e3105e245a0f1cafd033e073c0d6845519862d642598a26833f073c0d6819f03c62bf484c83850a9b08345919535105e27aa1c2c1cf041a0e141e0ccc32a6a278a1c2c9d517da2df48bb91a683c7067c0e781ad031208340338afd2132) (ReplayFast.packedGroup 6 0x2a143fd8a3a83ab0204415838e82ef0204415838f085a06b4040882b20fa20bc1e08ad126c60fd40bb8edf1e0a4074259892519b905de415835d16c902061fa81770fca07cc1d28081060e3f9c96891a1223e257c8228e9707c22cc43cd81d4810302ec0f983a502ee0fd417480810312403c3f2862d1af250ac9818595131a201408dd12d081d02060f980bb02ee06241d282e9261e0fd410681e322ea020414f82a9047e046a040c7e5010204c479c89d282370fd410687e5106a18b40f1917507b6046c4c6930283e70fd40bb80bb03e60b8c1cf820d1fa23f9c7f591a113d245c43d68efb04590b8e0f983f502ee48c490c8e9711e639ca0f9c17703e60e7c1838349069605643cd87af0d8e2cc20f9c42b031205dc316857303e61f9405d8835040e0fd421681e322ea0f6c17586df15120b8c6358d89197e3cac7c28cf085d7078c175839487b710b431687e50bae11544028e2d25ce04e4a6a9346872b18b436f83950ede201471681391f1a461c54a43958dbe18641949205216a532418885c702f2192401b8915249e21fc8a08ebc85d71f9409885c91c5a201485a41e38c5a0f448de8d93062220147a694b082ef078c17583e103c60bac05d82e9074a190c0bb858085d702ec0d6820703e62b845058fc902be245443f914114b1078e05d81e305de53aa0f1c42b29d60fd417591a102ee172c1c7417787ea0c1c88f91a125a23f9c05d8349069605643cd86c71662078c0bb87b107b50bae0d68ad105d63c1480e879c85d706b4a7581f315a22b84175845a86bb2b441108d991b460e5416b8a3683e7083405d41d583e60d2205dc1d507f6190c10b81d5017606220eac4a70c86075410b42eb872a282a0eac35d106a0fd41d381992a8a06242ec81a706ba129c0d684bf05d60754807896109f24b0c4bd8e730bc6164c06986351e0605640de841528762bec69a8ccb1a7601b467c44bf885a06242ec861b07ea0e9c1ae81ad097e17cc2fc85fb0c5639cc20b8e2d0eee51cc3928a991dd22ee225fc35d07ea0e9c0d681890bb2186c0cc84bf0c2e06f44f587770ede2a621aec4a70c860d7410b46178bb227321aec18906ba0fd41d381992a8a25042168199074e126c5e685d90c2e072c0b9863713d525060c483f5074e0664aa282f50c5a2f341d385d9033215cc30b81cb02e627ac402950d0c6e2e543e784e107024afc7ae46378c5a250474285508c2f18b45e685d9037a3b242c8880513d50d760d68a25167a073c30c9229134106b61ae80650359172e4f4818b2605116e6f584fb1b461ddc1348e2487b70f6c3f78e2f0e4a4b621edd3f31e561bd471641ad835a0e7c3f9819f1fa202ec18391a107b606ac4f443db8fe6019c1a583490f3605645ff891508b506b60d687f3033d06b603281ac875b02bc8ba8e2f0c1d06b61ed900f0b96190c10b81ad075a0bac1d283f5105e1fcc30b86370966437c5b589950b8e4dcc48a887f1f7653845f98f9715b20cc48a08a78932b403c27c85f913292586807910f0da213bc7338a0889670f447398311096518de807855f0c564e5c272912d0072182431b4617a01e0fd4781800d001e3bdc1e88e7309650f6e2e58643042e0eb41d281ad05d64c3c1fa882f0c2e1fcc1ed92e71c5a364c05c8131015245d415482b51c5e1b4436a89ad12c2402489090b50b26171c9b9891510fe538450649618ae618ac065937a87b74c3c30b87f30e061ddc15082a9047e020479c83db28e61c944b085c726e624547dd94e11a9a2fca1edc5730c561c5c388934d1d620f6a2e5c1ad075a0bac1d283f50fe606642ec820d2a8a27dc2e5900f258617cc2fc8593082e06f47348e731eb210744cf49f787ea0eb41d281992a8a06b43f981d485bf54244cf41d5874a066424d820d05d627dc71680d303aa0b7a4fbc5d90eee482c154934d011e06f48b18592875b10ac1d644fba97e37aa1d6c1ad13ee0bbc1d6900f0c363c141149219203a171c01c9373272e2454a70879d157d0eb64fb820d035a0bbc1fa882f0c2e1fcc1d68a031c5a364c05c91cf259e402409880a9002e00ec27d8a090b8e175c27793730d56245462c887f29c242d4506c1e7039e2972504c58f0b2617ec34391e289f71e7427d870b157d280e3f98703138a1ddc27d876f1f062ee24b0c68f0d1a4eec2fc85c90b2513ee30b8ad31a9a256caa989f8875b1fcc31583ad1c5a364c0ad80cb12c2551427d8f6b260627f61e7898d879a45d429f44fb9c5e13ea1d6c62b0ae6185c3f987030e220eb42d585b10b8e4c0c277954526e60c449a6891504863eec81787fd237a1f4c79543ad875a18ac905934d0f9e26324fbc643042e10b44fb83f5033255142ec861b01a61fcc71691bd138a2dcc90586f50e4a1a3c2c981bd0ede3bdc057841d131527de0d683f50fe6190c10b81992a8a0754216862b07ea0664aa2895505bf074c16f89eb9c5a3ae46c942df8bb206642b9934d24161f3c229897b07023c8c27092be83ab0b7c9058ffc835b01940ea87f303591afe35f849488270cf4209437786ee364a4f4cedf2afd269e9278f4b24a1160683e883a87cb0c441fa849b05d218ac1f295ad201e12ce1b189ea87cb4d241f284b1263e2ca21f2c6ef134d0f6e189954507b616f479541e59f9212ca0eac3e503ca0ba41d287f3033e0fd40ea864307fa)) (q (ReplayFast.packedGroup 6 0xe260c48b60865718ac905859485c70cc419582e286f735b467f434f8d6249a20f9ca8b03e62a4a171cd271bc5090e06094fe80e701cc12182e30a3a149c5f342e3939201ce03982e30a4a14a44e842e380e6273c29e8bde84872fdc37c853317c108f62d785bf092a134c24b422f8cc248420eac5f923cd05b6935822d0cca1eb40b641af885a364a0b9c3f71b4905b618e834c82af20143db411789463c3c27240f398f620ea05bc38923c102c60cf902b0311026e28992330aa650ea042c2d102e6074a040c479090a171202bcbc3015a015c07940518c5a15cc2ec8c230f9a18fc0cc8117010a026c20184071046020402894990b22163c4028eb708ea461a028c0810136208c3e68199010a4b9405d8829022e20ac94280ad016602dc7fe816d0136101c414882b043615cc2ec8c23010a18b405d80810166026c41180ad250a02dca8684750f9a066497280510c7e3adc2c88827105605140df80b10d460dfc13c8ca081630dbc0d740818136208c20384030f9a066404292e50b1a176405d8829104e1f7c41580810c5a15cc611863f1ba63b740ab8f49250a02c425580b70cda54343cc8eb700a211d41b2836f043605140d7c2f3179a0a920b6c4b50a4a14c458d4157817618b40cc85d902da055c2c7836500a2072a04dc7cd0c7e0214988819925ca02ec41387df010218b42b9946508761f34042819925ca209c3ef9465017640ac316863f0e8a169411e40858bb220a408b88270fbe20ac040902b0c5a15cc611863f0332021422f93d3045e06bc41184ff0a06183c11e81d502aa026a0eac63f0ae61f7c316860f29324a1405981d4847b20ac81587cd0c7e06642ec8573076107565e6800919422c2c58441af905602042b985d91846021422f8199104e1f34414822f03aa1f7c0ac882507ba06ba05bc7ab0f4a201405b866c83ab02140cc85730bb2308c040882b104e20a422f822f047a18b481585910b1e110c8698955282e13540ea423d810215cc2ec8c2308be4f4c3ef80bb0c5a1424282956124c202b42c88e070f4a201433682b10e0108be3f384071e22250a042c0bb205615cc2ec8c230f9a18fc0cc8aad08c63c8c02b80852096101c3f4822f037e026e7708590810b02ec413862d105640ac04d9363010a1d1475a83a90dde25541798d92813715cc2ec8c230176118c008863f0f9a2ab441387df0c5a077c6e98edd2196026c256837b0ae6176461180bb08c6004431f87df0f9a2ab40ef88270c5a432c41283dd105220ac3d2859102b206be004835c813718fc3ef8dd30f9a17642b980bb03323c8c556862d10560204815866b09463c3c18d85f706fe0ea4a37934b03a902163e681990c5a18fc2ec85730136100c1c08ec31eba08f404241179056209c26040bb85c606bc05d8243075211643348667022d090e05d81af08b20b8c3348667179a045c11f808f0d9a0a9208bc2f30d920bc420f82f2817702ec2b985d9033206bc80b86010bfe18ec320845905c6114c3e786670cc2020481583a70462019410683f509360f5c1c08eeb0d560bd41a7840b0f02125c02f8b2714a6266c08b8b1e817706bc05d80650ae617640cc90170c7e1c1205dc0bb035e116433486670d92107c2b985d90332405c229863f0c82103407c8a5b18864a9496a40bb8ae617640cc80bb035f0b8c1c78243035e0bc21c7c2e30846019441b83a7205618b41218955035e17642b981990f9e02041c086b30d564b1460d8a9284870b8c0cc83a90936108c17181af05ee1b2c1d487cf033208fc1bf849b2056430c2ec80810c5a0e3c2c7914f048616445e685d91002105c917438f85c606bc17b823f179a0ea436581bd0549090e2dc87730d6d06be17187cf0cd202040cc85d92056090c17482ed075208fc24d8731041e0dfc76c90c3035e2102121c20d205618b44aa82e30bb215cc3e786670102090c2c890d3026e2004402838f0b7218b42b985f0871f083c0cc8c230b8a21042fe9038848705b4815862d12aa0b8c3338661010215cc1c7877f04861134a868801072a102c7758b8d18b90e569f985f0871f0bcc17142438f9e1dcc3c2815b002e090c99f435d94de20445de42fb80122902175c009151d0b8e5e68a4f179a0bac71680810ae617640cc90170f9e171423082e310020bac04085730bb206643e785c508c22f34333862d1cd6005c04d82b71b250bae04085730bb2066480b87cf0b8a118440282e3979a198431685730b2254340b68fa905c613844af91bc85c738b481789ea8443129c25a41e383c6382470787511c21078e0f1875b0eaa384a0f1c86f1c15074e65487590ebe398a0b9c7570ec2398205dd2a9202d02060b984470c5a4f542b981990bb2185c1d48081232a16441d3921323e63b240e9902b100a02ec0ea8e2d280a1e1c0f1800915562a9c55280c70a5634da0f1c00916a200241108cd71b56078c2378ba483c7342c6d784bb1b55075640282f31c5902ee2ec862d041e20cc17d8550810318b40cc8617074e18fc31d862d0bb2484c8f9840b18324afa032c0bb00ca02042be41ada9323d420bbc62d0ae646f46c989c10192201440184cf088252c205dc19f010310ac0409363035a20ac3f5907d105e02ec10383f50c8605dc17481d5041a0ff42d885c70bae4c0c1f287232b5a403c259898d0c22192448a887f15c2) (ReplayFast.packedGroup 6 0x2b224b0c95115bd255640484e30e45244e8de94b1057746f459889b91c6226a415d891292a3083421691bd0856253618f83291e9e42d2073c03f01cd25268f680652371238e74e88e31d352506286850f08ba1dcc3a1491b8fca17b2479cb6914a5239e1a58ade91c73efc89448bf904a452c89e44bb80be12ec08788bf138d22662bb814f1e4d223619d8ed890f302c48c7486f9c4e09846e143e38c8620c41f1486ba8fa183a428c5b70b6615dc53048338b5a16c402e4811911a356a3fdce4b19e609dc71347f1937a33e23e7c0d3019a138c0538e6b100601823e1c69120e10fae5c88b7907d629da3d8c5ef25d11eb60698c3111a625aa3d5d175227a035c1584633845208ac00786328f4b399c3328e648f333bdc0068f028a7b198c29e44ab8b7212aa3c5c20b10f11e0618f88e68e67097439941cf8042073a3b7c08b274513e64f484f88317062ca9340678fe6019a1efc79707bd07461d781d08ed71e4c33640878bb6021a3a2c76b13ad1cc611f891a8e2b15dc5e3449b8ece1ddc9a691170b82126a382d06109c91c060048ba68df31e9c4a146ef81fe258c27e87628dc331d463f86c9857e32aa21cc6670cd61bd421c46c79dbe48dc27446a3807200cc3e04649881e464c6c945f3a37a1dfc91745eb86764c7a2eece6b2325172e4938e17243213a21efc3cf0bd50b2662d8cab059231fa161cc7519560b0c62d4397955e0f7c1cb8a1a88633a6c21885108203040467785f30bba3332080c1010b9519161db8307076918de6798ce50592335a314c4a10e2e499a30dc0af235e425a30cc6eb01460ab230bc0a500aa005a308c0471f164f122f9c5f321ea33ba2fed1750c1d17de2d489488be743d44ff44478d4a111a2f8d03d26d50f4e3cb87f0804f11a4013867507a5178e0de821c87a712e41e945dd821604146644101821204022e5ccfb022627ea2e4c52b0a3229ca2d2c52b0a322872122c3670489163665f858d04de365a26bc63d26e1131e26b84c68b1b09d465f458180122aaa1d2c009074915f6787868f0e49154e8079396820343d467d81011a45154671b8dd5057e37d20f1d0dd2ace005a0e9c6911e7502160f180850eba074a29ec66709464432299c03900660512298c08d1ddd14a610482208a431b2c99a451da01e1392284cdf51a660af46ea45058ece1ada0e7c67508da179a076d1c7056902de26083e300ca2bac07680b7181a2bd451a40b781da02dc56e84c107c606248158067181503b62608ab307c502de26083e3094e019457580b7097e465c4f740b78a0a13041f1818900ca2bac05b8509039e303c51c820d0bb2279c076861510fe2fbc48a8f8f24be2f620e7c0b7039e186481d901310fa28dc9c4820d13c9142626083e300ca2bac05b81cf0a0a18640c4862d181a40ec6f8887d0b8e2f5c51a93992712163c21b820d13a9141626083e300ca2bac0ac850510220fc4606450589820f8c0328aeb02b2191425384bf13dd140e26083e39666555c1e08add1666140c1088505042630341058a55039e03b42cb901310fa2bac7678fd318ce0f745ce839f0f360f8c1838feb0a0e420c1a5868b1dfa19f43ce8ace8a0f0fd47f345039666140c2848507167e03048ad8a828a0f084c4b789e70a0e25e2284cb330426278c06084bf22b63032282c2131339140e1058b3289ff0cf419d84b48967164c25944bf897e29542538b32897f0814541447398ea31fc15d8c5a87b717740548d92871b04cc0d943738c52202a180ce3113520afcab98e4083e355fc27c41e5817202c416391bd1c5a321c404895e816310ac0588f150d2a48c43d78ecb252229c418f8835106e20142168b6b03e20c041658d8503ca33ca180cb6b1dbe1044a098de51ae237dc672835703520c0446e88e302ca230c6dc839910d61e72180cdfd28c20e341708dfb08ca1b846fc41f1885602c4402869514e210b45b5883724624a4478a8d211a06332c0f2c1a904e211cc4fc416d86ae0c0477a8398816310b476f80b10d2208b401e8d6f001a4b4c5988ef7096902c621684ff14e219843328503106e20d425f850502da2b240f285cf0162085a0f2c0b908563b7c106813903aa06240f2903f03e105b628286090bfe18142fc84ff14e21984332850324f600e425f842b1dbe1e7409880d30f4e459490f84e5217a02546b7834d02da11f4598886706e60f6a282c4ff14e21984332927b106e12fc2159045031a034c098879d0b31140e3f28e97031a437c2138e7289ff428c25f8edf085a109c27f87e5208a29a425944ff885a3be420744bfa432385c25f8d01085a103a25fc229001e003411586650cc6486485187e5097e0c641fa8714897f1f9462f44b594a238c44a882bd1ad215ec6eb44b388b62cc20b9c7e502e512b60588a64895716b42e085bf0d4511e6253898688eb214457c4473a0561662231c25f2565116e718895105963614720857b1ca511567228dab059237e2229c8990445111e37d866c8887084c59a407780ca2bd403b8b4688772a640338a3e81e303c420fcc010d762f52206c1332085101e6d6878b1bf50ff60c48c0087cb3c843c443db9c6225343e143c1863e01d21d8ced3245d0e9e39288350e41014e2de85b700a63ce475f8016874b2eac5d48bb30a422eea171cd6505c60dea1cac47310750e3e6418c8d188d))) (q (q (ReplayFast.packedGroup 6 0x15c410682070576181c30a91ed109e2fec5744615841a02c414a8c57162601943e881892616175c0b7957f218e3db453a81448ae3266c24ec065094e1f121f8c691074f05dc126842d23790bf62538c0682ef093421682fd02ee081c1058641074e20ac41a8809016e232416e8c2b12bd0e9e216824d02ee081c10587230efa2324a2a896285fb05dc10394fa82ef14648fc842d08560bf40bb86f5049a0be410b88350eee1c94927868d035a06f40e082a904ee262c55f8ac915a218542cc42fd82ee1bd41268723172a4964390882b0d0a10b47c494fb249e02dc10b83f10856109c2b7867905f905de37a8177074d0be624e8d2e82ef0934348868505f220ac41a80b7085a10ac213924f05fa0a84154943d027e05dc3b087571c8d05de0bb8df887e334f43ab87550ae10bf605b81e51a6634bc17e8ad3148e2b241f8806515450bf616b826d1a110be6391868d0d221994106842b105e06b4489892102f20be41a5924905fa019453f8c07192a2e62490c00d1ded0be6348868d0856244c0d682ef0d0a1984106817906960c1c17c82471b1210ea489c1ad115a05441948ade8fef37644c08df88f63031c5f4461f84620eac116452ba37a4854020803d065f12d459842bb849a30cc8e28b95237a1a4433686f30e463c3c6e985771662246484384b4849b034c09882bb065e20d44e280d308564b4c174821323de0c7c967882f0eee0a9c1038077049a019430f8b38865f1c8c21582bb0d2247bc5ca9129105602dc40290a50e42471406982130072035405380ab21d208348e79565040e109c28794730a56019418e834d200e0cbc6e9452b8c4214ac65d8cb911810aee60b87b10e46034c10691cf085a270423988091006201474982ba8f6310ac41a89c50bde1ec437a90190cda00dc34681ac8f63034c3d4c20701e114761fc83d08a3320e441b872288530d4420fc32715bd0fae781851c872b29948dd853707d50cbe9468c9c81e310b40d789c1237a11cc0788805072a20e43bb841f065e27148ac84e309c2141c21480c90a32161482683450f5210ec12082a08f53362402c918a8a330e5441c841f035e03c4402832f22b210b48de89c509c61384283842901961ddc92883711f1e163c2d685af0d6e146421d8ac504ee10ac90e4519863e04c487b443b88762b22283c1752a8110a61ca8839042d09de13b8cd488430eac15084290bae1aca20fc1af072a20e4078868d100a1e6c2168473237a27043db87b30f621e443c984e31ea20c149168abd08420f442524305841a2cc40c48c05060a28c2197c42d035e0e54078880508e646f44e0832f083e1ea49a6842d035e27048de847301e220141ca8839065e107c283820d063e20bc346872500ee1464295861f1466302454094e11116472230fcc050faa4af453f452b87ba51cc8f64519835e03c44028395105e10b44e091bd08e60cbc20f85070d1a1c94106879b00ca1c0c2a685191386019c543451987ba51cc0cf4077841a01da283c50701a5107e346920b22a23d442f7432f885a06bc1ca883908e646f44e085fb0c1a0cbc916841f09c2550410b45078f524d3220fc0d323790cbe21681af072a1df4925882f107203c43468371100a1e6c8de89c10e060cbc39289ad063e083403b841f180a301c53f861f0faa1fdc4a98fd31f962e042838c711731107e053860d0c1617ec295851901aa4d1ca7485ad0a162f3a03bcbf117d22fcc53c8077144d0cbe1ca882f035e03c434687110ed64d343d48adf0782109c215806507a246e41974395835e03c43468805085a11cc8de89c10e464eb44608395083e3a1c9bf939c883f10b48de81af01e2201439184db24962704239868d1182029c27090ed0de225541b8925112de02dc4d6939d084e20942d7858f29320cfc1e84395885a46f40d780f1100a1c8c27090ed0de225541b88473138248b49ce8b2f0b1e20ec2d78427104905de3aa8dfe81e310b423991bd138206bc0bb841f12aa10ac369892101a6136c270897b12261f3c06686850e3639ac928839506a606f4409849301e21662489c42d237a255401b8912924305dc36982169183255478780610e42200c7a846d3835e107c0bb86d28e2f0d4c56f46d3885a46f44aa88370e4608442708cb122ca4ee448942bba96246f49dc82ba883f10ac0d78177085a46f406987110e2e13842718777106a20bc41c84731382107c1a9834b245a0f4c7588217037a06d40e0897b1026462c2cc441f81a62b7c4a690b512f6451488241ad86a63d820bbc96102ee10ac1a94177884e10b48de803712c225441098473138206bc09c81310856048492588ad02ee1d9c41a87770a2243dc0d689c5259e035412480a712421b4c739857d15922afc249852b118106b621691bd035e05dc4b0842b006e20d4417820d1f320d2c0ac8213017211cc4e084e3019213843888ff70b8e06b42838b350a9a3a9c9b941ad87a606b20bbc20d085a46f401b842b1f3204c40ac8473138206bc20f897902ee25aa4bcc9550e46200c9f9496f8eaa1d846ff441f835e10b48de8955041a00dc2158f9912c222b41a581210262056410980b908e62704187896b10063a4c2708ffd205e06347fb85c710661aac120841e92d706bc21691bd12aa254410980b90e464eb42708ffd1fee4d242e390f7083f494475e9155083e) (ReplayFast.packedGroup 6 0xbfc1a38ea9024a15cc48c84d50aaa15644ab842d04390bfe8078124858b15cc2ba925284c3049413082c5052a3b7a162c12500821a5c130861f0ae624642d985a9201e3b7c1d78293092a125c2aa821c84c3098427b82ff0c0a17d440581250ae6246434b85b30b52403c76f833b092a164c16286e08b27049480785731232180c2fa88ff09d6155c4ab842d05ed0bfe17f82610ae604942d985a91762403c1f38563860e3dda27bc2ff04c215cc09285750aee16cc2d484f7111a0c6c2b18bb11372255a2b5c5b30ae616a40928bb11dbe0f9c36695908ac7098417f84f7024a564c7a581252b26311437044f7824a0c1c80742ff84c2509c19d81250ae60bfc93285750d2e12f676f86d50d9a0a441f3959107e3111c2f743e78ae631d437089b907e10bfe1309427067604942db8edf28160f9c17f44958b6616a42ac933a842b08548e5821887cf04942b989190082509c19d8edf0b6e502c2bb8575063a181c30285b30b6a17d42d4880b1d0a4f7c5d889b909a60fc424b88c518ea09f404683c321f61adc0ff88cb1056085217fc1250ae610bc5988b87147613dc17f818911fa3014418820b182240ec542426184c20b4409280410ae624642bb85b50b523b7c24a86e107ce0dec6498c8f186213540548ca3002e1d7c47888c50daa09fc575835918dd1256092900f069a3b7c13082d1008215cc48c85770b6616a44dc84d307e231d4ac886cd092e023c0bd437b824a3b7c16880410ae6246434b85750aee16d42d48c9919221b841f38c3909aa02a400b88f1118a1b5413f844718e631944914261824a098463f85730b6616a45d88caa84c318142fa8703101615cc09289190d2e16cc2d4900f04c2158c162cc55092e1554216950a84c3049476f8703008215cc48c86970aea15dc2da85a90dc20f9c61584d50152321400b88f1118a1b5413f844718d2337c64541258c2a17dc19d8347068216cc2d4837b0ac6125435e837b0b5216cc30a85f706820d1c19d8563092a0a3c2c9812519560b1464f8c93194e31d425e8efd157e098463745638d16312a092c12518610dee09285f706f61f0c27fc3e718610dee2da85a90c2a17dc1a0834706f616cc2478495024a0fc463a833b007a164c2bb822725fe023413e90fb09fe0f9c38e959087cf2ac463f437b8c2a04941f88c750bee0cec1a3803d0b26181c30286030aea15cc2bb85b30bea16a462b868b088e124411686f30daa202c1bd817b2b0608442b584270c350dee2b985770ac6210c106817a824b17dc01e85930b6616a41f386790dc25094054837b024a04d442884950cff09fc93d46798b2616cc2d48c45092a1cec24743e78bee16cc2d487c307ce0a4435e849487cf17dc3e1861506760d1c2ba8c9f196631fc647867f0f1a19e462b916b22da09fc60e8caf0dc631bc1f393c48cf316cc2d4849517d6123a2fbc6150bee0d0c2db86851d5216a42d984910cf2164c63f81430f591a1633c85f70d2a315463f46798c2a17dc19e86850cf231d439086c91a1a4b4c62b827d1892327c6538c8f187a31bc01581490146213465b47218fb2185233cc61505a219e238ec71d0d6d1a1630a82d10d0a19e633c89568de71de492c46858c2a17dc1a185b71d5216a42d98491092a0b442c988d30dc200643bc93e5140119e62c990de871f0e3c33c88e5187519e61c788e5184e15ec61a46158aea15cc30a86950f7118569d285f78ae61e7c598459386f615542ab85430ab2180c2d985b50bea16a42c984ed0d2217dc24a86bd25220fc4047827d18ea56448c786b7043a20ac3a345f78bee0a4417a45f78d220fc463a95910dea1b34915459386f6156426d859324f60a4447f86e08bdf17dc6558c7f11a632bc3a98a068b270dec26d80390aae15642bb85b30b5212542f786e10152164c00b45ef851e0bd22c9d2ff255914661f88c7489ff16d42db837f187630d46178c2b185a30a461b8c250cfe0d645d782dd13610fc661882bd18fd0eee2aa855710850dee2d985a90922315c24742e38662340a0a9c2e31aca0dec0a982bd1bd20c8c6f9415385c6054c69843a79ad20b046b042bb9056067a126c0650f61006600c80c7164505de27f91bc80330aec3b3801882a70b8c67f83231a59006615d8777074e0aec0a9882f00ca0d541268177085a34f400c842b1a5e093c2088d391a32348421385090a320f0456f83e10736294476d8d2907762be21cdcf2f29860e6a0a9c427085a05dc12683f1074e00642158d2f0576142441785190efa20d43bb89c50bde1c943e886f30de218540a98d191a520d5c1dd8b6c82a720d430a882f0a1230cc446872728220c74112815502a6183c3188593089a0204754819f0d09164e18e8153002620d41b18727044a22344178509291a164c2eb86788d0b34bc53282071a06332c3e081a912d919e67a2819f054e29945e480928c2b0f44739887b06c60cec8648b31123212d200cc42b07e20e9c058822d138a4a443e1842d049a002c1248d3d1a2634bc47a80191a42340c66593c50352011c45289f30f16216c10692af0f4601aa15dc4270a321c8c41580b707e244a412682bb0cf210b430a46799a721d5c69e4615849a348215dcb95074e05dc1268b130a1209341f88723105602dc5ca83a7162602c40bb8809100a14ac7818c33269242948e28d2105ba)) (q (ReplayFast.packedGroup 6 0x11e477b842d166212d48c7877d107220bc3428011001a02bc29e8207040643e42d885c1091e024c080864a8a7b2cc44ec8aef14ae019c59a44fb92c61f1223cc31d002a21d222ac62b2af91086203830f1eed101e00c81ab03ca3c0c048931f201e10b43cc832e83cb3c543c9833d100a46dc807832a835710b40f281ab237a38b416392bf0dea201400c868d21da1dac41790db07be18ac79543838eb61d846fe41ab885a0794213842b0706006496780d30262101c41a81ab105e18dc1038213247610b41bb84fb03e506ae15486d11d823bfc1bb81ab2335101e1c1842d0032364c05480d50076034c098812105924b9cab292cf0856109c0f28793080e1a1c2238421261a4c2437e933d06ee466c1e685a9060e201c3da4421a64e0ad21c1c1e50f2610b41c18d9325ce0b240548421079e0f341c482b4880f10b42038455085602e4109820d040e04c431b8813092611bc2c68ab9156e27d45218ded0ba206a48aa438989460e22210c42d07063d2c6c943898cc6183c29e862b0f650e0e0f28793085a201434684e309c2136c1c18f7d138203c4239820722ca0c741c48f5100c2045c417930087133df4078820b040e10b4215921d06e22014213860d014e07d4a3281b31586082c103842d134e204c13b876308f10e0e1c186d303b203c21c1c4e109c6079434688050856109c216947321da1dac3bb883921b645641c1850701fa0cfc1c48f8f0b1e03c490e92510b62081c27e842104ee173a1c4cf7d079e3d420f2c5fd003210b40f285730c56109c1c48641040e16648de84e1296200dc9168ff7229a183487745998712109c2fe801903ca18ac36985991fee16c43c5438983ca17f407883890b331b4c00c862b0ae610b427084cb257e183c1e78f76871303c43d181e50bfa00643158ff70b5603c437a85731e55079638f868f0bfa0064216842b0e2e1bd460b838906a649147cc8875135600fc1e7830f0efe50dc7fc882b031a02dc355829f03ca166416b8d0e871305f485a83888f1751540ff471788561c7c21680f1237a081c4a6916527721c5a38fc68f0bfa0064216871f1012138c26e862b237a1bd43d6842d08561e2a3d6d4371ff11e2e3bf81bd216a0d4c1c4477f85f20aa43bf471f885a1c7c8de878b0f470f3c89e478b8bfa1c7c21691bd0dea4afc1638f2a8eff493c13b85988e3f17f460b871e839708340d991050856072a38fc20301e11b4e30686010c0e17ec369468f84221a3a369c3cd29a11a3e418864300ea20dc2fe8839275a187400c8627106218ec216842b06a622b410586530ca21b4c37a871f1ff24eec34792451f32490c9dc887513560b1c2738307092612843e894348bfb10ac2fe4779866635c239dc7eb28f917f62168d930e760f341e78e2d01520b2497381ad006e44147c0820d1f3218ac2fe475f8a9a301227dc4fb04e2567a39dc42d06ed1cb6258897b22891b0e70186c30eba1d4c72c46c38d86395a062c67501891c868ba923317c915f6793857c8b03129c2c04471a3e211c20b3c16716611c760448f048de70a6417846c9808e3e2c0dd46c38eae396a35ec4b1179a451235dc71900311a163bb918e8cf300e434582308cbb1fa47b4947a8c9308340be42fb9b6e0bea319c785262914d626085350d760baa2c6c2770b1918562d781f08c070d9c13d8632818b11b406243d9815e02941ec45f787420c722fac3dd28ca29322f7c2dd05b6264a2d9cdeb064a37922d4d3590c1d164e26d87228ad709f495b42c19b6637841608d3e8aab357c6aa857b1a8514e608481c3116d149e190834915bd02ee05d87b88a0b1f94a3e44f58f0e1dfc44442399b86356c11c8e4a897b16bc2df8491217112ee25e8ced0efe1e1425d8e40897b53f425c8cf519a215ec58e44958d3a149c29c865d0e5910e64638e50859b38dc1668da6884744140d643f18436129c55543ef960a26ca1f3c42d2381031634f86c308da24ac49888df10b649fc06287da8777023c9e8437b9c964a8472043479cd619221a0d24522f90c86190933685ff1bec27a42c593220fbc4b94295826e0bda130c42305ed00ae01583932a1e2372092c261024a0a341624125824a09841a082ff1dbe0a4c14a93e912ad0d06092804104c215cc2bb834102fd098609282611dbd0b1676f812484c309843f981250ae624642d985a906f60b14148828f0776125a162c2c5024a01042b989190c0615dc2fa83f107ce0d1c153848100fe13ac0548016868f04941f383f10ae61a5c2ba92650daa111c1a385ee87e30b1409282610fe616cc2da83e70ad6463c282959086f70b1413087f30ae6049448c85750b6616d421683e707e215ac1bd43f1824a403c21c842d07ce01042b989190d2e15d42bb85a912ae13540548017118a01fc36a83f0887310b42da8125058a09843f980410ae6246430185750aee16cc2fa83e7068e0a9c240807f002e02a4275837ba31e14149a64347824a403c64985b50b6e0b1419d837f04c21b542b58c6f068e1c1c46a8aea868f0dec64442c58ae6049448c85b30b5209e413f827d27d2125c26984fe84c309841a381250ae6499416286970aea3c5425e43478b6616a41a3849704c204942b989190d2e180c2ba85b50bea3b7c62a849504fa0f9c47f843909d619b41b886b689ef288410e434784c2049424082c50b6e) (q (ReplayFast.packedGroup 6 0x198c00787a103621e1c27a92330b7e452c41f859d24aa16441994423884610b471645318652239a211c1af015210ac21144bb9f1a1e22199c4bb066634fa295c50b0a22117c87d436586ca0f0c18e866b056d149631885a889f700fca5644dd8f0a38b2256c5d923e60612251c1bf0439126ea5481b282f305e44bd817e892f18bc3f285e5007e52242d04495805e341a233c13305e111563249104884337e4a5b8dfe880f16bc8a440d189aa00ec06843339a160ccc6814401802a45d43d58e2f03b6183a1fbc9eb23e638b21e9cef708b50e6e1cd84c0872b18942ea93bb0c7620a440284c11ebe32c401f8395237a04b41cd88e3089a132c389894087371d1c2ad800908490e562709346871f0bdc8de430b832e064c81790df0332080410694cb149a1542184ced50801038e25187dc81c33b74435400781c2001c07142d98e9e37fa15ece01059634fa0f7d4e51db907b61068a2682cb389c6c28e1d1b8633cc0b2801d008e5452041c0831c861d746fc41e59bfa392c3ab8e5083af34e49518dfa830f0fdc1e8417780724be42d380cd248a0d320aac0390d221f3a092c1251662510c22d92ab042d049619d93ea81eb012c15340ad8eee1d9c99f934c810302b40aa81ab010200e405380170c1a073400c81e50bd6138ca5884db09c247bc96980b916621e9c109820d23e203d42d381df078a04940c48a0529ce21f47678a53030e26940f74125966220ac41781d3104a16bc2df87bf0922062440c8a0514fe18e40c394e710fa220480a890108ce2f5207ac155060e081c0ef40ad810206ac00c81e50bd6138ca5884e1099e47bc96992f90d2202b4183830901ea2cc43cf88c10c1e3c3c417883505b103d600c84e32962136c270842d0b7603d4213935081eb18f4320902f01ea32043a58c3f15763292056c081035600640f285eb09c652c4270869116621e7c09288c1105e20e405641258c7618fc056c1ab010200e41df8081182e02b40d5801903ca020460b85eb09c652c4598877702ee20ea056c125015905de40184270032020427081ab0bd6079434883d728221d2c4604125835600642d3808103ca17ac27194b1166213848f792d325f21a44216842702620a9c09283d7061a3ac4120902e824b46e44ec40ad815a049421388350356020401c86911236085ca0886411181049604081ab003207942f584e3296202b440c84db09c2133c381842d084e085c32081ff0b6216dc2e0860f091e1f4c5a086ef282a266a056c081035600640f285eb09c652c459884e1007208348a680ad10761d9c8bf81250aa905ce6a88d4b0af63502092c20d04060b7a056c0810356083401c914d003207942f584e3296247bc34888351006109c10185ed282212b432588c1206654246214081835602043cc80ad012620240d585eb01021b4c00c8713100602c441b81e50d2210b4112830f0cda05cc0928455166205dc1c784c682ef45d45ab41258996134c7938dd3024a44da0b9c5eb003216ac32085bd0b722f2c598874b09a63bbc366940b227e125a056cf770103109c2168509035600640f28093085614646198713100620d44158809106e1a442958f0302ee134c793815502e6020418580651e16075c8f6408182aa05dc05b831d0f2a13ec28485191866077c00880ad095a085c0d2814501020e543fb4173885a14640498803186600640d581e5101214ac78181771e4e055426984cb0bd610ac38980b1106a20ac41b869102e60c3c79c81dd0cda07b46cd9055226d07b612080b7085610b428c82170b4247c43a382a70d9a07b43fb80b70a6e149458a41ed8c4234f46ef82bd1bfd05de22a81771661024e21381ab01263b7c2038335003207b4185849b0032024c26e842d0356463c6198f310a323c3c0f6839b080e0c2418384d31076084c10581df015a0b162848963058a268a1cdc82f1e62074c378946483db06ac2038335085a024c76f80410032134c26584dd067607941cd8f3103a618748c786f1186614642be81cd02aa0c740ee8f3903b20f4c418914b0b5e16fc80087bd1dde2cc46cd807f042e051406c83df0fee46b421081ed14fe29ec5414421911621fc82c43df93e228c40338a3a87a710b441d82132a3a10821cdc1ab080e10b4049801909ba20bc3bb88390ece1c4429e839b07a650441ef8c330afa075c8dc850887bf006438882b2873710b40d58407012620bc3bb88390ece14f476f801909a6137419d8335063e0794187934d0736169c1ef80af13fa0514800853087bf00541068011034a00640ee842d0e0630cc28c83d728461f4c09382a723fe171c2848aef282a26921cdc0190e22137426981dd0c52132c20883df284603e41cd87c111910e6e528874d1dbe093c13e85090fee14fc1cd8dfb2b3a37fc3398b81128e1bac24a439b857a34bc69e8d390736344a29fcddb1ba236d46ef8dc707370d6c1cd43df83ba3b7c1ef853f20023bbc092845922e621a424b453d80321c4419a8edf008214f4187830d269a005c23082410d6e0a9c2e1807b23e2012c87c82168a7b006426983d310ea50446198f2702aa077c27dc1f5040e11e628489630ae1108627d8508812706ac00c840708aa0cec0f2842d166212d42b1842d0356101c19d801903ca115459884b5084211e41e18407035610b419d801903ca115459884b50842) (ReplayFast.packedGroup 6 0x87c05182ab003a34ec06381b1040e20d4aac8cab195a05640b0815f03522cc456f807719e618ac57b855f11b24a440ad88ed012603820d8c20d040e20d43a6955903da0f7c2a9401d81fe104405c812102620b3c6ad8cf3115e0114138888505ce0784459801d03522162051c0ff0856389c2168dfd0e9a10446ee840f024204e40988d5b1c8a33cc051804504e20b9c45988b1125a217c06f84f31ca21db432a8e4a830f109c2158e27106a10b43a69559035606bc716859f03de14c4293813901522b7c3cd803701aa0c14315927309c905d605b883105762cca0b7c2bd1ca5015e2bf8057297102fe510918e815b232410b409394d647c2045c68d1e2a02b48de92bf058e1bd440290ed0e4a061c0b7808b21b61ecc3be87770ece055c75880bf0f1e2c1c01f889926aa3d240bd8ab51dc5022e0568805011605bc0498427208105be78a80ad1eee46f20abc77d0916139a045cf15015a46f437a868d100a1c9487682c7257e1df40458465160e51340ba8f15015a20148de86f521da1df43bb808b08ca2c1c0b7897081173c5405691bd0dea2014876877d0d1a1c9416392bf01162c1ca26815702eb16247954157811602b478a91bd0dea20148768777249e055c17c816f055209dc0048aa482df3c5405691bd1dee06f4922408b830e022c0abc34502ad022e0c3808b02de02b478a91bd0dea20148768777249e0be413b8174830f3c5405691bd0dea2014876877d0d1a1c9416392bf0b161624a268f2a82eb3c5405691bd0dea201487687771442022c10d816f055216020b7cf15015a46f437a880521da28842f1408b9e2a02b48de86f502de022c92282b482df3c5405691bd0dea2014876868d0e4a51548114117938211cc91640f18152029c4e084731ea102b640280ad1e2a1a3460b872321da3cec2c989c108e6138427186f1022e48b473580f10f52210a078c14f1e2a084c1078f4d27720d149bf8209243a20f4a4c813126c64c241cb40ad900a3c5460b89c108e607540d8868d0e4a138451087670eee1df48ac90db067e0d142c282290c1a02b40b787cb107e4c040c380f0815b1a3440281d50e4a3c543d387a9015905be0b7817508e6270401b904d205e029413086b50d66123c8939317034203c410d4261a43a11cc35b82a10b8212ac1cb80f1084e07fa114c8050d1a075439284e3006e3c547a88e6b245a053c3d48017015b11843348a21100a1a3486d883f0b0a40f42e2805901590756402868d0cd61bc43888e930b121eca0d8c8050d1a1c9427184cf1e2a305c23989c1006e19b43c88e6b245a183c0a780170f5206c41a281bf11d106c64028c171e2a1a3439284cf08e6138c4e0866d0f22183c735877714421dac3b38159107e38641ee81b117fa100c95c82470012362454f82fb161106c60fb9498835b0bdc2394195824604cc419417f92223522066c17b22f901b601c91ef225a08a433c8231201e093c72786650cde033414690d704f23894678813702fe01b48a68d5882ff069c0d48d83201245940bc406d9c9638fc09b8dc1008e00840368e431d7237047258ddb0dce028c0bf81951c9a1da494d889f1152211c4848619028e1e341dc831b1c3506563ba826082ff376c0518e4b0dce38d41ad8d1b113e22a442382ad028e0ee418d9234819b19e48078e3f23de392c01c8229049e37ec0668e4302fe04840988d5912e233c401082e124da3d9a0bfd1ef0cf2392c6fd82bf11fe376a066c67923de392c6fd82bf1bb604e447f40b38362364c3c380b301a6288421181b1043608740ca86411b260bc41619165035a00ec26f80cd229a029c73581ff03aa10a41e3817e83ab02cc0d6803b1442108c0d8821b229a20441998882835b06c444180b301a62884211821d0436364c0ea88f7056207f440882cd035a0cce2f188b702122322166c883043a364c1788737053614e445b849307fe2242158c0b301a6416c21181b11b260bc4510821b22ca235c052914d220a074421484b1107d06c605980a9220a10a48b281ad06ca034c51084231e9606c42a38a19220106c605980d3015238bc82d82b50cc644142148f4b079a3e348b281ad06ca033401d81b31442108c0d882f10f1220fc25e935e836302cc06980a91c5e416c15a866b220a10a47a583cd1f1a45940d6836514421e9c21181b10f1220fc22285c30b7e495c39083af03fe08620d8c0b301a602a4717905b220a10a47a59165035a0d945108423107e12c41d7844b043105fe21481ad0f2e17dc18d40b3944248bc8ba840b084606c419982cd02fe489c1589097227a02cc19b883f1ba6491446b821a866f45e42fa417f8362108c19984a302fe0cdc91783cd02a238b48ba82f1043a086c3b987850f0e06540e888d70a562d3439a804b054905fe91784230666128c1e683cf036205447169175081612c441f905b1ba605fc3c2878709ea00fc018849300120fbc4c944b1a4ae2f42251d0411d2e20fc5fe821a8667108c917833305620f0c29884a303610ffe23789ba866706c42118e2d05e248bc19983ff0a623d0c2f1878505490ffe1d083a909610cce9178015066614c40d8842309450cce1e18e0505650c5615882b3002a38120d8ce2d084606b437982f1085248bc8ba840b043a086c0ca83af07522b7c8618315284e0f3c1e690f90c1e02bc76a8f5907fe))))) (q (q (q (ReplayFast.packedGroup 6 0x137c26683e9079638da092c55f00da36bc0718cf301e603ec6c984bb0eda39446fe8267003a39140908d5b22fe13cc0048aa881f704dc079c0e901c633cc0368daf0abe3914510874d01fe38b43b987851ca2392c34e846f04de19dc05186c1034e052a074c06d1b5e038c6798a21003a03a471682ed0f0a392c137858081d307ac036855f1c8a12bc3a680ff01d2364c0908d5b09761db472884f3000e219447d84a70a8103a60718cf300da36bc2af8e4514421dcc17681230f0a39448bf8d5b1c9613cc13784a71581038e09e806d01c304c4716406d8b4e157c7228a21095e1d3407f80e119e601b42e58edf1c824e5c010846b24f629c40518e4b0cc219bc0d385e7283e370c3fd83a3048d01b60708cf30b4e157c7228a21095e03fc12782ed1bfa038c00e80a3034e01b40748e4108d6507c0008e4b10aa1db413f8f191ca24f146e140e98abe0bb406580c901e6137c77788db01d212b2079d3450daa3cb4771940b02d63d22074c2ed144240ac46d883f0fd60c2a071c2ed01c2157c6558cad081e4e5c46c8309204601043c49345295a18ac1d640e18b4e2884070808901450386019855f02621b1a05ec25b04ea370ca578e4a80db069c2af84af01fe403c38e85cb1c824e5c679824f283e01b2051c01d04310276019856b04fa1984116401d8822024c216842b1bfa389c2138e37013a203441880a31ca2007469d840f1c5a02f4599806515d60d5c1ad8e1d1b863c0479b893b1ca6356c725810304e63cf479740bd9c6e37f472882dd05ae079449d8c571b8633cc1ad8f3511462294466885b07e61f6c1dc846515360aca00ec427085a37f404e882b106200746c98039017a1e9c3e380e105ba067c4cd40e1813a10b400e8d930072109c05e87a70f8e024c0ba40bd803a37742168dfd0146394404e882b1062024c09081390262356c7228cf30eb214b459983b9033d007615584271c6e10ac71380e106ae38740d5821f11fe028c04e880d085a37f40498411017a24ec0f2801c81c3028c04e842701521cec41285af0b86072ca328e51106210b46fe809315d60b743ac8e450272251c10b40bd9c6e37f47288dc304b20d6c79a8f4b11460ee446683f2814702f42158e27084e38dc0518dc306b62bb205ec0bd084e028c04e881f105620c4215809301e601943f483790702085c59981ab0b8206740d18139007240bc00b8e45176e2c9c28d8b1e817b10ac71384271c6e028c6e1835b085a37f412c809d101a10442078ed51ab6346c45188cd07e60ee491340a3813a206c4158831084e10b40498cab195a1ac405180bd081e38b476a86fb1da643049138f792ac63cac00a90310c56410406d8124817b02f4051809d103610b46fe8093195632b47c68d931276392c3b08e4509b204e42ee40bd81262cea051c09d105620c4213842d0126028c59980651ef2103c6c992cf00721f1c0cf40a3813a20c421680a31a76103c1268f78814710b404995651f1a39146c983831276392a04ec42d012602dc07180fb013a50f42078d932aca39141c1867f1c95027607d80e3085a37f404980b705ae0b742138e370856389c6e1835b0146034cab28121026239146ad8cf30706012468d8e4b113e229444a8863013a36bc14f8681247a394a04ec03901aa02744a78746814710ac71384271c6e0d6c07d80e3014610b46fe8093016e0b5c16e8d3b081e38b40708ed50df603a46ad80bd0092346c452886301be13c428d87411c8a1a9409f85671c9633cc2328b8a81f7038c051842d1bfa024c05b82d705ba10ac7138e5103ca1d6472295651a7638b40708c57025e33cc6ad809f008a03ec6e18463114a216c43187db01be11944ee40fb885a24ec71640e3812602dc2138e37085a37f421584af01c634ec2078e2d01c203a472881e50eb21a2c722855927fa038c0708093016e10b46fe842b084e38dc2578d3b081e38b40748e510eb239142a480a31c4e370c1ad862100ca2b9c3958af081d337f416b82dd1c4e3b54a1e86fb1ab6370c04f804906b6346c452886301be13c43a086a51c961d84722813f19e60a9c76f837a81c3024c05b842d1bfa0b74051842701c1038e051842d1bfa024c05b82dd084e38dc0718e510eb203a2071c0a3085a37f404980b705ba109c71b80e31c961d84074ce45027215c2071c0930e8e1a940518093085a038c26c854310763a1c39f83da81c71a94051809301c618bc41d40e38942139434480e3024243cc36b40e3894203ec27240a3812602dc2168dfd195632b432782130416194c94a87590706394472586a5014603a407190ab01f7241c07d40e38f4e3acc3a084a51e72038c17f40e981d2236475940a38426034ca7d8d3a812720bc3a69559084e024c05180e18ae238da051c0a319e6024c2168dfd0e9a55640608d3b01a60e2c0178d5b13d6042c72284d90a8e155c26a84fd0406071447981f10311028e049842d1bfa028c0608113020e34ec7228d5b01a6151c50c40a381261d34aac899b0126109c71b882f0939024e2158e27085a37f43a6841101fe061c10f80a3055600740498d85007a3c5472980e119e60c241388e5105ce22cc496884b1e5e4acc7258dc30d1609fc11640e1814603fc2168dfd0e9a1044093813f18ae356c3c48e4b25d6370c13e8924812720bc0c3874d085a37f42158e27084e) (ReplayFast.packedGroup 6 0x37472240e380261aac12492f51276004422840a38eb24c8c722406d8076356c0248dfd000a394494d88a510b6218c036875903ca3914071927b027e028a071ce45052e037609c80a399e600ec6ad80ff1a76027c964801d252a03740d389ec80db37f401d8d5b000a394494d8f19116203fc00482e6800b004c0028dc32b5a24ecad680051b8637f401d80131c96007433d8cf300da051420790c10a9e15247798e4108da2c0c16d8b1680db007400981391c8a1d84260400580da1a9401d8d5b0092004c07f8005027234ec207809f0df6028c42a885f0e91028e0368005027238b469d813f19e6006c6fe825b0076356c0098f6708ca1cfa002c06d0d4a00ec0098005028a38b414b8f62800b00147c68d9280df1a1c3b540059bfa04c4679825b003a01b4352803b1ab608cc00980ff0cf248e4345927b1c4e008416d806f000a36140d48165067a210441e90a506e50016345825b0076356c02480131e2a0cec7298e1d06b208d444f88a51172216ca91800524463d9a037c31f1bfa33cc12d8233104638dc1ad8d1b1146230c1cc81a91b0a4694572406d9c9601b46798dfd0076356c07f813f1c8a0024399406d9bfa00ec6ad8cb7114a218c42d825d009203fc02f806d1a760514716809f290e4a2496480dd08ca39040d381eb1de61574051406d8076356c65b88a7121e097434f80ff027239145a9876108de361408a86c11b5e19cc78a8e52807704bc01d404f84b6011c44e403b825a39146fe803b1ca21d64010c01d004100ee09681211daa103a010c4c1002701b4010804f19e6004c720806f01e6391423580fb1bfa0bbca6084930076048c69d84b900122e9201dc02101c601bc07d8dfd1e4239441248013009e03cca60849319e63904722846b1ab61ce401d41259dd6377207dc0f300de008407192cb05a20f92079c0131c82013c67987831c961e1c3b88dfd1ca21c3c0978d5a80df004c720804f19e6008402a8d5b00de1e0c72587870ee203ec6fe406f809e008402a806f028a01b496740e984ea099c725927b1b5d01be0278cf300263904722846b004201546ad805b0f0a1dcc2498e51127200ee2798b148027013c679802101c601b43a680ff01d2004c725803b1dbe048c09d8daf1ab6391400f826f0cee0114237806f10ba243c360869b259e092201dc0130042038c079803b07c903ce027801301d20084036805b00b203cc2b28ef31b2644843318ee681e732b407984bb1b2503ce7798919080e3d0201dc13901d1004e01080e325961e0c074803b0f0a37f43b68e51024e11dc2418e45009e33cc01080e3002601542888d5b09e632ac6568c6d15221c241388e2681d3013c01080e301e603a47258785295e0512079c06d0aca3bcc3c38e2c81d3008407180e91ab63b7c9de922e81d3013c6798e4508de34ec00d802101c61d3407f80451dbe36bc917826f0cee24940378e5110ba1a74a83404f827a04fc0748021009e038c965878881d3008402780e31e4100866e1802119e604c40748e4101e6038c76f8e2c81e701b46e1802119e603a47208e2b1c96038c099812902823b7c6ad8e451b5e48bc12b91750ee6394428792c081d3370c0108cf301d204f4725802119e637f407986750e9a2eba074cdc3004233cc03680e90f0a364c8918e2c81d3370c0108c5719e50086010825b04c637f43c28e4a8043038c036802101d211940928e411de6049c725846f1c8a1e1c095c1391c59049e0368ef32a2e1372092c74d01fe073c2358e4b0f063912010c021003e390476f8dae81d3011c071874d01fe01bc42e890f01d2392c0e793190bce1b247208daf0ce601044938e5306862fd4a3c40e98f0a03fc6fe86110295038e03680ff049e0bb46fe80e31b5e38b40748e4b0da21b543c191211c8a3904341802d024a33cc23581211ab601147b3845310aa215c78c88df086615e409382891b864f140a54127863e389c66291850b3d049617680e301c103a617680e31c5a04c435c80e91ab60bb40718e2d1b2602a46fe806d19e612ec7c685651ca21c3c7208ed7224103a61768a1f01c70bb4036874d01fe049c67980e91c96038c13d81611b8503a60938cf305da03a42078d3b1bfa093c03680ff0daa09fc7798dc31c821e0c722814508d63b543ed8e5128da2152071c12719e60bb4074840f1bfa01b435c82a701c6356c0a285651de60c24092412785da03a42078dfd0e9a03fc13e82971b86392c00492eb1ab63b54095878881e7049c6ad40e981d204c467940e981e603a472040f38012057c176806d0e9a03fc77984651c9637f412782e72a3222ca074c02102be392c236800905da37f4127874d01fe03cc0748d5a82c3017c725824f04661a7c0e7891d054e39044538ef3201e243c23283430d8219cc729415f85da37f4127806d01fe1b5462b827f2a2e33cc6e18e41008e00843b687831ca239149e2846b1f15052e3b68e50824b390407dc70f1ca103ce17392831ecd03a6176806d01d2103c6c9803921d103a61768dfd049e1d3407f8ed51ca2038c6e18905024e33ca071ced505da0484097843f1c5901b607f8a210abe39140368daf01c633cc00f80e901e6028c0d380fb1bfa364c13384bb0eda049436a81211ca200743a68cab195a356c8bf804509e601ac380885510b611ac42f890d116a3904003865b05ce)) (q (ReplayFast.packedGroup 6 0x1cd4a5790971e6e45d428590310b5a44149b0801d09ee02da010c00705a238b46d782671c8a044c00f80130c2211ac8848e40800f36bc010802d1bfa364c04f8cf3003e099c0278dfd1c8a1d646ad80a9000e037471380451b86030c37182b4808b37f472287591ab613cc083872900260114a0b80d2808b276c65e8984800f39142798107008a1ca4009806b10aa217c00381eb132e45d4a38404f9ab600b46fe809f19e6041c6d78267003e01140108d930152004c06f81a7009e01ac6e18857112a03440518e411c4e1a0c11180c5865a031206fcd5b005a37f404f8cf3020e36bc133801f008a00846c980a9002625a40688e410d061c3c72580dd1c4e028c6e1928f0c22387c44f846511be441472080131b0a058c4cc8435165e12bc3c1856e81bb004c0d480c5a20a3612051c02d1bfa356c04f8cf30042004c6c980d11c821c3c72581071b5e099c14480a30f062622051c0130e9a10ac45d403b805e00ea04fc021005e00b401dc01313d500b6394803b19e610b40108d5b08ce00b41278283053a39148c38dc301861b8c3758124805b00ec67980211ab636bc009801d01a6544c23386f3095e390412782831c4e00b43418dc32536387c44f831f065a167c46f8d850b3615e421a403b8042356c6d78013003e10b4178916501a6093c257809f0076544c7258e410cee1a7423693ff24fd00ee12782851b864a6c44f889511be071c01d8e411b0a1a0c21a8037044615e45e0409f9ab61ca40098e45282e04242798009137d00ee127829b050a071c7138dc31c820cb491040219b5e38b401d802080d3004c2a54049885a0bc201dce2d004f004c1f340219ab634ec04f87290026391408284f3004233cc01d8e4b230e009c72080350092389c13680e31b860a0c2188984809300d40098cab195a0a640268431130a095c6e18def090a4b1201dc02119e6004c6ad8d3b1c8a04142798025013e1ca414e8d951b860124071825301be389c43088e1109200ec72084e90972273c21a843102ba00c46c2403b890e18ca010cd5b1c8a13cc69d8105013e1ca40108e4b00d21a2401d84650f0a409c6e1825501c501a66ad8d3b1c8a04140098e4109d253f425c8e9b139d00ee72286890076093c12a8f3f1b8500ee6ad84f30e52004c0718dc3050a260c97a40218cee1a743aa826f08de1b6a009c0690146392c01d8d5b01ba33cc02280ff000a050c72280211a7611bca43885510be027c06f80dd19e600ec6ad80211a7601a40518e4b000a050c722846f290e215478c8045005636bc01280ff0cee114c18f8013003a0bcc9178cab195a13c42798e5121823ad46e182a50d5a1abc0dd81b906aa0eca034c0a31c9600ac6d7800504de01a2051c021005648bc6d78005002632ac65680c50cc2198c34380e119e603cc6e18285048e0924008805b0572028c1358e2706d21c241b390410dbe3a5c2ed83bc81470314002803b004200ac0708cf30d1239043378d3b1b5e00940518d5a81e7001401d8d5b004234ec0158daf004a031433786891c82038467982550147028c23584b92922521a070c02b1b5e00ec6ad80211a76027c00280ff028236547228dc301e6394407180e111a103ce01d8d5b000a36546e18049028239140628689081a0a74720866f004234ec0158daf004a48bc00980ff045e214c27884b9013e2c8406f886111c239fc58f883105e5038606286891c82008469d80050282391425c840d0076356c39484f316364cf431940c5804200ac917800500263dc46e180c5049e038472886a507623ad436786d681c300ec6ad80211a76027c00280ff01c1031600280690076356c00980051ee2370c0158daf004234ec04f80ff04aa031472880e181c6028a062c013114100ae06e8cf3004234ec07f802b1b86031434b868b1c824a24725402b8056001413c842d05d503160108d3b01ba33cc00d803b1ab601140708d85007a00ac00280ff045a3c54118828d0522394c18f833b1c4e392c70e80c50d3e19cc1ac878d1c8208ec364889f08ca23bc78f8eee81c7012425440e1800a038413c8013085a0bca070c0050146370c06e8cf3000a10b400980ff05e60a445a98e4a81bb04f4002402b800a00ac034c13d19e500ae0158e4b0d16093c00980dd1b86097c713956f1b0a01a42bc80e11ca615ec76f8e4081c30d0c32640698056392c345824f01ba370c12f8e272ade36140108d3b003600ec6ad8045013e001476f94c7205a390418f83351ca638740a4884510e22374a5380691e8d0376345801325e900ae02f824f0076356c00286b904c61fec6e18efd00563772051c1431c8901b619a824480573b7c8168ceb1c82394c6c2857b0056052470e83350c05008609b8005802603fc6fe80051ca2028c12780211b8603740368daf1b26038467982a3003e184423280a915360ad2070c0e100db028c127802100da370a06ec0211b86028c12780f2804300840518dfd000a39443ac81e51c8a09fc09540a39bfa001400980a31c96079454a826904ba09d41398daf1b8633cc71395630066198408a40a39bfa0014728801301c6370c06e8cf301f6094412c8daf1c4e1a2c01980a3022b187c26040fb81ba33cc6fe80051ca2004c54a87591c8a04d4079c06d1c59037601d8d5b009237f40028e510026017c12d92b3152a22943ac885b10c6) (q (ReplayFast.packedGroup 6 0xe0108e451b86000c6fe8759003e006c0148cf3120a104403440299b86000c00f8dfd004239143ac80070e52004c62b87891339007e6fe80211c8a001c009811102161a8c69d914d1ab5000e009802d0052007c67980211c8a006c00382911c9639ec23780351ab6030c07186570006179a01ac0211c8a007c67980070522392c2378029006a2e2c69d4035800e00a400f8cf3004239141488e7b1c96073c72080411efd00a600f8cf300423914003810f021234ec6ad80391efd007e0038013003d009e00d80070026009c6fe827912fd009e0108e450036001c394801305a21d644bf843f133900860148cf3004e37f4010810d1a76041c6ad80070072004c8a64029803a001c0138035081e00a40098033229900a60138035081e001c0198dfd0036004c6558cad0052370c13e867d258a24cc14381a708ca12047258e271c8219d494f892f118602746b58355063e0e72014cd5b1bfa377400d80070e52004c11986a11da2227c453802918ae22e4454890f0526392c0f286191c4e0ee47978e531e2a046c76d8d85063e38741ac81490606196411c4035800e00cc0138dfd0e52315c72581e50d3a00d4149827d1c4e370c0228d5b008e394c79789291e3208dca9c8e371c3a0f0c84b4047800e00cc62b8e4b0526389c13e8dc3008a356c02590fb00263c54789833d219e5522022c007196e227c45388b9121e3cbc7298f151e26361418f833d1c3a0d640a483030cb22eba01ac0271bfa006c009802985aa25fa00fc28f0059006e014824f1bfa007c00d80e919e5006e003801f007237f400d8d5b049e1ca400980350cfa02646e1825d1c9612347228431132d00d601a8e270392093c0098007003e00e40268dfd195632b40228e4b04ba37bc6e14045849e001c93d801e806b37f4127827304e20964725804519e5007e6fe824f003e33cc01a8e2704e609647258045a59a370a01ac007003e33cc00d8d5b1bfa34ec08193c71a76093c009929119d63b7c782845b13322bdc00e8560803f006c6ad8dfd1a76040c1278007002609c413a825b1c4e392c6e1868b045a08ac169800b14c60e7c4c9401b849e007c679801b017a37f200dc24f0026006c00e94f08037007c6798007006a34ec00d824f0026392c3fd82631b863bf478e81fb00da37743308e1d07a24a2c37580a1264a26441568d8500c621b44554035849e004c01a802d1bf900d601c80a5049e004c6558cad04e209d412d8e271c96370c34593cd00aa298c30b86ab2ade0db41b590d50dba46d475b88f7019d007e003801f0e52004c052824f009600cc04a811f26aa475a00fc24f000e004c6558cad003e34ec0038035008a093c009842d1c8a00cc97e804b012a070c4378e4b090e390427484b9158d0116009824f00664bf402580950bbe32ac6568dfd081e43ec0c98def1b86097462b8e4a806b004c127800700664bf402580950bbe32ac656848d08fa392c0148dfd04e609747138dc30e12417a014c24f0026012200fcf1d0e62417a003c0291c5a001c009801f0f4e4c7200fc00703ea00a400383d91c5a364c00f8cab195a38bcacd956480630e2c6794029804e007a012c5152529007e009801f19e60094014842d0de500a600f8cf3007638b2012c0071b5e389c012826504da094c6fe8e4b1ed2370a012c007003e33cc7138047009636bc00980251b0a00a40188045009e3dd41118e530d0639042439265006a02542c38583053a0fda027c01f19e6001c1458dc31b5e224c78c8f5b06c101160188daf004a36140148007003e33cc71380470096391439480131c96461c33b869d29462b7c44b889b06a621cc48786c108ca11a472080350d26113c88a90fb0af2069c0a38168806336bc0128d850052001c00f8cf31c4e011c7228729002648bc0178495028e01c472591870cee1a74a518adf112e226c1a98873121e1b042328469222239040d38693089e15e40b440259c4e007c6798013009e392c022889300d6007c6798031000e011c025828b21f6370c0a381511c3a0d6479a889f004a22e49714045809e392c00f8cf30062001c713804700963c64038828b21f6370c56f80311c4e001c0098045067e38740b5953925fa0a746fe4071802601ae6c9842d053a0bc2022c04b115a0112027c007003e33cc71380471c8a36bc33b869d0eaa47a4012cdaf044600941c58d3a808f012c6d7859f065a36140188151008b43ec24a922e803f391400f8d3b021e0082016c01d05e10086009801d0a95007e72280211bfa00b40228cad000e32ac84b8729002602bc8ba951d03b20eb47b48dc3008e36bc12a801f0f4e2d7c07b8e41228e1a0c23586331c4e0374038885510ae3c6444a8f5b044638dc18f90c30b3d01166d780071ed2370c12a801f0026377491780a5008a0374713829b0091011695988a510b61bac023807100d6148c29d8698805b00846fe8daf003e391400387290026392c8c386770d3a09bc23786c11256225446f94a3063e10b4178802d245e066c0528dc305020314713402d885a392c0098cab195a02bc7ac909705ee45d4331866b016654740ec83ad100e1eec2bc858707263902010c05f1c8a001c6d7872900260b44089875904ce364c0108e4b0f1226244e582a30e6a45d48a34021800e0b441ec8e2d1b2639143ac805f0e52004c0108dc32876) (ReplayFast.packedGroup 6 0x6c8de80250aba20a41cd84a1025a2502012c02d003646f41798025003e25140188803100a008438d8713000203f4107902b03a200bc1d78841089e22b41a585e5207a0d3c517836f00760804014403b8e361c4c31786d920f219b41208016804b00842ac801f128a46f401888030e26006c00080fd05e60234249823d1e4e00949aa839b105228bc4db876f077611649c88498804b00c40108559003e006c8de82f3011a124c2658001031e00941a783bb005b088410c4025978a115c8018214803f00c440280210036000401d801f0d4a44749a4829b24d21d1445683530942115c92380e70bc9007e01d80311006201401087130036000400f93490ef64d5414d834b1d0a4e44016830f07360094014401f803600ec00f82f2805b15647b9871b01fa032c06481330246011442888c0803f1aa4018803b1ee6200c4028021000218bc14d829d115a0d4c01684e1003e40ba016c031100a000401d829b069622b4389866922da0084354881d00360e6c01f8047009200b201fc6a70cd21974802831c805b00c4389866922da00ec14d80210d52207400d8047005a00fc014404980420004018880500760a6c456902f007e00a44a283530e36006c07e819903824cc2016c02d073500fe010800100622014456902f128a0d4c401871b003603f4317907520f2005c8268171007e06942f293310bc220a41cd4047800200c4402803b05360d4c01088030036011c26984fb20560122023c00b000200c4402803b05360d4c14e80211ee618bc096883324e23fdc7cc401f8016048c0ca805d1fee007a01dc03110062014010801b000203f48de8473007603c40658f51006a40bc5f180450dbe4d248f882410d361a9435486a7053e2efc0f183af0742077c023817b00930e5410c4047849e46f407f8351078a452c05b8121001210946ef8d5d02322c443748ae4808b20140658803006a40bc5f184e10e263ff40228f49277201e4248890b06a2176c42080470c8a44741da87e703bd011e03c8f4922da0a241d086d903c610247eb403581fa053c01a404581fa01f40b580358e2a0d42017c08927a10086010865300360e3c414801b0c5e00c44018035098217bc402800101fa13840278045035a3d4473581b305ee492c67281f500122cc40178992808b48b41028c62806b20a40188803100a006c00080fd0c5e00d417b91bd08e600ec08b80f122ca3d441a882f7237a03e40ef84c103660c1c1e285ef1bea1d8c3e24035905200c440187130036000407e8545006a0bdc3a191bd08e603c4356845d004e4abc328882c806b00c4401862f00ad00c600d8d93052a48ba00dc7190586364c9178a210e9a000407e862f095e1fcc01a87730f0a220c21c8891003619c4372870d126a24dc49688f9006202cc10d82f1100201241278e6b099a1bb41c689708063364c91780ff0266048c45b881108de52aa013c4a1176900060138001006202dc38c85f3026e364a018cadf000200c432183c080631d34018402795be009c000862f008e1c644028803008a013402885ef016d01466cc877926ed011602387190089013e6588840809b045c8de4047804e011c510821b008e28840138220809319047358704808f364c022c02705ed00ee8de84db1b2500d638c87871b2500c601380011081009e0138ade805f04240b94027835e201421580810651000641587df104e18bc00091bd1b2603c423987130e3640f4012802f004e201456f80cb09c218fc7a8803103be05e42d08327078a0c649a7882480631c540a78326804f0094013402f804a009c00091bd1b261f7c07880cb004a1c4c38d84e108e618fc7a884db104e00bc201936307a21f1c0ed831317363a14352925108e20edc03e8534805f364ca4c8d17100a107a014c409149a24fa000c8290442209c17b8137000220a410c8adf245e00a42e988270012201485a91bf0f020e4424b8e651fae0f741ae4029826e48bc0df88050b222cc456f8167074e516a000c001005214a4017402d998200a641482188003209c17983a9033200bc0448001050a08fc09b922f1d0a00a40168805216a12da016ce850aea08043ef88270c7e18bc0288adb098e40cc8658f2728ca124c0e083748053100caa24001805e04dc41382f307521f349978403005e06641bf922f0e26000433480291db200b2000c2f30752174c917819906fe0224152932f041e069c12780ff00de4d242328ef10ab607f416089670fe2000442a88571e32225494d86811b1900be41382f6805b2b7c85a832707520c5a014c6610cd202ea013c8290435009641482208043088410d401f829a06140bd40138f061f02003c5df0ad1000e00e8069000639440098cab000e37f400e801f00421dc40128d5b020e040c6798d3b005e009c32f8e4b0e6e087410d8e27036e07140f58273097e0b941f8808f00f615b44a18ead09ad009e0038dfd004a356c0818d3b020e00ec67940258006394476a801f0026000c72880210ee2476c003840f09aa52146e18501095e00941bd811f19e5009600f801300063944010877123b6132426c85010ada00746558cad0d4a11ec244821b03ea07e47508eb28043009400fc0071bfa39140888d3b0216356c08980308037000c3b98e50800f10b40018e5100261dcc17b40038026001c001801b003e09e4024401b804e)))) (q (q (ReplayFast.packedGroup 6 0xff2023c5af2002031c5f840439bfe0b2c69e4033805202da018c42d004300cc01880211662403ca2193eb096a1e6422d402180662b7c0188b31201e010c00e842b0f6e0082021d31f1e06003421587b707a6054a018c0430066403c000842b16d6011c00e804f00ca0c4456f83c1105e0d8c1c38031012205e2027c043003a011c2158b6b1e021e9456f803182de0cc401882cb1ae1011e021842b16d600740248adf00420c8c78a8d710596340a021c033201e000400c931f065618ac2ca861d06c6109c0ab83d080670004019842701021e641e8403381620004207842b008e0774851883501da428c7898033001617ec3f2942b081e0f241e6860109fe35e402193031e56199caa84047881e00043f2900f008e0fd41ea804f27d60132027c62d13fa35e2026cb311d96116a023c0010fca403c21383d51e023a5c3168b3127d6116a022c2cb000500c6171816e804b000c6b482bf1ae1003e00186c51a6d000621380250002011c02240018002109c02280251e9600d403291ed00020114032800f00990096007804500ca0094000842d084e103c01c804f00620136417804c809f0efc10381a10df10116027882f085a000402284270aa2003c0cf8474809f0004007819f009b2ccc0148b36808b3d2c18a800f084e10ac216800116d6011400e803500920d5c5758029033e2e0a024cd2905963792022c00f033e00042138035105e11d201fc7b116f60d5c694402d9662116c77789190aae258c4f040298e0e007200ac35b2b3a0b2c689400f804a10b400080b1001e3b6c014872728be089c112802d1e9600ec40a80150a0900ee822880b1662495422d402d8052109c21680010aa200fc014842d0002109c2a8882b08e900a60008025001e3b6c85180b11056109c216806500ea08940168029006347b42a8402d9056019403a8f4b00ca0004012800f1db6428c4158835016e02c4213842b085a089c112833b0fc200a4016943d127647b4361402d816213bc259925510163ffc3f1844f2556006c10b4029840e06840ff841b229a103a007c82b004a00042168427001e00f478a90a3007600b420783bf005200c403284a703122f343974031a3da07fc0d0847480530094007803d085a0004016840f077e02e401d8f1521460564415842703c2220443f9015122a00c48f68207040649e40ff80d300524ee40c181a11ffa24f44a3901f16e900c603281891f922f3408e402d801e00940008031005a062489e9044805b011401d882b106a02dc0128427085a47b410388ff005200b4023c1a10835011601d882b106a02dc012804523da081c47f8046806300f40184047885a47b410381e92ae226d2022c03b00ca00fe25391b8807710b400084270aa200940078f1500760adca3e86670cd6063486f8034807710b400084270aa202a401ac01d28260b2c69940318d7a4a1a007c82b004a10ac007803100ca129c0c48bcd131e1ebc1a64031885a0004215882b00ea0d340188957100e109c207803523da19043d54035881e32743d540319e962004403882b084e10b400086e10aa247b41038641068d0096216800106ed003e000831f085a10ac0078d931c5a0b2497381ab06420ca40548f7b1f02441422a947d0cd60e2409c858b11ed003e215842d003a0c7c807800f04623c4c33280251db20c6c7838015081e506c06a802f860245ec5984025863e003c11886631e2600847bd941b0b660afc6e883251b9900865b5816f0b660c941658d28801f0c7c006800f007200f42078b6b056e19ac18d8c770596252a000c001063e10b42158081003e00848f78024803f0c84045832880030004017801f105e00d4012cf77003e1df400c8711105e1a440408427085610b428485191866067c0188475040e06841bc9303004a466423c40358e0602e40cf87f916722be48d58623110e25746a6401f8032007c01a84e109c620ec79886f103a6109c4128615273900d600f803f1e621bc4348942d275a074c213842d003220ec412939d0b5e18ac0f884d312061fdc210876103ad007e040842b085a007c01d8035007f067c599403b8d2250b430e8019069a403c195832e806b056401a4031833e47b200fcf310de21a440e9808108563c5c018834d02b2007c01a80b6803f006427184270c7e20942da801e806b1fe40cf8af90fae5294858402f810210ac21688e70116149a000c0190c5e10b4401802100023df443a8edd058e4afc06b40218856201435d882b016e0204213842d00321c6c38980b11eee00841038025006200bc28440318406081c32080811e2e05dc2b98154805f129c5cc8029005b251c97b876480530fb417e4025834203941be87c90cd900867bb8803100a0204213842b085a20ac4a480190c5e1c6c2848f17069a326c64e801fa45a006410684cf18c60324220401ba2da4c82000c01b0002007c2158081135d007e0d7801b80621c6c00d800100422014401801f004a136c27080cb019200bc014849300f2005a014c001003600c438d88051006009401480210c5e00b2017c0fd0aee00d4460402d8192032c26d80fd026e0484239924b118200d401681f7074a136c8fe402d83be16841d240298042009401884db003e200c402871b0036000407e86431052140c09b8121026211cc925925112de230401a80db0e8d009601880210e26) (ReplayFast.packedGroup 6 0xc4113800100261fb4306802d07a20f8418f83b90076001c216824f107600fc78a87b30af2085c0d3801d06e21df430d801112c61f1471c401d885610b42088b6b006a007402380431bce008c6bb40479a3a05b467e4043809234846b8802386ae008a00ec411003a0b2c024816d1a0500fe01882270002004c758803b10761b2c01685ff0c0a001c215842d069a085c00ac1c1082a06d435940078416080c000802d24120f4430d820b0002004c3f687d3005a0f4401883e1044a089c1019209085610b493c882121f216c40038f790ffe0a9c00a896480670e1c20c8d151a4a34ac1af92f6802b082c000802d208200ec0188203085610b441d80cd0ece07c421b8b6b006a10bc48b84a7098a00fa003c20b000243e42e185c1005a0f44018822700263ac401d842d000e50b4342877d0d6e09f401940118022001c000803100761c0c00987d307c2083410383df0ebe188c3fe895b1fea3f2459a4011800e000401683d10062089c01d942d0efa10b4820801902ae004c37e82b50022183430d87ed075600541018341086e4454019c101119100560038001005a0f440188227007650b43be842d00263ac4306861b0dfa0ad445e83e112c61f147198d53132e504a003c031044e00040098eb1005a0f44306861b0dfa0ad445e842d007601040198031044e00040098eb10d9610b43c48515005a0f4437e82b50fa641041f080070b82170c35b827d002a081c0ad804a802b00c41d58035085a2dac000802d07a2004c306861b07c20054001841d00920d5c4a34015885a011a003c031044e00040098eb10d9610b43c483ab005a0f4437e82b50022183430d94e520820f84112803b21f2001c47593450abe010c227911504fa41543cd8b41085a2dac0018035002a1f14524859715e1001e000802d07a2004c306861b21f21454018842d044e3ac43e985ff0c0a0f8402582170ad2001ca0586b30829012e01d8031063e083403b80c70ebe4edc38584c2802710b401883ab005a0004a72904107a20f84112822700760c7c8f283d514d60734303860103ba3ce40228ed31e563bdc333866b0082004c153805500b2016c28f80330f121f4428a85c50b8e010c003820d00ee031c699804b0c8e1532003c007042d010e81184ed268a085c46d844e806700cc96d401384fe00c41d5842d000200b41ea81dd07a23bdc82086070c023cac335803b044e479453582251e72011476981cd29ca0f8418f883b00861e0c36a800f09d61134009850703e24824419807701b2031c699804b0b4a277c2e4404b980a213c9db87d51709004e000803107c208941d5803b005a062406687b1002608343e28d32808b47c403d8216808714ac22f8783293a026c07a403b806202c41128001005a109c8ea8f3903ba1804303882b106a1f9405b8a6b29ca41041e883ab085a0f84113895f1e563b4c40590450cce06249a0803b0c4201060218e50807714ac22f851300a63cdc0258405054d00b60188001003610b40588225044e0cec3f2833d010200ea00dc42d006200040228081081e0f3c1e684ff00362f2c016804122ea183c31584a701261c2c5f44041808a006c016804100622f2c2168001105e020420783cf079a0c7c10b84ff081e45d4307862b00ee1c2c00e4041885a00c419a8001105e02042078427067a0cec183830d041a080ca4685d91dbe01042099001011e366c87d94fb1a66011e20e87c4805b006c022842d0102103c018833d066a0cec000830d005a0834101948d0bb23b7c0208413200221dc6cd8635111e43ec67c402d80620004022882f060e3014253854c80370114216808100620cec0268edf0d2e01042278001060e103c48c93451ef20cd418786fb00363b5419e818900590116000842d0102103c1e78031066a13fc19d8307061e20ec31f80450df63de440f8ed51da63cac00680470c56013476f8697089e1344336844700361abc153886712c602b2023c42d0102103c022883b1da6003400884ff0c7e1bec00083cf1e5600c41838f79066a0c3c3188047009e08b4223873d19b60a9a027c515067a0cd419d82270d161a5c21e8385291a025c2e38cdd15922afc3238a98808f10b4040840f1da600348ba8ed5006200041838f790df60cf419a833b061e003c023873d0a1a089c2d68384808f08bc0398517003608b2022c427000210b4040840f079e20ec41285af00620cf419d8047008a40048578002808b0004018830d0102109c216840f079e20ec41285af06760cf431f84b300821a5c81e82af002e3b7c02383cd09fe45d430785c3066a2dac1838631089e1344a05807f118a24ec3e080ad040e01146818ccb03520f7a022c0450006567456a4047800210b4040840f079e0f3441d863f09fe45d43078427104a16fc023850b0a2604bc2168081081e02bc2e185af00620cf419d8001061a12cc76f804109a203bc3188181042d011e41d8427000210b4040840f079e20943e585af00620cf419d830f0966011c34b866c808f0204000842d081e0f3c41d863f079a13fc8ba860f003a0004018830d085a020420782af084e0f3c41d88250b5e0cec19e84b30082005c76f85c3066a010c02784132002011c0c0807f0b46347c3a98c0a809f00042168081081e0abc2d7883b0c7e0f3c1e6803109fe109c19e833b09661494268800f0ea2)) (q (ReplayFast.packedGroup 6 0x10b4008801909fe0034000800b0036001c01694e507a2410401d8031107600543f58ec314d600740078ed503220212007c00d00320044007800700060514299801701d601e428b401d801a00040038011005a410400c842d09fe00ec41d8ec3003653941e88ed3000604bc00680010fd618fc76f88250b5e170c2df93f90a261afc2b3401b8032003400380110076000c1748207003620bc00a87f5000b0014001401b80320044001800d000e00c4103800107c20c7c01d8077001a001c008803b000608343af870b005500560068007002200ec00d80308023001c01c800300224ab47c68c1701520ad43318f17026204e409091750a1e000c003800d00020f842d38e2f002a20ac41a9045016e06243108c0714fe1ba45c0401580060ba4003800d0002169c717842714d6005c00a88bf105e170c2df805d04fe021400dc00d1666302c0338a82802b001c006800107c2000c10683df1686233c59a4011885a007400f8007001a000c0058015002249ec21581310f3a10ea00ac00d0002007400f80070006083421383d11ce60d8c00a900f1e9e2b7c2ca91d10049005600e801f000e0034000842707a20d8c7398003027204c400a883b01720cec1878227004a00843c486cb00363ac4336944527e10086003800d0002109c1e88227061e3f9c00f8551107610ac370800b0eda4b7c29082a71d622bbc866805b00b20f5c31181cd0c02079c2e2887f0b8e24549b98b34803f001c0068001000602c4174842707a239cc74b833d0235007600680010102007200ac00d00021474040882f001a00041fc800700721f1c96787eb07ae000c739860b105614741b1842d026204e409083eb11ee0cec76f8025002a09fc419900100372cc40068003041a06245874015800e000c01580831675001e006842d000d00361098002800f109c001800d1c5a04e41648d93000e02a400080fd0006083421581ab208253941a48f8109ca49cc20093b8801b10ac0d58527011614c2005c2070005001e213800115be000c106842b03564104a72801f06520c84716817d0b1642548044003800606ac215842d0a4e14c40458e2d006e27aa001c0031dbe006c00392d32326034c05586270ca61392003c01b00063b7ca508b31001602c400380151dbe103c3e1939d0969001e00d821100063b7ca50800b016202fc17a8b311dbe003422d803d248a08b43318006801b02c434a92fb045a0034003401b8016000c0088edf0162000400d802d004221e4216842b084e20ec27f904117fa3b0c10b8507056a198c97d90828043000400ec42707a1006e000800b000602c401c88ff0f4e109c3e3883a802b000c00582f4802328b470b8030801720e400080030162109c008869506c608b4006800b03b246ba005c00300221a54116800b1072000421380b106c641049488f15085a006c417842b1dbe085c2838d672266436c2f4824b19ba1b743c18c608023000c41c842d0036109c2158001002200542fc90410bda00b200ac839000610b400d842700023b7c00a818b291a3fdc1e89209042e16c430d81fe8037385c0104015966220bc213842b085a20e400080031dbe00441168691002a080c00d845b229a464c0698555014e3a5416f401b84061a2c0008003067606f41e8801b1dd23faa00dc00301621e742f440158006004411686910cca198c00080b1042e0fec00a802d081e0d0415a40158d16198400187a70936092c4ac4011807200f4016834c800f0ad42074003884e001c01c8003000218ec41b8a2d1062084410586510c9e089c47f9193094a02ac00a8a29002100568b2842b085a183c20b85750dc2020406640118002034c47f8039077e082c41c83e3106220dc31d842d0c0a1f3c01486f72972223c0bf4003802a0f841138011000e00e41df88ff0f4e459406985ed07a239cc30285ff1d620cec0408f010036000c82a8fff093e085a00dc42d10720f8c108820b0ca619440d2802723621d1c0424003885a001c47f83d1010200541f08f0128360cec5988039077e089c2f68eb10fda1fbc0698011017210ac001830102fe1354777802722da020c05b878905be14840f5820321f2017c48f81830b9900560038039085a403c8f7912d11fe464c069941b0e5a00ba008c00700721fac2f64007885610b4003863f105620c4417801b000200c41e8904129ca2ff43f58225231e085c1ea8a6b09fe00d40ee8f39008a065c46d8b310022145400e84ed085e3bbc6cd847f120e056400a8eb501f2184c59980231bf60b6416f8d4e80470b744cd401d8062065c46d842b085a2dac00083e1003615bc22485df101e09fc00e8aeb04860d6c1ab8d10803b10b40c48032802313ac007891900fa14ba003c42d002218ec41b864f003a001c05f84ff0f55001e00e8011145a089c327865310720f8c41b863b000e10ac2168519081e14240408061007e008c6978d2906ae55c419c8974807f0de491f82c48047030419c897d12ea0fb44bb401d885a0074207808107a100760088a2d07c2193c3288653106e001c21680bf006a007401f84eb29f6008a01fca2d0c121bfc0f780b514d60c3c19e84b31ffe3bbc0438918804710b441b80bf0c9e194c41c83e309d61f1416e87f51a4900760088653106e02fc01a8a2d07c2193c41c83e3000e0ceca7284eb29f610b4ab887c48023) (q (ReplayFast.packedGroup 3 0x3b7c8c784ec800b003c0068001000e004401694e507a2410401d80310006083400580050e061a448c786f50abe17c42738edf07be0f8400987d30ebe00542e89414802b110c0014005801a00040038011005a410427f803b0006003ca7284eb0abe20ec761800b002a54a41e88e551da62a6c02080050ea61d3c6fd400f801e000c177882f0032004401a842b001a000400580070062006c01683d1208200ec0f98017045a4a44841922b1df64bec66e94e924ed005e00d8003001e0bbc0068001001620bc00c8011006a07cc2158007006200b41e890410076083433186650d163ba415a8cdd0682205c2eb84f8801f) (ReplayFast.packedGroup 1 0x122c34213800d000e0044016803b0002000c82083d129ca003c00282e905de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33651 : (runProg 6 (evenMask 217) (s33651,get4 s33651 0) p33651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h60 h64 h78 h80 h87 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4409 u23 23) u60 60) u87 87) u124 124)
  have u81 := (R (R (R (R Z4410 u23 23) u60 60) u87 87) u124 124)
  have u33 := (R (R (R (R Z4411 u23 23) u60 60) u87 87) u124 124)
  have u97 := (R (R (R (R Z4412 u23 23) u60 60) u87 87) u124 124)
  have u14 := (R (R (R (R (R Z5112 u23 23) u60 60) u78 78) u87 87) u124 124)
  have good : Claims4 f s33651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3185 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z808 80),(R (R Z4969 u23 23) u87 87),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1610,(R (R Z5863 u60 60) u124 124),Z1610,Z1610⟩,⟨(R u109 Z2321 109),(R (R Z7658 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z179,Z3454,Z179,Z179⟩,⟨Z1020,Z5306,Z1020,Z1020⟩,⟨Z1876,(R (R Z6460 u30 30) u94 94),Z1876,Z1876⟩,(R u49 Z2531 49)⟩,⟨⟨Z354,Z3710,Z354,Z354⟩,⟨(R Z1275 u17 17),(R (R Z5541 u23 23) u87 87),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2032,Z6907,Z2032,Z2032⟩,Z2731⟩,⟨⟨(R Z511 u78 78),Z4789,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1411,(R (R Z5699 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2194,(R (R Z7259 u30 30) u94 94),Z2194,Z2194⟩,Z2882⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3244 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z894 22),(R (R Z5026 u60 60) u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u128 Z1658 128),Z6004,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7733 u30 30) u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3501,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1037,Z5358,Z1037,Z1037⟩,⟨(R u109 Z1918 109),(R (R Z6576 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u80 Z381 80),Z3765,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1309,(R (R Z5562 u23 23) u87 87),Z1309,Z1309⟩,⟨Z2055,(R (R Z6973 u30 30) u94 94),Z2055,Z2055⟩,(R Z2783 u86 86)⟩,⟨⟨(R u107 Z557 107),(R (R Z4824 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1441,(R (R Z5750 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u43 Z2222 43),(R (R Z7435 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2968 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R Z3315 u124 124) 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,Z5198,Z972,Z972⟩,⟨Z1774,Z6138,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7778 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z3581,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R u22 Z1101 22),Z5398,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1965,Z6662,Z1965,Z1965⟩,Z2651⟩,⟨⟨Z398,Z3829,Z398,Z398⟩,⟨Z1347,(R (R (R (R Z5584 u23 23) u60 60) u87 87) u124 124),Z1347,Z1347⟩,⟨Z2073,Z7041,Z2073,Z2073⟩,Z2834⟩,⟨⟨(R u80 Z604 80),Z4863,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R Z1491 u30 30),(R (R Z5786 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2239 107),(R (R Z7534 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨Z146,Z3385,Z146,Z146⟩,⟨Z998,Z5247,Z998,Z998⟩,⟨(R u107 Z1830 107),Z6328,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2506 113),Z7837,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3635,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1219,(R (R Z5519 u23 23) u87 87),Z1219,Z1219⟩,⟨Z1988,(R (R Z6809 u30 30) u94 94),Z1988,Z1988⟩,(R Z2680 u124 124)⟩,⟨⟨(R u14 Z472 14),Z3881,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1383,(R (R Z5644 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2092,(R (R Z7193 u30 30) u94 94),Z2092,Z2092⟩,Z2859⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z4895 u60 60) u124 124),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1575,Z5819,Z1575,Z1575⟩,⟨(R Z2294 u124 124),(R (R Z7603 u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u128 Z3198 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u80 Z812 80),(R (R (R (R Z4976 u23 23) u60 60) u87 87) u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1619 u87 87),Z5868,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2325 109),Z7673,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z184,Z3460,Z184,Z184⟩,⟨Z1024,(R (R Z5327 u23 23) u87 87),Z1024,Z1024⟩,⟨Z1880,Z6478,Z1880,Z1880⟩,(R u113 Z2551 113)⟩,⟨⟨Z360,Z3719,Z360,Z360⟩,⟨Z1283,(R (R Z5546 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2041,Z6934,Z2041,Z2041⟩,(R u22 Z2750 22)⟩,⟨⟨(R u43 Z521 43),Z4795,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1416,(R (R Z5706 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2200,Z7399,Z2200,Z2200⟩,Z2889⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3293 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z930 u81 81) u86 86),Z5034,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨(R u128 Z1669 128),Z6046,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 Z2358 109),(R (R Z7739 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3519,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1041,Z5375,Z1041,Z1041⟩,⟨(R u109 Z1931 109),(R (R Z6584 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2604 113)⟩,⟨⟨Z385,Z3793,Z385,Z385⟩,⟨Z1316,(R (R Z5568 u23 23) u87 87),Z1316,Z1316⟩,⟨Z2059,(R (R Z6983 u30 30) u94 94),Z2059,Z2059⟩,Z2787⟩,⟨⟨Z579,Z4836,Z579,Z579⟩,⟨Z1447,Z5756,Z1447,Z1447⟩,⟨(R u107 Z2226 107),(R (R Z7454 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3321,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z985 u81 81) u87 87),(R (R Z5223 u23 23) u87 87),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R Z1778 u97 97),(R (R Z6198 u30 30) u94 94),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7785 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z277,Z3595,Z277,Z277⟩,⟨(R u22 Z1108 22),(R (R Z5409 u60 60) u124 124),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1973,Z6719,Z1973,Z1973⟩,Z2660⟩,⟨⟨(R u1 Z414 1),Z3847,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1354 u94 94),(R (R Z5595 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2079,(R (R Z7109 u30 30) u94 94),Z2079,Z2079⟩,(R Z2838 u87 87)⟩,⟨⟨Z611,Z4871,Z611,Z611⟩,⟨Z1506,(R (R Z5793 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u43 Z2243 43),Z7574,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨Z161,Z3393,Z161,Z161⟩,⟨Z1002,Z5258,Z1002,Z1002⟩,⟨Z1849,Z6354,Z1849,Z1849⟩,(R u113 Z2512 113)⟩,⟨⟨Z331,Z3654,Z331,Z331⟩,⟨Z1244,(R (R Z5527 u23 23) u87 87),Z1244,Z1244⟩,⟨Z1992,(R (R Z6839 u30 30) u94 94),Z1992,Z1992⟩,(R u49 Z2693 49)⟩,⟨⟨Z483,(R (R Z4737 u23 23) u87 87),Z483,Z483⟩,⟨Z1391,Z5653,Z1391,Z1391⟩,⟨Z2097,(R (R Z7218 u30 30) u94 94),Z2097,Z2097⟩,Z2869⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4901 u60 60) u124 124),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1582,(R (R Z5829 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u45 Z2308 45),Z7641,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3234 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z822 80),Z4994,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1625,(R (R Z5872 u60 60) u124 124),Z1625,Z1625⟩,⟨Z2329,Z7679,Z2329,Z2329⟩⟩,⟨⟨Z188,Z3467,Z188,Z188⟩,⟨Z1028,(R (R Z5333 u23 23) u87 87),Z1028,Z1028⟩,⟨Z1885,Z6518,Z1885,Z1885⟩,(R u113 Z2555 113)⟩,⟨⟨Z369,Z3756,Z369,Z369⟩,⟨Z1292,(R (R Z5550 u23 23) u87 87),Z1292,Z1292⟩,⟨Z2047,Z6948,Z2047,Z2047⟩,Z2763⟩,⟨⟨(R u43 Z531 43),(R (R Z4815 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1424,Z5724,Z1424,Z1424⟩,⟨Z2204,Z7411,Z2204,Z2204⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3300 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z934 u81 81) u86 86),(R (R Z5048 u60 60) u124 124),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨(R Z1754 u33 33),(R (R Z6066 u30 30) u94 94),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R Z2381 u78 78),(R (R Z7769 u30 30) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z233 65),Z3545,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u87 87),Z5382,(R (R (R Z1089 u81 81) u86 86) u87 87),(R (R (R Z1089 u81 81) u86 86) u87 87)⟩,⟨Z1946,(R (R Z6592 u30 30) u94 94),Z1946,Z1946⟩,(R u113 Z2614 113)⟩,⟨⟨(R u80 Z390 80),Z3799,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1323,(R (R (R (R Z5574 u23 23) u60 60) u87 87) u124 124),Z1323,Z1323⟩,⟨Z2063,Z6999,Z2063,Z2063⟩,(R Z2812 u23 23)⟩,⟨⟨(R Z590 u16 16),(R (R Z4846 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1461 u124 124),(R (R Z5765 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u107 Z2230 107),(R (R Z7458 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3327,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R (R Z5229 u23 23) u87 87),Z990,Z990⟩,⟨(R Z1782 u97 97),Z6218,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z7791 u30 30) u94 94),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R Z296 u86 86),Z3614,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1201,(R (R Z5415 u60 60) u124 124),Z1201,Z1201⟩,⟨Z1980,(R (R Z6755 u30 30) u94 94),Z1980,Z1980⟩,Z2667⟩,⟨⟨(R u65 Z440 65),Z3868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1358 u94 94),(R (R Z5614 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2084,Z7116,Z2084,Z2084⟩,Z2843⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4878,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1513 u94 94),Z5802,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2249 43),(R (R Z7588 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨Z165,Z3412,Z165,Z165⟩,⟨Z1006,Z5276,Z1006,Z1006⟩,⟨Z1859,Z6384,Z1859,Z1859⟩,(R u49 Z2523 49)⟩,⟨⟨Z344,Z3677,Z344,Z344⟩,⟨(R (R Z1248 u86 86) u87 87),(R (R Z5531 u23 23) u87 87),(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨Z1996,(R (R Z6851 u30 30) u94 94),Z1996,Z1996⟩,(R u113 Z2712 113)⟩,⟨⟨Z499,(R (R Z4748 u60 60) u124 124),Z499,Z499⟩,⟨Z1399,(R (R Z5669 u60 60) u124 124),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7229 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z2874 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z4934 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1591,(R (R Z5835 u60 60) u124 124),Z1591,Z1591⟩,⟨(R u45 Z2312 45),Z7648,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3153⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 Z3238 128),Z35,Z35⟩,⟨(R u80 (R Z826 u78 78) 80),Z5015,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5984,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7697 u30 30) u94 94),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z192,Z3495,Z192,Z192⟩,⟨Z1032,(R (R Z5338 u23 23) u87 87),Z1032,Z1032⟩,⟨Z1889,Z6554,Z1889,Z1889⟩,Z2574⟩,⟨⟨(R Z377 u16 16),Z3761,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1304 u81 81),(R (R (R (R Z5556 u23 23) u60 60) u87 87) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2051,(R (R Z6962 u30 30) u94 94),Z2051,Z2051⟩,Z2774⟩,⟨⟨(R u107 Z548 107),(R (R Z4820 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1434,(R (R Z5744 u60 60) u124 124),Z1434,Z1434⟩,⟨(R u43 Z2213 43),(R (R Z7425 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3310 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z959 u17 17) u23 23),Z5053,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1769,Z6086,Z1769,Z1769⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7773 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z247,Z3555,Z247,Z247⟩,⟨(R (R Z1094 u81 81) u87 87),Z5386,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1956,Z6618,Z1956,Z1956⟩,Z2628⟩,⟨⟨(R u80 Z394 80),Z3818,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1337,(R (R Z5580 u23 23) u87 87),Z1337,Z1337⟩,⟨Z2067,(R (R Z7004 u30 30) u94 94),Z2067,Z2067⟩,Z2819⟩,⟨⟨(R u80 Z597 80),Z4858,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1466,(R (R Z5776 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u107 Z2235 107),(R (R Z7503 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z994,(R (R Z5233 u23 23) u87 87),Z994,Z994⟩,⟨(R u107 Z1818 107),Z6312,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2492 49),Z7809,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z300,Z3619,Z300,Z300⟩,⟨(R u22 Z1215 22),(R (R Z5513 u23 23) u87 87),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z1984,Z6788,Z1984,Z1984⟩,(R Z2676 u124 124)⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,⟨Z1362,(R (R Z5629 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2088,(R (R Z7140 u30 30) u94 94),Z2088,Z2088⟩,Z2850⟩,⟨⟨(R u109 Z660 109),Z4884,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1517 u94 94),Z5813,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2272 107),(R (R Z7599 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨Z174,Z3433,Z174,Z174⟩,⟨Z1016,(R (R Z5289 u60 60) u124 124),Z1016,Z1016⟩,⟨Z1867,Z6450,Z1867,Z1867⟩,(R u49 Z2527 49)⟩,⟨⟨(R Z350 u87 87),Z3694,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1252 u87 87),(R (R Z5537 u23 23) u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2020,(R (R Z6892 u30 30) u94 94),Z2020,Z2020⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z506 u78 78),Z4780,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1407,Z5679,Z1407,Z1407⟩,⟨Z2155,Z7236,Z2155,Z2155⟩,Z2878⟩,⟨⟨(R u80 Z755 80),(R (R Z4949 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1602,(R (R Z5844 u60 60) u124 124),Z1602,Z1602⟩,⟨(R u109 Z2316 109),(R (R Z7654 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3186 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z809 80),(R (R Z4971 u23 23) u87 87),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1611,Z5864,Z1611,Z1611⟩,⟨(R u109 Z2322 109),Z7662,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z180,Z3455,Z180,Z180⟩,⟨Z1021,(R (R Z5307 u60 60) u124 124),Z1021,Z1021⟩,⟨Z1877,Z6466,Z1877,Z1877⟩,(R u49 Z2532 49)⟩,⟨⟨Z356,Z3713,Z356,Z356⟩,⟨(R Z1278 u17 17),(R (R Z5542 u23 23) u87 87),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2034,(R (R Z6908 u30 30) u94 94),Z2034,Z2034⟩,Z2734⟩,⟨⟨Z512,Z4790,Z512,Z512⟩,⟨Z1412,Z5700,Z1412,Z1412⟩,⟨Z2195,(R (R Z7260 u30 30) u94 94),Z2195,Z2195⟩,(R u128 Z2883 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3246 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z907 u17 17),Z5029,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u80 Z1659 80),Z6012,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7735 u30 30) u94 94),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3503,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1038,(R (R Z5360 u60 60) u124 124),Z1038,Z1038⟩,⟨(R u109 Z1924 109),(R (R Z6578 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2591 49)⟩,⟨⟨Z382,Z3767,Z382,Z382⟩,⟨Z1310,(R (R (R (R Z5563 u23 23) u60 60) u87 87) u124 124),Z1310,Z1310⟩,⟨Z2056,Z6976,Z2056,Z2056⟩,(R Z2784 u86 86)⟩,⟨⟨(R u107 Z558 107),(R (R Z4825 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1442,(R (R Z5751 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u43 Z2223 43),(R (R Z7444 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨Z87,(R u128 (R Z3316 u124 124) 128),Z87,Z87⟩,⟨Z982,Z5199,Z982,Z982⟩,⟨Z1775,Z6140,Z1775,Z1775⟩,⟨Z2435,(R (R Z7782 u30 30) u94 94),Z2435,Z2435⟩⟩,⟨⟨(R u14 Z262 14),Z3585,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u22 Z1102 22),Z5399,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1967,Z6690,Z1967,Z1967⟩,(R Z2652 u60 60)⟩,⟨⟨(R u80 Z399 80),Z3830,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1348,(R (R (R (R Z5585 u23 23) u60 60) u87 87) u124 124),Z1348,Z1348⟩,⟨Z2076,(R (R Z7044 u30 30) u94 94),Z2076,Z2076⟩,(R Z2835 u87 87)⟩,⟨⟨(R u80 Z608 80),Z4864,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1503,Z5789,Z1503,Z1503⟩,⟨(R u107 Z2240 107),(R (R Z7535 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨Z147,Z3388,Z147,Z147⟩,⟨Z999,Z5248,Z999,Z999⟩,⟨(R Z1833 u97 97),Z6332,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2507 113),Z7843,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3637,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1220,(R (R Z5521 u23 23) u87 87),Z1220,Z1220⟩,⟨Z1989,Z6819,Z1989,Z1989⟩,Z2681⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨Z1385,(R (R Z5647 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2093,(R (R Z7206 u30 30) u94 94),Z2093,Z2093⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4898 u60 60) u124 124),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1576,(R (R Z5820 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u45 Z2298 45),Z7633,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3209 u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z813 80),(R (R Z4977 u23 23) u87 87),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1621,(R (R Z5869 u60 60) u124 124),Z1621,Z1621⟩,⟨(R u109 Z2326 109),Z7674,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z185,Z3462,Z185,Z185⟩,⟨Z1025,(R (R Z5328 u23 23) u87 87),Z1025,Z1025⟩,⟨Z1881,Z6482,Z1881,Z1881⟩,(R u113 Z2552 113)⟩,⟨⟨Z363,Z3733,Z363,Z363⟩,⟨Z1284,(R (R Z5547 u23 23) u87 87),Z1284,Z1284⟩,⟨Z2043,(R (R Z6937 u30 30) u94 94),Z2043,Z2043⟩,(R u22 Z2754 22)⟩,⟨⟨(R u43 Z522 43),(R (R Z4796 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1418,(R (R Z5714 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2201,Z7401,Z2201,Z2201⟩,(R u49 Z2898 49)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3294 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z931 u81 81) u86 86),Z5038,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6054,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u109 Z2360 109),Z7754,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3521,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,Z5377,Z1042,Z1042⟩,⟨(R u109 Z1936 109),(R (R Z6586 u30 30) u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2605 113)⟩,⟨⟨Z386,Z3794,Z386,Z386⟩,⟨Z1317,(R (R (R (R Z5569 u23 23) u60 60) u87 87) u124 124),Z1317,Z1317⟩,⟨Z2060,Z6988,Z2060,Z2060⟩,Z2795⟩,⟨⟨(R Z586 u16 16),Z4837,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1450,Z5757,Z1450,Z1450⟩,⟨(R u107 Z2227 107),(R (R Z7455 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3322,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z986 u81 81),(R (R Z5224 u23 23) u87 87),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1779 u97 97),(R (R Z6200 u30 30) u94 94),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7787 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3596,Z286,Z286⟩,⟨(R u22 Z1111 22),Z5410,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1975,(R (R Z6722 u30 30) u94 94),Z1975,Z1975⟩,Z2661⟩,⟨⟨(R u1 Z423 1),Z3854,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1355 u94 94),Z5597,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2080,Z7111,Z2080,Z2080⟩,(R Z2839 u87 87)⟩,⟨⟨Z615,Z4872,Z615,Z615⟩,⟨Z1507,Z5797,Z1507,Z1507⟩,⟨(R u43 Z2244 43),Z7578,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨Z162,Z3395,Z162,Z162⟩,⟨Z1003,Z5263,Z1003,Z1003⟩,⟨Z1850,Z6356,Z1850,Z1850⟩,(R u113 Z2515 113)⟩,⟨⟨Z333,Z3670,Z333,Z333⟩,⟨Z1245,(R (R Z5528 u23 23) u87 87),Z1245,Z1245⟩,⟨Z1993,Z6843,Z1993,Z1993⟩,(R u49 Z2694 49)⟩,⟨⟨Z488,Z4743,Z488,Z488⟩,⟨Z1394,Z5658,Z1394,Z1394⟩,⟨Z2099,Z7225,Z2099,Z2099⟩,Z2870⟩,⟨⟨Z724,(R (R Z4902 u60 60) u124 124),Z724,Z724⟩,⟨Z1584,Z5830,Z1584,Z1584⟩,⟨(R u45 Z2309 45),(R (R Z7643 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3235 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z823 80),Z4997,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1630,Z5962,Z1630,Z1630⟩,⟨(R u45 Z2330 45),Z7682,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z189,Z3488,Z189,Z189⟩,⟨Z1029,(R (R Z5335 u23 23) u87 87),Z1029,Z1029⟩,⟨Z1886,(R (R Z6534 u30 30) u94 94),Z1886,Z1886⟩,(R u113 Z2556 113)⟩,⟨⟨Z372,Z3758,Z372,Z372⟩,⟨Z1293,(R (R Z5551 u23 23) u87 87),Z1293,Z1293⟩,⟨Z2048,(R (R Z6950 u30 30) u94 94),Z2048,Z2048⟩,Z2768⟩,⟨⟨(R u107 Z542 107),(R (R Z4816 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1425,(R (R Z5729 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2205,(R (R Z7414 u30 30) u94 94),Z2205,Z2205⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3304 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z5050,Z936,Z936⟩,⟨(R Z1755 u33 33),(R (R Z6068 u30 30) u94 94),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7770 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3547,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u87 87),Z5383,(R (R (R Z1090 u81 81) u86 86) u87 87),(R (R (R Z1090 u81 81) u86 86) u87 87)⟩,⟨Z1950,(R (R Z6594 u30 30) u94 94),Z1950,Z1950⟩,(R u113 Z2616 113)⟩,⟨⟨Z391,Z3800,Z391,Z391⟩,⟨Z1327,(R (R Z5577 u23 23) u87 87),Z1327,Z1327⟩,⟨Z2064,(R (R Z7001 u30 30) u94 94),Z2064,Z2064⟩,Z2815⟩,⟨⟨(R Z591 u16 16),Z4848,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1462 u124 124),Z5769,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2232 107),(R (R Z7459 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z991,(R (R Z5230 u23 23) u87 87),Z991,Z991⟩,⟨Z1784,Z6226,Z1784,Z1784⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7792 u30 30) u94 94),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3615,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u22 Z1212 22),(R (R Z5416 u60 60) u124 124),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1981,Z6779,Z1981,Z1981⟩,Z2670⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1359 u94 94),Z5620,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2085,(R (R Z7137 u30 30) u94 94),Z2085,Z2085⟩,Z2844⟩,⟨⟨(R u45 Z634 45),Z4879,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),Z5807,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2251 43),Z7595,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3105⟩⟩,⟨⟨⟨Z166,Z3417,Z166,Z166⟩,⟨Z1007,Z5278,Z1007,Z1007⟩,⟨Z1862,Z6386,Z1862,Z1862⟩,(R u49 Z2524 49)⟩,⟨⟨(R Z347 u87 87),Z3680,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1249 u86 86) u87 87),(R (R Z5532 u23 23) u87 87),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2006,(R (R Z6852 u30 30) u94 94),Z2006,Z2006⟩,(R u113 Z2713 113)⟩,⟨⟨Z500,(R (R Z4770 u23 23) u87 87),Z500,Z500⟩,⟨Z1401,Z5671,Z1401,Z1401⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7232,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z2875 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z4938 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1594 u23 23),(R (R Z5836 u60 60) u124 124),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2313 109),Z7650,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u128 Z3239 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 (R Z827 u78 78) 80),(R (R Z5018 u60 60) u124 124),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5992,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2335 45),(R (R Z7700 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z193,Z3496,Z193,Z193⟩,⟨Z1033,(R (R Z5339 u23 23) u87 87),Z1033,Z1033⟩,⟨Z1890,(R (R Z6570 u30 30) u94 94),Z1890,Z1890⟩,Z2575⟩,⟨⟨(R Z378 u16 16),Z3762,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1305 u81 81),(R (R Z5559 u23 23) u87 87),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2052,Z6967,Z2052,Z2052⟩,Z2777⟩,⟨⟨(R u107 Z551 107),(R (R Z4821 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1435 u60 60),Z5746,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2214 43),Z7429,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 (R Z3311 u124 124) 128),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z960 u17 17),(R (R Z5054 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1770,Z6094,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7774 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u14 Z249 14),Z3560,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u22 Z1096 22),(R (R Z5387 u60 60) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1959,Z6620,Z1959,Z1959⟩,Z2647⟩,⟨⟨Z395,Z3823,Z395,Z395⟩,⟨Z1341,(R (R (R (R Z5581 u23 23) u60 60) u87 87) u124 124),Z1341,Z1341⟩,⟨Z2068,(R (R Z7005 u30 30) u94 94),Z2068,Z2068⟩,Z2821⟩,⟨⟨Z599,Z4859,Z599,Z599⟩,⟨Z1477,Z5779,Z1477,Z1477⟩,⟨(R u107 Z2236 107),Z7507,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3357,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,(R (R Z5234 u23 23) u87 87),Z995,Z995⟩,⟨(R u107 Z1819 107),(R (R Z6314 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2495 49),Z7812,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z309,Z3620,Z309,Z309⟩,⟨(R u22 Z1216 22),(R (R Z5515 u23 23) u87 87),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1985,Z6794,Z1985,Z1985⟩,Z2677⟩,⟨⟨(R u14 Z460 14),Z3878,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1365,Z5633,Z1365,Z1365⟩,⟨Z2089,(R (R Z7141 u30 30) u94 94),Z2089,Z2089⟩,Z2852⟩,⟨⟨(R u109 Z663 109),Z4885,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1518,(R (R Z5814 u60 60) u124 124),Z1518,Z1518⟩,⟨(R u107 Z2273 107),(R (R Z7600 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨Z175,Z3434,Z175,Z175⟩,⟨Z1017,(R (R Z5295 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1869,Z6454,Z1869,Z1869⟩,(R u49 Z2528 49)⟩,⟨⟨(R Z351 u87 87),Z3696,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1253 u86 86),(R (R Z5538 u23 23) u87 87),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2021,Z6895,Z2021,Z2021⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z507 u78 78),(R (R Z4781 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1408,Z5682,Z1408,Z1408⟩,⟨Z2175,(R (R Z7239 u30 30) u94 94),Z2175,Z2175⟩,Z2879⟩,⟨⟨(R u80 Z758 80),(R (R Z4966 u23 23) u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1604,(R (R Z5847 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u109 Z2317 109),(R (R Z7655 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3195 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z810 80),(R (R Z4974 u23 23) u87 87),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1614,(R (R Z5866 u60 60) u124 124),Z1614,Z1614⟩,⟨(R u109 Z2323 109),Z7663,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z181,Z3456,Z181,Z181⟩,⟨Z1022,(R (R Z5310 u60 60) u124 124),Z1022,Z1022⟩,⟨Z1878,Z6470,Z1878,Z1878⟩,(R u113 Z2549 113)⟩,⟨⟨Z357,Z3715,Z357,Z357⟩,⟨(R Z1279 u17 17),(R (R Z5543 u23 23) u87 87),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z2035,Z6915,Z2035,Z2035⟩,Z2748⟩,⟨⟨(R u43 Z516 43),Z4792,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1413,Z5701,Z1413,Z1413⟩,⟨Z2197,(R (R Z7261 u30 30) u94 94),Z2197,Z2197⟩,(R u128 Z2884 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,Z5032,Z923,Z923⟩,⟨(R u128 Z1660 128),Z6030,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2356 109),(R (R Z7736 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3505,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1039,Z5373,Z1039,Z1039⟩,⟨(R u109 Z1925 109),(R (R Z6580 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2602 113)⟩,⟨⟨Z383,Z3773,Z383,Z383⟩,⟨Z1311,(R (R Z5565 u23 23) u87 87),Z1311,Z1311⟩,⟨Z2057,Z6978,Z2057,Z2057⟩,(R Z2785 u86 86)⟩,⟨⟨Z559,Z4833,Z559,Z559⟩,⟨Z1444,Z5753,Z1444,Z1444⟩,⟨(R u43 Z2224 43),Z7448,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2978⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z983 u81 81) u87 87),Z5203,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1776,Z6176,Z1776,Z1776⟩,⟨(R Z2456 u64 64),(R (R Z7783 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u22 Z263 22),Z3589,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1105 22),(R (R Z5400 u60 60) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1968,Z6696,Z1968,Z1968⟩,(R Z2653 u60 60)⟩,⟨⟨Z402,Z3842,Z402,Z402⟩,⟨Z1349,(R (R Z5586 u23 23) u87 87),Z1349,Z1349⟩,⟨Z2077,(R (R Z7073 u30 30) u94 94),Z2077,Z2077⟩,(R Z2836 u87 87)⟩,⟨⟨(R u80 Z609 80),(R (R Z4865 u60 60) u124 124),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1504,Z5791,Z1504,Z1504⟩,⟨(R u107 Z2241 107),(R (R Z7537 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨Z158,Z3390,Z158,Z158⟩,⟨Z1000,Z5253,Z1000,Z1000⟩,⟨Z1837,Z6334,Z1837,Z1837⟩,(R u113 Z2508 113)⟩,⟨⟨Z328,Z3639,Z328,Z328⟩,⟨Z1221,(R (R Z5522 u23 23) u87 87),Z1221,Z1221⟩,⟨Z1990,(R (R Z6820 u30 30) u94 94),Z1990,Z1990⟩,(R u49 Z2682 49)⟩,⟨⟨(R u14 Z477 14),Z3885,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1387,(R (R Z5650 u60 60) u124 124),Z1387,Z1387⟩,⟨Z2094,Z7216,Z2094,Z2094⟩,Z2867⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4899,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1578,Z5823,Z1578,Z1578⟩,⟨(R u45 Z2300 45),(R (R Z7634 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z820 80),(R (R Z4978 u23 23) u87 87),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R Z1622 u87 87),(R (R Z5870 u60 60) u124 124),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2327 109),Z7675,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z186,Z3463,Z186,Z186⟩,⟨Z1026,(R (R Z5329 u23 23) u87 87),Z1026,Z1026⟩,⟨Z1882,Z6486,Z1882,Z1882⟩,(R u113 Z2553 113)⟩,⟨⟨Z365,Z3737,Z365,Z365⟩,⟨Z1286,(R (R (R (R Z5548 u23 23) u60 60) u87 87) u124 124),Z1286,Z1286⟩,⟨Z2044,Z6942,Z2044,Z2044⟩,Z2755⟩,⟨⟨(R u43 Z525 43),(R (R Z4813 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1419,Z5716,Z1419,Z1419⟩,⟨Z2202,(R (R Z7402 u30 30) u94 94),Z2202,Z2202⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3298 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z932 u81 81) u86 86),(R (R Z5039 u60 60) u124 124),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6058,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u109 Z2361 109),Z7755,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3524,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1068 u17 17) u23 23),Z5378,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨(R Z1939 u97 97),(R (R Z6588 u30 30) u94 94),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u80 Z387 80),Z3795,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1321,(R (R Z5570 u23 23) u87 87),Z1321,Z1321⟩,⟨Z2061,Z6990,Z2061,Z2061⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z587 u16 16),Z4838,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1451,(R (R Z5758 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u107 Z2228 107),(R (R Z7456 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5225 u23 23) u87 87),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R Z1780 u97 97),Z6210,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7788 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3610,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1114 22),Z5411,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1976,Z6736,Z1976,Z1976⟩,Z2664⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u94 94),(R (R Z5605 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2081,Z7112,Z2081,Z2081⟩,Z2840⟩,⟨⟨Z618,(R (R Z4873 u60 60) u124 124),Z618,Z618⟩,⟨Z1509,Z5798,Z1509,Z1509⟩,⟨(R u43 Z2246 43),(R (R Z7579 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨Z163,Z3397,Z163,Z163⟩,⟨Z1004,(R (R Z5265 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1853,Z6364,Z1853,Z1853⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z335,Z3672,Z335,Z335⟩,⟨Z1246,(R (R (R (R Z5529 u23 23) u60 60) u87 87) u124 124),Z1246,Z1246⟩,⟨Z1994,(R (R Z6849 u30 30) u94 94),Z1994,Z1994⟩,(R u49 Z2700 49)⟩,⟨⟨Z489,Z4746,Z489,Z489⟩,⟨Z1395,(R (R Z5660 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2100,Z7227,Z2100,Z2100⟩,(R u128 Z2871 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z4923 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1585,(R (R Z5832 u60 60) u124 124),Z1585,Z1585⟩,⟨(R u45 Z2310 45),Z7646,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3236 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 (R Z824 u78 78) 80),(R (R Z4999 u60 60) u124 124),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5972,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2331 45),(R (R Z7688 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z190,Z3489,Z190,Z190⟩,⟨Z1030,(R (R Z5336 u23 23) u87 87),Z1030,Z1030⟩,⟨Z1887,(R (R Z6536 u30 30) u94 94),Z1887,Z1887⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z374 u16 16),Z3759,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1301 u81 81),(R (R Z5552 u23 23) u87 87),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2049,Z6955,Z2049,Z2049⟩,Z2771⟩,⟨⟨(R u107 Z545 107),(R (R Z4817 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1427,(R (R Z5740 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2206,Z7419,Z2206,Z2206⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3305 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z957 u17 17) u23 23),(R (R Z5051 u60 60) u124 124),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R Z1756 u33 33),Z6074,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7771 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3550,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),Z5384,(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,⟨Z1953,(R (R Z6596 u30 30) u94 94),Z1953,Z1953⟩,(R u113 Z2617 113)⟩,⟨⟨Z392,Z3813,Z392,Z392⟩,⟨Z1335,(R (R (R (R Z5578 u23 23) u60 60) u87 87) u124 124),Z1335,Z1335⟩,⟨Z2065,(R (R Z7002 u30 30) u94 94),Z2065,Z2065⟩,Z2816⟩,⟨⟨(R u80 Z592 80),Z4854,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1464 u124 124),Z5770,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2233 107),(R (R Z7492 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,(R (R Z5231 u23 23) u87 87),Z992,Z992⟩,⟨(R u43 Z1789 43),Z6296,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),(R (R Z7794 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3616,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 Z1213 22),(R (R Z5510 u23 23) u87 87),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1982,Z6781,Z1982,Z1982⟩,Z2673⟩,⟨⟨(R u65 Z449 65),Z3874,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,(R (R Z5622 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2086,(R (R Z7138 u30 30) u94 94),Z2086,Z2086⟩,Z2846⟩,⟨⟨(R u109 Z657 109),(R (R Z4880 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1515 u94 94),(R (R Z5808 u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2269 107),(R (R Z7597 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z167,Z3418,Z167,Z167⟩,⟨Z1008,(R (R Z5282 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1864,(R (R Z6414 u30 30) u94 94),Z1864,Z1864⟩,(R u49 Z2525 49)⟩,⟨⟨Z348,Z3684,Z348,Z348⟩,⟨(R (R Z1250 u86 86) u87 87),(R (R Z5535 u23 23) u87 87),(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨Z2017,(R (R Z6854 u30 30) u94 94),Z2017,Z2017⟩,(R u113 Z2714 113)⟩,⟨⟨Z501,Z4772,Z501,Z501⟩,⟨Z1403,Z5675,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7233,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2876⟩,⟨⟨(R u80 Z752 80),Z4943,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1599,Z5838,Z1599,Z1599⟩,⟨(R u109 Z2314 109),(R (R Z7652 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3163⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u128 Z3241 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 (R Z829 u78 78) 80),Z5022,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5994 u30 30) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7701 u30 30) u94 94),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z194,Z3498,Z194,Z194⟩,⟨Z1034,(R (R Z5349 u60 60) u124 124),Z1034,Z1034⟩,⟨(R u45 Z1892 45),(R (R Z6572 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2576 49)⟩,⟨⟨(R Z379 u16 16),Z3763,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1306 u81 81),(R (R Z5560 u23 23) u87 87),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2053,Z6971,Z2053,Z2053⟩,Z2781⟩,⟨⟨(R u107 Z554 107),(R (R Z4822 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1437 u60 60),(R (R Z5747 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2218 43),Z7430,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R Z3312 u124 124) 128),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,(R (R Z5055 u60 60) u124 124),Z970,Z970⟩,⟨Z1771,(R (R Z6134 u30 30) u94 94),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7776 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u22 Z257 22),Z3572,(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u22 Z1098 22),Z5390,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1962,Z6648,Z1962,Z1962⟩,(R Z2649 u60 60)⟩,⟨⟨(R u80 Z396 80),Z3825,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1342,(R (R Z5582 u23 23) u87 87),Z1342,Z1342⟩,⟨Z2069,(R (R Z7006 u30 30) u94 94),Z2069,Z2069⟩,Z2827⟩,⟨⟨(R u80 Z602 80),Z4860,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1489 u30 30),(R (R Z5780 u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2237 107),Z7526,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨Z139,Z3359,Z139,Z139⟩,⟨Z996,Z5239,Z996,Z996⟩,⟨(R u107 Z1827 107),(R (R Z6316 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2496 49),Z7833,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3632,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u22 Z1217 22),(R (R Z5517 u23 23) u87 87),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z1986,Z6796,Z1986,Z1986⟩,(R Z2678 u124 124)⟩,⟨⟨(R u14 Z466 14),Z3879,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1367,(R (R Z5635 u60 60) u124 124),Z1367,Z1367⟩,⟨Z2090,(R (R Z7142 u30 30) u94 94),Z2090,Z2090⟩,Z2853⟩,⟨⟨(R u109 Z664 109),(R (R Z4891 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,(R (R Z5815 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u107 Z2275 107),(R (R Z7601 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z176,Z3451,Z176,Z176⟩,⟨Z1018,(R (R Z5300 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1870,Z6456,Z1870,Z1870⟩,(R u49 Z2529 49)⟩,⟨⟨(R Z352 u87 87),Z3707,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1254,(R (R (R (R Z5539 u23 23) u60 60) u87 87) u124 124),Z1254,Z1254⟩,⟨Z2022,Z6905,Z2022,Z2022⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z508 u78 78),Z4783,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1409,(R (R Z5684 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2177,(R (R Z7248 u30 30) u94 94),Z2177,Z2177⟩,(R u128 Z2880 128)⟩,⟨⟨Z764,(R (R Z4967 u23 23) u87 87),Z764,Z764⟩,⟨Z1605,(R (R Z5854 u60 60) u124 124),Z1605,Z1605⟩,⟨(R u109 Z2319 109),(R (R Z7656 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3196 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z811 80),(R (R Z4975 u23 23) u87 87),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1617,(R (R Z5867 u60 60) u124 124),Z1617,Z1617⟩,⟨(R u109 Z2324 109),Z7664,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z183,Z3458,Z183,Z183⟩,⟨Z1023,(R (R Z5311 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1879,Z6476,Z1879,Z1879⟩,(R u113 Z2550 113)⟩,⟨⟨Z359,Z3716,Z359,Z359⟩,⟨Z1281,(R (R Z5544 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2038,Z6933,Z2038,Z2038⟩,(R u22 Z2749 22)⟩,⟨⟨(R u43 Z519 43),Z4794,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1414,(R (R Z5705 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2198,(R (R Z7263 u30 30) u94 94),Z2198,Z2198⟩,(R u128 Z2886 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3292 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R Z5033 u60 60) u124 124),Z924,Z924⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6034,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u109 Z2357 109),(R (R Z7737 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3506,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1040,Z5374,Z1040,Z1040⟩,⟨(R u109 Z1930 109),(R (R Z6582 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u80 Z384 80),Z3774,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1315,(R (R Z5567 u23 23) u87 87),Z1315,Z1315⟩,⟨Z2058,Z6982,Z2058,Z2058⟩,(R Z2786 u86 86)⟩,⟨⟨Z565,(R (R Z4835 u60 60) u124 124),Z565,Z565⟩,⟨Z1445,Z5754,Z1445,Z1445⟩,⟨(R u43 Z2225 43),(R (R Z7453 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2979⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5205 u60 60) u124 124),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1777,Z6186,Z1777,Z1777⟩,⟨(R Z2457 u16 16),(R (R Z7784 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z3591,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u22 Z1107 22),(R (R Z5405 u60 60) u124 124),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1972,Z6713,Z1972,Z1972⟩,(R Z2654 u60 60)⟩,⟨⟨Z406,Z3843,Z406,Z406⟩,⟨Z1353,Z5590,Z1353,Z1353⟩,⟨Z2078,(R (R Z7098 u30 30) u94 94),Z2078,Z2078⟩,(R Z2837 u87 87)⟩,⟨⟨(R u80 Z610 80),Z4868,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1505,Z5792,Z1505,Z1505⟩,⟨Z2242,(R (R Z7569 u30 30) u94 94),Z2242,Z2242⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨Z159,Z3392,Z159,Z159⟩,⟨Z1001,(R (R Z5255 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1841,Z6344,Z1841,Z1841⟩,(R u113 Z2511 113)⟩,⟨⟨Z330,Z3641,Z330,Z330⟩,⟨(R Z1226 u23 23),(R (R Z5525 u23 23) u87 87),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z1991,Z6824,Z1991,Z1991⟩,(R u49 Z2688 49)⟩,⟨⟨(R u14 Z478 14),Z3886,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1388,(R (R Z5651 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2096,Z7217,Z2096,Z2096⟩,(R u128 Z2868 128)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4900,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1579,Z5828,Z1579,Z1579⟩,⟨(R u45 Z2301 45),Z7639,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3232 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z821 80),(R (R Z4988 u60 60) u124 124),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R Z1623 u87 87),Z5871,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2328 109),Z7678,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z187,Z3465,Z187,Z187⟩,⟨Z1027,(R (R Z5330 u23 23) u87 87),Z1027,Z1027⟩,⟨Z1884,(R (R Z6498 u30 30) u94 94),Z1884,Z1884⟩,(R u113 Z2554 113)⟩,⟨⟨Z366,Z3741,Z366,Z366⟩,⟨Z1287,(R (R Z5549 u23 23) u87 87),Z1287,Z1287⟩,⟨Z2046,Z6947,Z2046,Z2046⟩,Z2762⟩,⟨⟨(R u43 Z530 43),(R (R Z4814 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1421,(R (R Z5722 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2203,Z7406,Z2203,Z2203⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3299 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z933 u81 81),(R (R Z5044 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1731,Z6062,Z1731,Z1731⟩,⟨(R u109 Z2363 109),Z7759,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3533,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1088,(R (R Z5379 u60 60) u124 124),Z1088,Z1088⟩,⟨Z1943,(R (R Z6590 u30 30) u94 94),Z1943,Z1943⟩,(R u113 Z2613 113)⟩,⟨⟨(R u80 Z388 80),Z3797,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1322,(R (R Z5571 u23 23) u87 87),Z1322,Z1322⟩,⟨Z2062,(R (R Z6992 u30 30) u94 94),Z2062,Z2062⟩,(R Z2811 u23 23)⟩,⟨⟨(R Z588 u16 16),Z4844,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1453,Z5763,Z1453,Z1453⟩,⟨(R u107 Z2229 107),(R (R Z7457 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R (R Z5228 u23 23) u87 87),Z989,Z989⟩,⟨(R Z1781 u97 97),Z6214,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z7789 u30 30) u94 94),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R Z295 u78 78),Z3613,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u22 Z1120 22) u30 30),(R (R Z5412 u60 60) u124 124),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨Z1979,(R (R Z6739 u30 30) u94 94),Z1979,Z1979⟩,Z2666⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,Z5607,Z1357,Z1357⟩,⟨Z2082,Z7114,Z2082,Z2082⟩,Z2841⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4876,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1510,(R (R Z5799 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z7586,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨Z164,Z3399,Z164,Z164⟩,⟨Z1005,(R (R Z5274 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1856,(R (R Z6366 u30 30) u94 94),Z1856,Z1856⟩,Z2522⟩,⟨⟨Z341,Z3675,Z341,Z341⟩,⟨Z1247,(R (R Z5530 u23 23) u87 87),Z1247,Z1247⟩,⟨Z1995,(R (R Z6850 u30 30) u94 94),Z1995,Z1995⟩,(R u113 Z2708 113)⟩,⟨⟨Z495,Z4747,Z495,Z495⟩,⟨Z1397,Z5662,Z1397,Z1397⟩,⟨Z2101,Z7228,Z2101,Z2101⟩,Z2872⟩,⟨⟨(R Z747 u16 16),Z4933,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1588,Z5834,Z1588,Z1588⟩,⟨(R u45 Z2311 45),Z7647,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3237,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u80 (R Z825 u78 78) 80),(R (R Z5009 u60 60) u124 124),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5976,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2332 45),Z7693,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z191,Z3493,Z191,Z191⟩,⟨Z1031,(R (R (R (R Z5337 u23 23) u60 60) u87 87) u124 124),Z1031,Z1031⟩,⟨Z1888,Z6552,Z1888,Z1888⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z375 u16 16),Z3760,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1302 u81 81),(R (R Z5555 u23 23) u87 87),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2050,Z6959,Z2050,Z2050⟩,Z2772⟩,⟨⟨(R u107 Z547 107),(R (R Z4819 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1430,Z5743,Z1430,Z1430⟩,⟨(R u43 Z2210 43),Z7424,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3306 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z958 u17 17) u23 23),Z5052,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1768,Z6082,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7772 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z244,Z3553,Z244,Z244⟩,⟨(R (R Z1093 u81 81) u86 86),Z5385,(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,⟨Z1955,Z6614,Z1955,Z1955⟩,Z2626⟩,⟨⟨(R u80 Z393 80),Z3816,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1336,(R (R Z5579 u23 23) u87 87),Z1336,Z1336⟩,⟨Z2066,(R (R Z7003 u30 30) u94 94),Z2066,Z2066⟩,Z2818⟩,⟨⟨(R u80 Z596 80),(R (R Z4856 u60 60) u124 124),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1465 u124 124),(R (R Z5771 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u107 Z2234 107),Z7502,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,(R (R (R (R Z5232 u23 23) u60 60) u87 87) u124 124),Z993,Z993⟩,⟨(R u107 Z1815 107),Z6304,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2491 49),Z7808,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3618,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u22 Z1214 22),(R (R Z5511 u23 23) u87 87),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1983,(R (R Z6784 u30 30) u94 94),Z1983,Z1983⟩,(R Z2675 u124 124)⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨Z1361,Z5627,Z1361,Z1361⟩,⟨Z2087,(R (R Z7139 u30 30) u94 94),Z2087,Z2087⟩,Z2847⟩,⟨⟨(R u109 Z659 109),Z4881,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1516 u94 94),(R (R Z5811 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2270 107),(R (R Z7598 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨Z173,Z3432,Z173,Z173⟩,⟨Z1009,Z5284,Z1009,Z1009⟩,⟨Z1866,(R (R Z6416 u30 30) u94 94),Z1866,Z1866⟩,(R u49 Z2526 49)⟩,⟨⟨(R Z349 u87 87),Z3690,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1251 u86 86) u87 87),(R (R Z5536 u23 23) u87 87),(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨Z2018,Z6889,Z2018,Z2018⟩,(R u113 Z2718 113)⟩,⟨⟨Z505,Z4773,Z505,Z505⟩,⟨Z1404,(R (R Z5677 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7234,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u80 Z753 80),Z4947,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1601,Z5843,Z1601,Z1601⟩,⟨(R u109 Z2315 109),(R (R Z7653 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u128 Z3242 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z5025,Z883,Z883⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5996 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z7703 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3500,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1036,Z5353,Z1036,Z1036⟩,⟨(R Z1913 u33 33),(R (R Z6574 u30 30) u94 94),(R Z1913 u33 33),(R Z1913 u33 33)⟩,(R u49 Z2579 49)⟩,⟨⟨Z380,Z3764,Z380,Z380⟩,⟨Z1307,(R (R Z5561 u23 23) u87 87),Z1307,Z1307⟩,⟨Z2054,Z6972,Z2054,Z2054⟩,(R Z2782 u86 86)⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z4823 u23 23) u60 60) u87 87) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1440,Z5748,Z1440,Z1440⟩,⟨(R u43 Z2221 43),Z7434,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2966⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 (R Z3313 u124 124) 128),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R (R Z5194 u23 23) u87 87),Z971,Z971⟩,⟨Z1772,(R (R Z6136 u30 30) u94 94),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7777 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u14 Z258 14),Z3574,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u22 Z1099 22),(R (R Z5394 u60 60) u124 124),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1964,Z6658,Z1964,Z1964⟩,(R Z2650 u60 60)⟩,⟨⟨(R u80 Z397 80),Z3827,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1343,(R (R Z5583 u23 23) u87 87),Z1343,Z1343⟩,⟨Z2072,(R (R Z7007 u30 30) u94 94),Z2072,Z2072⟩,Z2830⟩,⟨⟨(R u80 Z603 80),Z4861,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1490 u30 30),(R (R Z5783 u60 60) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2238 107),(R (R Z7532 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2999⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨Z997,(R (R Z5244 u60 60) u124 124),Z997,Z997⟩,⟨(R u107 Z1828 107),Z6324,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7834,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3633,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1218,(R (R (R (R Z5518 u23 23) u60 60) u87 87) u124 124),Z1218,Z1218⟩,⟨Z1987,Z6801,Z1987,Z1987⟩,(R Z2679 u124 124)⟩,⟨⟨(R u14 Z471 14),Z3880,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1371,Z5643,Z1371,Z1371⟩,⟨Z2091,(R (R Z7143 u30 30) u94 94),Z2091,Z2091⟩,Z2856⟩,⟨⟨(R Z665 u78 78),Z4894,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1573,Z5818,Z1573,Z1573⟩,⟨(R u107 Z2277 107),(R (R Z7602 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z177,Z3452,Z177,Z177⟩,⟨Z1019,(R (R Z5304 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1875,(R (R Z6458 u30 30) u94 94),Z1875,Z1875⟩,(R u49 Z2530 49)⟩,⟨⟨Z353,Z3708,Z353,Z353⟩,⟨Z1255,(R (R Z5540 u23 23) u87 87),Z1255,Z1255⟩,⟨Z2028,Z6906,Z2028,Z2028⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z510 u78 78),(R (R Z4785 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1410,(R (R Z5695 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2178,(R (R Z7257 u30 30) u94 94),Z2178,Z2178⟩,(R u128 Z2881 128)⟩,⟨⟨Z776,(R (R Z4968 u23 23) u87 87),Z776,Z776⟩,⟨Z1608,(R (R Z5857 u60 60) u124 124),Z1608,Z1608⟩,⟨(R u109 Z2320 109),(R (R Z7657 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33651 ok33651)
