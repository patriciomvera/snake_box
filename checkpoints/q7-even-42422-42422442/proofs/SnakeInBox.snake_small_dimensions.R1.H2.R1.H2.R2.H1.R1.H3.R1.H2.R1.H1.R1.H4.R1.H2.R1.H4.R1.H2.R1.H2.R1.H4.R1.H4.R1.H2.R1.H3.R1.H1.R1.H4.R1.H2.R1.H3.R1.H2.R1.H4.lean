import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s26286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214598504502) (lf 57349) (lf 57349)) (node (lf 1071961176731336846) (lf 927841584031383596) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728659) (lf 1153051256106614792) (lf 1728659) (lf 1728659)) (node (lf 7986896951) (lf 1098986069003108412) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 954846689523597328) (lf 13892706439) (lf 13892706439)) (node (lf 532535) (lf 8855301948771138011194) (lf 532535) (lf 532535)) (node (lf 2056395) (lf 765702107344224292) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 10551960982613777399830) (lf 131949449314320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325111) (lf 950352989795991572) (lf 12819325111) (lf 12819325111)) (node (lf 9003074085041038983332) (lf 792723698397610020) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490145)) (node (node (lf 57727649128485) (lf 864777994169057310) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 140752455090226) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503584177088541573198) (lf 9002812842170206535722) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 878304192119652376))) (node (node (node (lf 1006706695) (lf 1144016570873266234) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161333628944) (lf 1008911876090232876) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 581655) (lf 882783596854083598) (lf 581655) (lf 581655)) (node (lf 2056427) (lf 8560226103384309628990) (lf 2056427) (lf 2056427))) (node (node (lf 1677893651) (lf 819747494782369808) (lf 1677893651) (lf 1677893651)) (node (lf 8120508441) (lf 1144016568390189114) (lf 8120508441) (lf 8120508441)) (node (lf 1585320401457348696) (lf 93469226270762) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227941)) (node (node (lf 123708011454623) (lf 900803493190008856) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 129757338665068) (lf 106115691323553) (lf 106115691323553)) (node (lf 66528037642281) (lf 1044925280483246116) (lf 66528037642281) (lf 66528037642281)) (lf 3162479)) (node (node (lf 128104447385737) (lf 7379562407478526738462) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663173) (lf 140752455336016) (lf 1663173) (lf 1663173)) (node (lf 9372026984762366017742) (lf 9003056036550084984874) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107212987269150))) (node (node (node (lf 40133852274697) (lf 1008916280780783688) (lf 40133852274697) (lf 40133852274697)) (node (lf 417813) (lf 116556286296108) (lf 417813) (lf 417813)) (node (lf 9076798002143725928598) (lf 6567779561946705330196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884496544902529118)) (node (node (lf 12282175639) (lf 139646432804880) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078634) (lf 1008911877701107776) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 129753110380604) (lf 1990885) (lf 1990885)) (lf 3244337)) (node (node (lf 11275640994) (lf 8855274908481676066840) (lf 11275640994) (lf 11275640994)) (node (lf 11953940559313576148996) (lf 1062972118612672548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080992019110461608) (lf 8707908128071660404772) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359103)) (node (node (lf 33538124898341) (lf 954855485616783400) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717199) (lf 140748226887688) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107185) (lf 1153025970023153712) (lf 132507192107185) (lf 132507192107185)) (lf 1144021518340046878))) (node (node (node (lf 109962438312073) (lf 1144037463741677664) (lf 109962438312073) (lf 109962438312073)) (node (lf 7852236821) (lf 864791192066850870) (lf 7852236821) (lf 7852236821)) (node (lf 1008925627771322520) (lf 8707664924895688933396) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 17249067201)) (node (node (lf 972865490711134344) (lf 1080969471201902608) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638576148511) (lf 1080987063925211232) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258181) (lf 140753058922600) (lf 7047258181) (lf 7047258181)) (lf 3424585)) (node (node (lf 15503646887) (lf 8855392002071987912728) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 140752455024682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639371844329750628) (lf 1098969576328626214) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 109964249595920)) (node (node (lf 16040583345) (lf 9371810772940340330536) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192721) (lf 7231916385199915925512) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107209818288) (lf 1062947375842558002) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 123156241842220)))) (node (node (node (node (lf 1204359) (lf 900827140340645946) (lf 1204359) (lf 1204359)) (node (lf 26941055115281) (lf 100063611633708) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762089264516544363790356) (lf 1044923084010487822) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 1071971067906097212) (lf 17114783975) (lf 17114783975))) (node (node (lf 44531361898505) (lf 1143997876691730448) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362526745) (lf 8265042167208377647162) (lf 4362526745) (lf 4362526745)) (node (lf 6510321749) (lf 855774099891798052) (lf 6510321749) (lf 6510321749)) (lf 3293455)) (node (node (lf 105014166282383) (lf 8855148807692109463576) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325179) (lf 116009483894820) (lf 17114325179) (lf 17114325179)) (node (lf 7986798631) (lf 8560081973902582349860) (lf 7986798631) (lf 7986798631)) (lf 3195235)) (node (node (lf 3288670217) (lf 1008893184392396830) (lf 3288670217) (lf 3288670217)) (node (lf 128107668906121) (lf 129756532932668) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192058063) (lf 1044928579018129450) (lf 132507192058063) (lf 132507192058063)) (lf 927831143637172248))) (node (node (node (lf 4765048839) (lf 927847087293972544) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607913) (lf 927851479636181036) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827033) (lf 1071934784022216718) (lf 1827033) (lf 1827033)) (node (lf 17114816699) (lf 8707800059272789360708) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268876947) (lf 954855485616750608) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487979) (lf 8855337980866691924032) (lf 33539064487979) (lf 33539064487979)) (node (lf 141302345375905) (lf 140748898172970) (lf 141302345375905) (lf 141302345375905)) (lf 3211559)) (node (node (lf 123708011454617) (lf 1080947480969183256) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115624206496) (lf 17181696160) (lf 106115624206496) (lf 106115624206496)) (node (lf 108807456308923179341512744) (lf 140748494700580) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457393)) (node (node (lf 8560081976655523119240) (lf 9371810767442782191646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1941701) (lf 6493893499862860808200) (lf 1941701) (lf 1941701)) (node (lf 62129856946225) (lf 801737494722134064) (lf 62129856946225) (lf 62129856946225)) (lf 878304192522305566))) (node (node (node (lf 79791760605864921497911300) (lf 1144024267454660680) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7852236851) (lf 1144037459110920236) (lf 7852236851) (lf 7852236851)) (node (lf 5973385241) (lf 1153011674492731412) (lf 5973385241) (lf 5973385241)) (lf 115457101795695841518534718)) (node (node (lf 12282224791) (lf 1008906378532012048) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 927851482454802504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 882809991307231294) (lf 1990887) (lf 1990887)) (lf 3277119)) (node (node (lf 15302172834) (lf 7600923333064909127704) (lf 15302172834) (lf 15302172834)) (node (lf 15369576645) (lf 1004399485067329574) (lf 15369576645) (lf 15369576645)) (node (lf 1080992018976014504) (lf 1153055656032239652) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473791)) (node (node (lf 59926672416805) (lf 7084369471799921393704) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297806) (lf 7231862342004387381256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419363537) (lf 8560226095687728234544) (lf 141303419363537) (lf 141303419363537)) (lf 107213658980392))) (node (node (node (lf 17043571204107) (lf 139646433427491) (lf 17043571204107) (lf 17043571204107)) (node (lf 34638307680295) (lf 8265069186607118663734) (lf 34638307680295) (lf 34638307680295)) (node (lf 680011) (lf 882786895388966932) (lf 680011) (lf 680011)) (lf 17248821441)) (node (node (lf 1302683) (lf 1008916274136809488) (lf 1302683) (lf 1302683)) (node (lf 11732417495893935570974) (lf 1004393985495842824) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7852564549) (lf 7674593222366639472676) (lf 7852564549) (lf 7852564549)) (lf 3539279)) (node (node (lf 26940786663461) (lf 1080947481506611224) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 950367285326413872) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639371844329701420) (lf 8707908129171172032550) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 123158389325840)) (node (node (lf 16040419495) (lf 900812292504485928) (lf 16040419495) (lf 16040419495)) (node (lf 16174948559) (lf 855758700152324104) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 8707718984583891894322) (lf 16577896691) (lf 16577896691)) (lf 10939727916)))) (node (node (node (node (lf 1597587) (lf 1008908582051905594) (lf 1597587) (lf 1597587)) (node (lf 62125695672337) (lf 954865381221548076) (lf 62125695672337) (lf 62125695672337)) (node (lf 972894631594852500) (lf 738668408241160206) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121131113) (lf 1071984262045827132) (lf 8121131113) (lf 8121131113))) (node (node (lf 10035389090457605750792) (lf 864777994168942608) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 532521) (lf 8265069188806141919290) (lf 532521) (lf 532521)) (node (lf 778271) (lf 1071946882005975076) (lf 778271) (lf 778271)) (lf 3359007)) (node (node (lf 8191210140627843104910) (lf 7379454317788934766616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551833759) (lf 14161281084) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638257863) (lf 7674647265562168016932) (lf 15638257863) (lf 15638257863)) (lf 3228009)) (node (node (lf 97318121824421) (lf 6863008537417445982238) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 17180647484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194319) (lf 140748897353770) (lf 16175194319) (lf 16175194319)) (lf 1080953530968047640))) (node (node (node (lf 13355786375) (lf 1008911880586788928) (lf 13355786375) (lf 13355786375)) (node (lf 133603213631667) (lf 109959216431148) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728711) (lf 8781695092272004923406) (lf 1728711) (lf 1728711)) (node (lf 17249034477) (lf 8781713142954398154832) (lf 17249034477) (lf 17249034477))) (node (node (lf 116558434312338) (lf 102258474057744) (lf 116558434312338) (lf 116558434312338)) (node (lf 94905178124558541550665754) (lf 8265069192104676802624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564843680) (lf 140749300826160) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326247)) (node (node (lf 352291) (lf 7084369463003828371480) (lf 352291) (lf 352291)) (node (lf 1153027620231053472) (lf 950356289404665892) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132506789404873) (lf 8560172045895129923620) (lf 132506789404873) (lf 132506789404873)) (lf 3375481)) (node (node (lf 1400875) (lf 8855392005370522796062) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 7674512142180183867400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 936845484885508144) (lf 62129722695761) (lf 62129722695761)) (lf 927848736225869854))) (node (node (node (lf 92919001325703) (lf 113262784872526) (lf 92919001325703) (lf 92919001325703)) (node (lf 499749) (lf 7084387493895012302902) (lf 499749) (lf 499749)) (node (lf 8120901705) (lf 765693304540315668) (lf 8120901705) (lf 8120901705)) (lf 140204578889919)) (node (node (lf 1677893641) (lf 900822184887795728) (lf 1677893641) (lf 1677893641)) (node (lf 4362575917) (lf 1144024264971583560) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 1062957274937262148) (lf 1925315) (lf 1925315)) (lf 3522881)) (node (node (lf 10847144904496058220550) (lf 8265042148516679974936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 1004399485335765034) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 8707655927592038826022) (lf 16040960235) (lf 16040960235)) (lf 107212584452112)) (node (node (lf 11879669927) (lf 837761897721184296) (lf 11879669927) (lf 11879669927)) (node (lf 62127843434569) (lf 1153011673687425032) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347121) (lf 8781695110963702595632) (lf 141303419347121) (lf 141303419347121)) (lf 105557411594275))) (node (node (node (lf 43432789811215) (lf 711652306021711888) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322675) (lf 8855446061760190873654) (lf 135802505322675) (lf 135802505322675)) (node (lf 614427) (lf 1071938082557100052) (lf 614427) (lf 614427)) (lf 3187075)) (node (node (lf 12550660251) (lf 954876376337989648) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 122604673794056) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638241477) (lf 6567806592340562624548) (lf 15638241477) (lf 15638241477)) (lf 3424599)) (node (node (lf 3288670247) (lf 6862945487022662680606) (lf 3288670247) (lf 3288670247)) (node (lf 57729259970569) (lf 1044951123838697520) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177957) (lf 7231916403891613597738) (lf 16175177957) (lf 16175177957)) (lf 139651063988240)) (node (node (lf 12819161231) (lf 927833890268758056) (lf 12819161231) (lf 12819161231)) (node (lf 16174948553) (lf 1062924286098374664) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 1044939574134423612) (lf 2007157) (lf 2007157)) (lf 837769597188259894)))) (node (node (node (node (lf 4630585349) (lf 102262634922019) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446929) (lf 1144016568389681196) (lf 62126769446929) (lf 62126769446929)) (node (lf 974937) (lf 765690006005432334) (lf 974937) (lf 974937)) (node (lf 8523833451) (lf 1099008059235991612) (lf 8523833451) (lf 8523833451))) (node (node (lf 10134659219) (lf 1008893184392282128) (lf 10134659219) (lf 10134659219)) (node (lf 991273) (lf 954865383637680186) (lf 991273) (lf 991273)) (node (lf 1826975) (lf 855775199403425830) (lf 1826975) (lf 1826975)) (lf 3490079)) (node (node (lf 12953329823) (lf 9371702677753190219800) (lf 12953329823) (lf 12953329823)) (node (lf 4362592317) (lf 116012436684880) (lf 4362592317) (lf 4362592317)) (node (lf 15503777959) (lf 1153019372147982372) (lf 15503777959) (lf 15503777959)) (lf 3195245)) (node (node (lf 128104984289447) (lf 7084387480700872769566) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695947) (lf 1071979320820219984) (lf 1695947) (lf 1695947)) (node (lf 140203773452495) (lf 8560226092389193351210) (lf 140203773452495) (lf 140203773452495)) (lf 1144003925751349272))) (node (node (node (lf 7305658333200028598407) (lf 105564055994432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089971177395601554) (lf 113257751363628) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023647) (lf 801728704534691860) (lf 2023647) (lf 2023647)) (node (lf 17181917420) (lf 9003074085033454960744) (lf 17181917420) (lf 17181917420))) (node (node (lf 3691241495) (lf 116553870049296) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610987) (lf 8855392024062220468288) (lf 138001528610987) (lf 138001528610987)) (node (lf 876647) (lf 104464342564924) (lf 876647) (lf 876647)) (lf 3326251)) (node (node (lf 1466531) (lf 819738703118647320) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 950373881590972452) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 8707800041680603316260) (lf 132506789388457) (lf 132506789388457)) (lf 3506553)) (node (node (lf 128655344099490) (lf 1144001175227400222) (lf 128655344099490) (lf 128655344099490)) (node (lf 100949364644899552838074382) (lf 855771899257929736) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510795824) (lf 1098975073886765104) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1080971123556745246))) (node (node (node (lf 92369178402950) (lf 1080987066810892384) (lf 92369178402950) (lf 92369178402950)) (node (lf 958501) (lf 7379562420672666271798) (lf 958501) (lf 958501)) (node (lf 14564368537) (lf 792714902304587796) (lf 14564368537) (lf 14564368537)) (lf 9445881518900173848766)) (node (node (lf 720660063086346376) (lf 900825483422728208) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956091) (lf 1144027563506466894) (lf 69823350956091) (lf 69823350956091)) (node (lf 1597603) (lf 1071971071261786192) (lf 1597603) (lf 1597603)) (lf 3227973)) (node (node (lf 15503532199) (lf 8855364980474223640600) (lf 15503532199) (lf 15503532199)) (node (lf 13490512007) (lf 950367284923760682) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 936839987327369254) (lf 16040943787) (lf 16040943787)) (lf 102265520603152)) (node (node (lf 12819243175) (lf 7822284270745919422504) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434513) (lf 765686707470549000) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419117745) (lf 9003074054247129382960) (lf 141303419117745) (lf 141303419117745)) (lf 113260637044780))) (node (node (node (lf 9961593097067841052678) (lf 837753097467133968) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1107989974220161174) (lf 7379562422871689527354) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056415) (lf 8707800032884510294036) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 1319061) (lf 116556286296080) (lf 1319061) (lf 1319061)) (node (lf 140200686117047) (lf 950373880114577422) (lf 140200686117047) (lf 140200686117047)) (node (lf 15906676901) (lf 8560054952304818077732) (lf 15906676901) (lf 15906676901)) (lf 3375457)) (node (node (lf 7046766631) (lf 756691606870229022) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527527676485877768) (lf 1098994319367241776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 9002803834970951778346) (lf 1957999) (lf 1957999)) (lf 107212584615960)) (node (node (lf 855780697633505422) (lf 1144006672785539112) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 696403) (lf 8560226073697495678984) (lf 696403) (lf 696403)) (node (lf 134706416615636) (lf 936856480001851452) (lf 134706416615636) (lf 134706416615636)) (lf 927848737836482614))))) (node (node (node (node (node (lf 90117) (lf 1144014371850010678) (lf 90117) (lf 90117)) (node (lf 1071961176328683662) (lf 954863182198259756) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1744981) (lf 738678309348737038) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 140750642249788) (lf 8523800631) (lf 8523800631))) (node (node (lf 13892837519) (lf 1008889885857349648) (lf 13892837519) (lf 13892837519)) (node (lf 450601) (lf 864793391090106426) (lf 450601) (lf 450601)) (node (lf 1663131) (lf 792723705108496420) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 10551960982613777399822) (lf 139646433427472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911309471) (lf 950356288330924052) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449944167) (lf 7010555471708161441828) (lf 7449944167) (lf 7449944167)) (lf 3514795)) (node (node (lf 2751766537) (lf 900806791724892190) (lf 2751766537) (lf 2751766537)) (node (lf 114912455598217) (lf 122608297689148) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584177088541540430) (lf 855777391849996330) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 864780748853870616))) (node (node (node (lf 2617319431) (lf 1144021520219095098) (lf 2617319431) (lf 2617319431)) (node (lf 12953460905) (lf 1080969471201902636) (lf 12953460905) (lf 12953460905)) (node (lf 974871) (lf 936826793187835918) (lf 974871) (lf 974871)) (node (lf 2056379) (lf 8707800055974254477374) (lf 2056379) (lf 2056379))) (node (node (lf 5704425491) (lf 864783491727163408) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 7600959383852160712768) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348688) (lf 936842191719497770) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309861)) (node (node (lf 12953329817) (lf 927825091356885016) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744817) (lf 130856044986478) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129453998121) (lf 1062939679261163556) (lf 62129453998121) (lf 62129453998121)) (lf 3285391)) (node (node (lf 128104984289417) (lf 7600923336363444011038) (lf 128104984289417) (lf 128104984289417)) (node (lf 1941707) (lf 140753327874156) (lf 1941707) (lf 1941707)) (node (lf 1974385) (lf 8781713122063677227050) (lf 1974385) (lf 1974385)) (lf 819744752982736926))) (node (node (node (lf 40134926016521) (lf 1080973874818842696) (lf 40134926016521) (lf 40134926016521)) (node (lf 958515) (lf 1144030862041055276) (lf 958515) (lf 958515)) (node (lf 6510288981) (lf 738671706776043540) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902398014)) (node (node (lf 10671546515) (lf 837769590141796368) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 1080969471739166784) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 130852622024764) (lf 1876163) (lf 1876163)) (lf 3309873)) (node (node (lf 125355601207458) (lf 837753101628162072) (lf 125355601207458) (lf 125355601207458)) (node (lf 97926681115941660810297348) (lf 140751649669156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8855486620552901755048) (lf 1153049058962374692) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3383707)) (node (node (lf 59926403964965) (lf 1008898681950535720) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 6272631650169745866760) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363561) (lf 7674728336952530599984) (lf 141303419363561) (lf 141303419363561)) (lf 837761900606865448))) (node (node (node (lf 2885804043) (lf 131954482544752) (lf 2885804043) (lf 2885804043)) (node (lf 7852040213) (lf 9371810780636921724982) (lf 7852040213) (lf 7852040213)) (node (lf 761931) (lf 9002812830075578630164) (lf 761931) (lf 761931)) (lf 141304358904001)) (node (node (lf 972865490711117960) (lf 105561169854480) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823216705591) (lf 9372026976508780085344) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258149) (lf 1071986464424575084) (lf 7047258149) (lf 7047258149)) (lf 3359055)) (node (node (lf 127005875298439) (lf 954846691940007960) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 950357389721616432) (lf 1646665) (lf 1646665)) (node (lf 13429734148749317144620) (lf 140748628918310) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 116559171977232)) (node (node (lf 16040468623) (lf 7600959370658021179432) (lf 16040468623) (lf 16040468623)) (node (lf 12396716465226540187664) (lf 8560081958509419560968) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818463007429755056) (lf 1071954575231516722) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 123158389325868)))) (node (node (node (node (lf 1335431) (lf 927848738104918074) (lf 1335431) (lf 1335431)) (node (lf 62125695672361) (lf 1144014369366392876) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632852) (lf 1098966279539032078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 1098992666072973372) (lf 17114783927) (lf 17114783927))) (node (node (lf 44533509398543) (lf 756691601501437968) (lf 44533509398543) (lf 44533509398543)) (node (lf 8120705079) (lf 8855337977568157040698) (lf 8120705079) (lf 8120705079)) (node (lf 794719) (lf 936838893184614436) (lf 794719) (lf 794719)) (lf 3457297)) (node (node (lf 105014031999119) (lf 756688303235072024) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866527) (lf 122606553661476) (lf 140200551866527) (lf 140200551866527)) (node (lf 6912794663) (lf 8707655926492527198244) (lf 6912794663) (lf 6912794663)) (lf 3309923)) (node (node (lf 7046832169) (lf 1080950779504066590) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 129757338239036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194343) (lf 1062942977796046890) (lf 16175194343) (lf 16175194343)) (lf 927848735823216664))) (node (node (node (lf 9597689991) (lf 927848738507571264) (lf 9597689991) (lf 9597689991)) (node (lf 131954281685160) (lf 954873077803057196) (lf 131954281685160) (lf 131954281685160)) (node (lf 1777863) (lf 140747018305550) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 1153051260133146692) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108257235091) (lf 1080956277062172688) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 900825486644019264) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214564909264) (lf 96767761154096) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3227943)) (node (node (lf 1008911880453079192) (lf 83570937135128) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140750441922736) (lf 1004393987374891044) (lf 140750441922736) (lf 140750441922736)) (node (lf 108807751456828358694338600) (lf 7674701308757696561188) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3482023)) (node (node (lf 1044928033423917192) (lf 8855337962174994251806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 129756332376260) (lf 639585917903945736) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856913489) (lf 9002812845468741419056) (lf 62129856913489) (lf 62129856913489)) (lf 864780749256523806))) (node (node (node (lf 79791760605869319544422404) (lf 1144024269602144328) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3422855189) (lf 131949449314348) (lf 3422855189) (lf 3422855189)) (node (lf 6510288969) (lf 747678906030800916) (lf 6510288969) (lf 6510288969)) (lf 141304358985967)) (node (node (lf 12282159239) (lf 1080963973643681808) (lf 12282159239) (lf 12282159239)) (node (lf 4362575931) (lf 954873080219074632) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 1044939577892864062) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 1368103) (lf 8855301930079440338968) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 1044957720237375526) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976939) (lf 765703200144965670) (lf 7449976939) (lf 7449976939)) (lf 3506559)) (node (node (lf 59927477755949) (lf 8855256902879259574312) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092016033906830) (lf 7674584199774221926408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363505) (lf 8707800048277673082928) (lf 141303419363505) (lf 141303419363505)) (lf 100066497314860))) (node (node (node (lf 43431850270731) (lf 139648916504696) (lf 43431850270731) (lf 43431850270731)) (node (lf 34638307581975) (lf 927841586850152502) (lf 34638307581975) (lf 34638307581975)) (node (lf 1007699) (lf 936830091722719252) (lf 1007699) (lf 1007699)) (lf 141303419248833)) (node (node (lf 1269907) (lf 1080973869248479248) (lf 1269907) (lf 1269907)) (node (lf 11732696719620923932726) (lf 950352988990685192) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6778560549) (lf 8560036937906308562980) (lf 6778560549) (lf 6778560549)) (lf 3293521)) (node (node (lf 2751782949) (lf 9372026936926361485336) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 1004410480854859824) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177963) (lf 1153051258119880742) (lf 16175177963) (lf 16175177963)) (lf 131954482479120)) (node (node (lf 12819193999) (lf 9371846801737359360040) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595529) (lf 882780298319200264) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662515) (lf 9003074055346641010738) (lf 16443662515) (lf 16443662515)) (lf 13087211564)))) (node (node (node (node (lf 106663500726406) (lf 1008913531397734458) (lf 106663500726406) (lf 106663500726406)) (node (lf 35737416572945) (lf 1008908577555300396) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098997070630109332) (lf 7674584203072756809742) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13872496543863466164312) (lf 1099005860212703292) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1225023082331250702) (lf 900806791724777488) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 532505) (lf 8855364999165921312826) (lf 532505) (lf 532505)) (node (lf 1843423) (lf 1098968479770247204) (lf 1843423) (lf 1843423)) (lf 3408159)) (node (node (lf 8191210140627843072142) (lf 7822176175558769311768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 14966587452) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 8707664933691781955620) (lf 15638257831) (lf 15638257831)) (lf 3309929)) (node (node (lf 92919941079177) (lf 7084369466302363254814) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 17181696060) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773485263) (lf 8707718980185845383210) (lf 140203773485263) (lf 140203773485263)) (lf 1080971123154092056))) (node (node (node (lf 10134610055) (lf 1008913531800387648) (lf 10134610055) (lf 10134610055)) (node (lf 133603213598867) (lf 1144024264971190316) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023635) (lf 1153049057485979662) (lf 2023635) (lf 2023635)) (node (lf 16846332141) (lf 1153051260938453072) (lf 16846332141) (lf 16846332141))) (node (node (lf 1237015) (lf 105557411594256) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8855365002464456196160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397715736690848) (lf 97867272781874) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162411)) (node (node (lf 1351843) (lf 7600878297068635340824) (lf 1351843) (lf 1351843)) (node (lf 140750441808032) (lf 1004399484933111844) (lf 140750441808032) (lf 140750441808032)) (node (lf 132506789404841) (lf 8707745998485074772004) (lf 132506789404841) (lf 132506789404841)) (lf 3408249)) (node (node (lf 10994736873683535806474) (lf 8855446048566051340318) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100948774286038799349235726) (lf 738678308946083848) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695729) (lf 1044931877553012784) (lf 62129722695729) (lf 62129722695729)) (lf 954870333990141982))) (node (node (node (lf 110511187370119) (lf 1144027568137027662) (lf 110511187370119) (lf 110511187370119)) (node (lf 499733) (lf 8855274924974350483510) (lf 499733) (lf 499733)) (node (lf 8120901657) (lf 8707628896098669903892) (lf 8120901657) (lf 8120901657)) (lf 9445881521099734106334)) (node (node (lf 10330573011789929414664) (lf 954865381221548048) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 8855392031758801862734) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1071964474192019524) (lf 1925283) (lf 1925283)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 8855337958876459368472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302198343) (lf 950357389318963242) (lf 5302198343) (lf 5302198343)) (node (lf 15906726059) (lf 801731997163995174) (lf 15906726059) (lf 15906726059)) (lf 107212987154448)) (node (node (lf 12819243179) (lf 9371783751342576058408) (lf 12819243179) (lf 12819243179)) (node (lf 44535523123217) (lf 747672308961034248) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419314385) (lf 9003056039848619868208) (lf 141303419314385) (lf 141303419314385)) (lf 105564055535660))) (node (node (node (lf 9961376916589078724614) (lf 756688302966505488) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 135801968418983) (lf 1080963974181027894) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007643) (lf 1098959680723976212) (lf 1007643) (lf 1007643)) (lf 3195139)) (node (node (lf 12550627475) (lf 113257751363600) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117051) (lf 1044957718224109576) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638241445) (lf 765702100633337892) (lf 15638241445) (lf 15638241445)) (lf 3473751)) (node (node (lf 26940786663433) (lf 7084306415907579953182) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 1044957720908464176) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177957) (lf 7674638261661448142890) (lf 16175177957) (lf 16175177957)) (lf 878288798956634136)) (node (node (lf 16040583335) (lf 8855392010868080934952) (lf 16040583335) (lf 16040583335)) (node (lf 16175079633) (lf 1071931485487333384) (lf 16175079633) (lf 16175079633)) (node (lf 8121131093) (lf 1062953972912341052) (lf 8121131093) (lf 8121131093)) (lf 878304194132918326)))) (node (node (node (node (lf 2483200005) (lf 102265521111098) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132547092496) (lf 900825483422728236) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 729111) (lf 8707628892800135020558) (lf 729111) (lf 729111)) (node (lf 8523833403) (lf 140753326932028) (lf 8523833403) (lf 8523833403))) (node (node (lf 12013707411) (lf 1080950779503951888) (lf 12013707411) (lf 12013707411)) (node (lf 991257) (lf 8855446063959214129210) (lf 991257) (lf 991257)) (node (lf 1843297) (lf 1044926383753330726) (lf 1843297) (lf 1843297)) (lf 3522847)) (node (node (lf 15100813471) (lf 819738698689380376) (lf 15100813471) (lf 15100813471)) (node (lf 4362592305) (lf 122609506451536) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266164902) (lf 855774093315112996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244397)) (node (node (lf 128104447402121) (lf 8855274911780210950174) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925323) (lf 1098994321514725456) (lf 1925323) (lf 1925323)) (node (lf 17114718439) (lf 8707800044979138199594) (lf 17114718439) (lf 17114718439)) (lf 1144021517937393688))) (node (node (node (lf 1122313) (lf 107215269593152) (lf 1122313) (lf 1122313)) (node (lf 1089973376418857106) (lf 1144027563506122796) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023623) (lf 87970862825492) (lf 2023623) (lf 2023623)) (node (lf 16779215084) (lf 1153051262549065832) (lf 16779215084) (lf 16779215084))) (node (node (lf 10268893331) (lf 123151745122320) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 954868682172563520) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 107762877497404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391789)) (node (node (lf 1351717) (lf 9371765728147973521432) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1004417077119418404) (lf 1663171) (lf 1663171)) (node (lf 128108474212521) (lf 8781587017975575740452) (lf 128108474212521) (lf 128108474212521)) (lf 3187075)) (node (node (lf 26941055131685) (lf 819747494782402600) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858300615) (lf 936836692550746120) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488242360368) (lf 140749300006960) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 89620801847326))) (node (node (node (lf 109961364447366) (lf 1080987068958376032) (lf 109961364447366) (lf 109961364447366)) (node (lf 958485) (lf 7600923349557583544374) (lf 958485) (lf 958485)) (node (lf 15101272265) (lf 8707655917696434176020) (lf 15101272265) (lf 15101272265)) (lf 9408965512754617893054)) (node (node (lf 7969714099905612644488) (lf 927847081589604368) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211743) (lf 1008922872817385556) (lf 35738356211743) (lf 35738356211743)) (node (lf 8929278100447367282850) (lf 140751448309840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509)) (node (node (lf 100616656707719) (lf 927825094175735832) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 1044951123436044330) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 1044926379994873894) (lf 15772246187) (lf 15772246187)) (lf 107214866432016)) (node (node (lf 11879637135) (lf 8265006128515753967656) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192777) (lf 7674611221371986198536) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107210014928) (lf 1153051258790969392) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 113262784528428))) (node (node (node (lf 9961593097067773902854) (lf 864774695634010128) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1107986125593821334) (lf 7600923351756606799930) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826971) (lf 1153035863748902932) (lf 1826971) (lf 1826971)) (lf 3178761)) (node (node (lf 10738679956) (lf 1144030862041055248) (lf 10738679956) (lf 10738679956)) (node (lf 12953575583) (lf 1071979316391034894) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 8707628904894762926116) (lf 16443547845) (lf 16443547845)) (lf 3408225)) (node (node (lf 57727112241161) (lf 9371702681051725103134) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 1099000916437008432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826572574799) (lf 1153018273038991402) (lf 69826572574799) (lf 69826572574799)) (lf 819744752580083736)) (node (node (lf 1071961176731369638) (lf 837769590141796396) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1745107) (lf 8707800026287440527368) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 1044942872669356092) (lf 2023543) (lf 2023543)) (lf 1008913531129298998))))) (node (node (node (node (node (lf 90119) (lf 864793393975787578) (lf 90119) (lf 90119)) (node (lf 1450033) (lf 1008906378532012076) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 801728704132038670) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 1044949469739221052) (lf 17114783987) (lf 17114783987))) (node (node (lf 113260302033030) (lf 1080947480969019408) (lf 113260302033030) (lf 113260302033030)) (node (lf 450585) (lf 9371810782835944980538) (lf 450585) (lf 450585)) (node (lf 2056347) (lf 801730904363253796) (lf 2056347) (lf 2056347)) (lf 3162383)) (node (node (lf 10551960982613777367054) (lf 711652306961285144) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866551) (lf 116008409333780) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047274535) (lf 7231916400593078714404) (lf 7047274535) (lf 7047274535)) (lf 3539297)) (node (node (lf 7046766629) (lf 927828389891768350) (lf 7046766629) (lf 7046766629)) (node (lf 128106595131529) (lf 116012436029500) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192090831) (lf 882798990016872490) (lf 132507192090831) (lf 132507192090831)) (lf 878307490654584856))) (node (node (node (lf 2617368583) (lf 900825489529700416) (lf 2617368583) (lf 2617368583)) (node (lf 16174686377) (lf 105561169854508) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038938879508502) (lf 1044913185855340558) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816755) (lf 8781587032269226901566) (lf 17114816755) (lf 17114816755))) (node (node (lf 1677893637) (lf 900812289282998288) (lf 1677893637) (lf 1677893637)) (node (lf 34638710399027) (lf 7822320312737077985344) (lf 34638710399027) (lf 34638710399027)) (node (lf 1585320401457315920) (lf 1062942981286101034) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326245)) (node (node (lf 15100813465) (lf 954846689523761176) (lf 15100813465) (lf 15100813465)) (node (lf 141300197744801) (lf 130856850292846) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500509225) (lf 1071946878650122276) (lf 66527500509225) (lf 66527500509225)) (lf 3342703)) (node (node (lf 792726454291169416) (lf 8855301933377975222302) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1712325) (lf 140753462091886) (lf 1712325) (lf 1712325)) (node (lf 62129856946281) (lf 9003074050948594499626) (lf 62129856946281) (lf 62129856946281)) (lf 878301993499017246))) (node (node (node (lf 40134926082057) (lf 109962102505544) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094058533) (lf 1080987063388209196) (lf 4094058533) (lf 4094058533)) (node (lf 5973385289) (lf 8707601874500905631764) (lf 5973385289) (lf 5973385289)) (lf 14093884496544365527102)) (node (node (lf 12282159251) (lf 864791188308672528) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 9372026958916594040896) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 134151156957244) (lf 1876131) (lf 1876131)) (lf 3326257)) (node (node (lf 125355601207458) (lf 9371783742546483036184) (lf 125355601207458) (lf 125355601207458)) (node (lf 11953940565910645915652) (lf 140752454975524) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1049465172316979368) (lf 8781713118765142343716) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408255)) (node (node (lf 59927477723179) (lf 92367030157352) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297862) (lf 6493992579054663139336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 8560172052492199690288) (lf 132507192074449) (lf 132507192074449)) (lf 878307491728326696))) (node (node (node (lf 5033287691) (lf 1144046257687216240) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 8855337975369133785142) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 1153019371074240532) (lf 1007709) (lf 1007709)) (lf 17248952545)) (node (node (lf 1269787) (lf 1144019866924613648) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 1144046255204139120) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693637) (lf 6494001601647080685604) (lf 7315693637) (lf 7315693637)) (lf 3440975)) (node (node (lf 8486322021408760414342) (lf 9371900836136794882072) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 116010288382000) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429734148749317144620) (lf 8560226090190170095654) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 116561319460880)) (node (node (lf 12819194023) (lf 8265042157312772997160) (lf 12819194023) (lf 12819194023)) (node (lf 14027448521) (lf 8707655911099364409352) (lf 14027448521) (lf 14027448521)) (node (lf 1990771) (lf 1098976173398392882) (lf 1990771) (lf 1990771)) (lf 131952334995500)))) (node (node (node (node (lf 1597575) (lf 954865386523361338) (lf 1597575) (lf 1597575)) (node (lf 35737416605713) (lf 864793387331960876) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 140748226936846) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 140751447654460) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398537) (lf 86864371630096) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120623145) (lf 900822188109135930) (lf 8120623145) (lf 8120623145)) (node (lf 778319) (lf 1044925284241702948) (lf 778319) (lf 778319)) (lf 3522833)) (node (node (lf 8191075032088930599054) (lf 6862945483724127797272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292319) (lf 116010289201200) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 1153018272636338212) (lf 16040927463) (lf 16040927463)) (lf 3178857)) (node (node (lf 57727649128457) (lf 86869472018462) (lf 57727649128457) (lf 57727649128457)) (node (lf 7969930299079227113608) (lf 17180549180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735759) (lf 1071950177185005610) (lf 140203907735759) (lf 140203907735759)) (lf 954870333587488792))) (node (node (node (lf 10134560903) (lf 954868685058244672) (lf 10134560903) (lf 10134560903)) (node (lf 3959873587) (lf 1008916274136809516) (lf 3959873587) (lf 3959873587)) (node (lf 2023641) (lf 8560226076996030562318) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 8707908152260916215888) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295408787) (lf 92367030124560) (lf 14295408787) (lf 14295408787)) (node (lf 94902964506261946789871642) (lf 9371846814931498893376) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1013431976446263456) (lf 855780696961564720) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260711)) (node (node (lf 303139) (lf 1143997876691894296) (lf 303139) (lf 303139)) (node (lf 140750441922720) (lf 950352990869733412) (lf 140750441922720) (lf 140750441922720)) (node (lf 108807751488355205487591464) (lf 8707718976887310499876) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539313)) (node (node (lf 1044931881915957384) (lf 900806794946347038) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1695823) (lf 1152999579059339272) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 855780690384879664) (lf 62129856913457) (lf 62129856913457)) (lf 878307491057238046))) (node (node (node (lf 79791760605869320014209030) (lf 954876383787122766) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7852154917) (lf 1144046255204073516) (lf 7852154917) (lf 7852154917)) (node (lf 8120967257) (lf 6494019607249497178132) (lf 8120967257) (lf 8120967257)) (lf 141304358953199)) (node (node (lf 6715326495144419672198) (lf 100063611633680) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738222026797) (lf 1008916275747618888) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 1062953976402378814) (lf 1892515) (lf 1892515)) (lf 3375425)) (node (node (lf 10846928731713944436742) (lf 864774699392434200) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15369674949) (lf 140752454991910) (lf 15369674949) (lf 15369674949)) (node (lf 7315742763) (lf 792724797909237798) (lf 7315742763) (lf 7315742763)) (lf 3539327)) (node (node (lf 59927477723173) (lf 819747499211669544) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 8781587024572645507120) (lf 132507057856689) (lf 132507057856689)) (lf 107214597963820))) (node (node (node (lf 17043571204103) (lf 139646433427523) (lf 17043571204103) (lf 17043571204103)) (node (lf 105015642841255) (lf 8855392018564662329398) (lf 105015642841255) (lf 105015642841255)) (node (lf 679963) (lf 1044916484390223892) (lf 679963) (lf 679963)) (lf 1157564758318907584)) (node (node (lf 1532059) (lf 109959216431120) (lf 1532059) (lf 1532059)) (node (lf 106115691405495) (lf 1004399483054063624) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906709733) (lf 1153012775078117412) (lf 15906709733) (lf 15906709733)) (lf 3391829)) (node (node (lf 22542605918217) (lf 1143997876692516888) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 950373882396278832) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177963) (lf 6567833617236861780010) (lf 16175177963) (lf 16175177963)) (lf 10939727888)) (node (node (lf 16040583339) (lf 8265069178910537269288) (lf 16040583339) (lf 16040583339)) (node (lf 132506252353743) (lf 936823494652952584) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315699) (lf 1153055656971763762) (lf 16846315699) (lf 16846315699)) (lf 139648916504620)))) (node (node (node (node (lf 1409359877) (lf 1080966176089964602) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446953) (lf 1080966172666970156) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098995421161226388) (lf 8707601871202370748430) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 140753058463804) (lf 2056315) (lf 2056315))) (node (node (lf 10035389090457605750792) (lf 927828389891653648) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 991297) (lf 927843785873408058) (lf 991297) (lf 991297)) (node (lf 1827023) (lf 140748495519780) (lf 1827023) (lf 1827023)) (lf 3440927)) (node (node (lf 8191210140077751713934) (lf 8855193843688383250456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588751548574) (lf 116011228725310) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16577847527) (lf 8781451909986754379812) (lf 16577847527) (lf 16577847527)) (lf 3342697)) (node (node (lf 128104447402149) (lf 8855256897381701435422) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 1044957723055947856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114718443) (lf 7674728333653995716650) (lf 17114718443) (lf 17114718443)) (lf 89620399194136))) (node (node (node (lf 11208351879) (lf 1080969474624847936) (lf 11208351879) (lf 11208351879)) (node (lf 837769598262853778) (lf 954876376337989676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728663) (lf 1153051256509267982) (lf 1728663) (lf 1728663)) (node (lf 17248985325) (lf 1153055658985029712) (lf 17248985325) (lf 17248985325))) (node (node (lf 2080579607) (lf 109955994976272) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276715) (lf 927847084408291392) (lf 105015911276715) (lf 105015911276715)) (node (lf 843877) (lf 1098976176351641650) (lf 843877) (lf 843877)) (lf 3195179)) (node (node (lf 1368227) (lf 7822239225953552613400) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 116009483075620) (lf 565315) (lf 565315)) (node (lf 128108608430249) (lf 1153029267752779812) (lf 128108608430249) (lf 128108608430249)) (lf 3424633)) (node (node (lf 10994736881380117200906) (lf 1080950780041494558) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 765699906710355976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 1062946276330930224) (lf 62129722499121) (lf 62129722499121)) (lf 1008913529518686238))) (node (node (node (lf 110512261111943) (lf 116559172272212) (lf 110512261111943) (lf 110512261111943)) (node (lf 958525) (lf 837769594302578742) (lf 958525) (lf 958525)) (node (lf 15101272277) (lf 9002776801278559600660) (lf 15101272277) (lf 15101272277)) (lf 9445881521099733975230)) (node (node (lf 88520954929289) (lf 102262634922000) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356244535) (lf 954876378753957966) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990851) (lf 1044949473497514064) (lf 1990851) (lf 1990851)) (lf 3178821)) (node (node (lf 12282306727) (lf 900803496411463704) (lf 12282306727) (lf 12282306727)) (node (lf 13893181639) (lf 116009885728810) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 855775192826740774) (lf 16846282987) (lf 16846282987)) (lf 10939105296)) (node (node (lf 11879669903) (lf 7379562412976084877352) (lf 11879669903) (lf 11879669903)) (node (lf 62128917192783) (lf 8707610875103090622472) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314353) (lf 1153049059767681072) (lf 141303419314353) (lf 141303419314353)) (lf 105557613084716))) (node (node (node (lf 9961593089371192508422) (lf 83565836697616) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 855784546461073558) (lf 9372026953419035902006) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608356753915930) (lf 140747420958740) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3252619)) (node (node (lf 1319067) (lf 1008922871206674448) (lf 1319067) (lf 1319067)) (node (lf 12953575607) (lf 140752454746120) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 7010528450110397169700) (lf 16443613413) (lf 16443613413)) (lf 3391835)) (node (node (lf 57727649128487) (lf 7379454321087469649950) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 1062965522348212272) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1974509) (lf 8560081977201117233194) (lf 1974509) (lf 1974509)) (lf 878294296514854936)) (node (node (lf 16040386703) (lf 8855446054063609479208) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353737) (lf 1098953083654209544) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662549) (lf 1098982770468175932) (lf 16443662549) (lf 16443662549)) (lf 864791194952532022)))) (node (node (node (node (lf 4630683653) (lf 102262634995770) (lf 4630683653) (lf 4630683653)) (node (lf 11216124835161333661736) (lf 927847081589604396) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 778263) (lf 792711603769704462) (lf 778263) (lf 778263)) (node (lf 2089211) (lf 140753461166140) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 86869471903760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705065) (lf 1080966173204283450) (lf 8120705065) (lf 8120705065)) (node (lf 12986944728738600517712) (lf 1062940782262845478) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)) (node (node (lf 106113677910169) (lf 837753097467297816) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362575921) (lf 127557510103144) (lf 4362575921) (lf 4362575921)) (node (lf 1908841) (lf 882795691481989156) (lf 1908841) (lf 1908841)) (lf 3309933)) (node (node (lf 97318121808009) (lf 837756400163045406) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 1099000918584492112) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 1153035865225297962) (lf 16040911055) (lf 16040911055)) (lf 878294296917508126))) (node (node (node (lf 40133315338247) (lf 1144019869408149568) (lf 40133315338247) (lf 40133315338247)) (node (lf 499763) (lf 1008922871206674476) (lf 499763) (lf 499763)) (node (lf 1630359) (lf 1098966279941685268) (lf 1630359) (lf 1630359)) (node (lf 17181868268) (lf 1153052362060709992) (lf 17181868268) (lf 17181868268))) (node (node (lf 10671562903) (lf 131948911886352) (lf 10671562903) (lf 10671562903)) (node (lf 138001260109995) (lf 9371900858127027437632) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 114359947362364) (lf 1892581) (lf 1892581)) (lf 3178801)) (node (node (lf 3020234789) (lf 7379535382582227583000) (lf 3020234789) (lf 3020234789)) (node (lf 1613893) (lf 1044957720103157796) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 9002947946860493013028) (lf 132506789159081) (lf 132506789159081)) (lf 3219847)) (node (node (lf 33538393350187) (lf 837761893560320040) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912858267791) (lf 1062937482117349384) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312604388730732592) (lf 7674701315354766327856) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 107212987891742))) (node (node (node (lf 109962438189190) (lf 123156242038880) (lf 109962438189190) (lf 109962438189190)) (node (lf 4093943829) (lf 7822284278442500816950) (lf 4093943829) (lf 4093943829)) (node (lf 15101272217) (lf 9002803822876323872788) (lf 15101272217) (lf 15101272217)) (lf 17249067249)) (node (node (lf 972865490711134356) (lf 954868679756480528) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823350956087) (lf 1080980466855444564) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315726437) (lf 1062977066146562152) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 127005875314855) (lf 9371873814539030609944) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 1062965521945559082) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 1062940778772791334) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 105564055535632)) (node (node (lf 16040468647) (lf 8855301938875533361192) (lf 16040468647) (lf 16040468647)) (node (lf 53331750363153) (lf 8707628889501600137224) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445818464107210014896) (lf 855781789896507442) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 116559171977260))) (node (node (node (lf 10671480967) (lf 900803493189845008) (lf 10671480967) (lf 10671480967)) (node (lf 1107989974220062870) (lf 7822284280641524072506) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056403) (lf 9003074038853966594068) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 1302559) (lf 123153356161040) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 950349691261059092) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 8781415881189735350308) (lf 16443547813) (lf 16443547813)) (lf 3440993)) (node (node (lf 3288670245) (lf 819741997224263710) (lf 3288670245) (lf 3288670245)) (node (lf 110514274869385) (lf 140751649767472) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584177088541573222) (lf 801734196187250730) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 878301993096364056)) (node (node (lf 1071953479747289230) (lf 864791188308672556) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728707) (lf 9002947931467330224136) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 1062957271447273532) (lf 8523817079) (lf 8523817079)) (lf 1080963977066709046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307492936286266) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416605737) (lf 1080963973643681836) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 87970460172302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 1062963868517138492) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854089) (lf 83570936971280) (lf 26939175854089) (lf 26939175854089)) (node (lf 991287) (lf 7600959380553625829434) (lf 991287) (lf 991287)) (node (lf 1126021966727823514) (lf 90170691387428) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3244303)) (node (node (lf 86441664369572064459407374) (lf 7379409281792660979736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325087) (lf 122605479100436) (lf 12819325087) (lf 12819325087)) (node (lf 7449927719) (lf 7674638258362913259556) (lf 7449927719) (lf 7449927719)) (lf 3162467)) (node (node (lf 57727112224777) (lf 954849988058644510) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 122609505796156) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194347) (lf 936842186350624810) (lf 16175194347) (lf 16175194347)) (lf 900827138058944536))) (node (node (node (lf 2617434119) (lf 900827140743299136) (lf 2617434119) (lf 2617434119)) (node (lf 16174817457) (lf 1144019866924613676) (lf 16174817457) (lf 16174817457)) (node (lf 1777875) (lf 1062927584633257998) (lf 1777875) (lf 1777875)) (node (lf 17114816747) (lf 1153049060707205182) (lf 17114816747) (lf 17114816747))) (node (node (lf 5704458261) (lf 927833887449874448) (lf 5704458261) (lf 5704458261)) (node (lf 34638710399019) (lf 8265042170506912530496) (lf 34638710399019) (lf 34638710399019)) (node (lf 141302345441441) (lf 1098971778305130538) (lf 141302345441441) (lf 141302345441441)) (lf 3162407)) (node (node (lf 15101075617) (lf 1008889885857513496) (lf 15101075617) (lf 15101075617)) (node (lf 141300197630113) (lf 17181597856) (lf 141300197630113) (lf 141300197630113)) (node (lf 108807751488355205487820840) (lf 1098968476816998436) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375473)) (node (node (lf 1044931881915957412) (lf 864777997927317534) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1941713) (lf 6272532570977943535624) (lf 1941713) (lf 1941713)) (node (lf 62129856946257) (lf 1153051258388316202) (lf 62129856946257) (lf 62129856946257)) (lf 837759151492251678))) (node (node (node (lf 79790579942186610048679940) (lf 109964249989192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094058517) (lf 123153356161068) (lf 4094058517) (lf 4094058517)) (node (lf 8120901717) (lf 9002749779680795328532) (lf 8120901717) (lf 8120901717)) (lf 14093884494345342271550)) (node (node (lf 10671546503) (lf 954863182198259728) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 1144019866925072448) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 17181179964) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 125355601207458) (lf 7379562404179991855128) (lf 125355601207458) (lf 125355601207458)) (node (lf 14295834821) (lf 950352991003951142) (lf 14295834821) (lf 14295834821)) (node (lf 1080992019110232232) (lf 1153051257985663012) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3441023)) (node (node (lf 33538393350181) (lf 1144006672784916520) (lf 33538393350181) (lf 33538393350181)) (node (lf 8191291231262545068174) (lf 738665109706276872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074417) (lf 8707746005082144538672) (lf 132507192074417) (lf 132507192074417)) (lf 1008913530189774888))) (node (node (node (lf 1171471) (lf 1144046259834699888) (lf 1171471) (lf 1171471)) (node (lf 4228309031) (lf 900819989085880374) (lf 4228309031) (lf 4228309031)) (node (lf 761883) (lf 855765297222090772) (lf 761883) (lf 761883)) (lf 17248952513)) (node (node (lf 3959676955) (lf 954873077803057168) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672799) (lf 1004392885984198664) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693605) (lf 747687702123823140) (lf 7315693605) (lf 7315693605)) (lf 3457359)) (node (node (lf 1384489) (lf 8855446045267516456984) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 122607358148656) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639370194860933164) (lf 8707800042780114944038) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 123156241842192)) (node (node (lf 11476983951) (lf 8855337967672552390696) (lf 11476983951) (lf 11476983951)) (node (lf 15101206735) (lf 801715504489578504) (lf 15101206735) (lf 15101206735)) (node (lf 7852679219) (lf 140749434224690) (lf 7852679219) (lf 7852679219)) (lf 131954482479148)))) (node (node (node (node (lf 1335443) (lf 954870335869190202) (lf 1335443) (lf 1335443)) (node (lf 62126769446957) (lf 900822184887795756) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109380) (lf 6272631653468280750094) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144050111280365750) (lf 1062977062656868412) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1225023080250851336) (lf 837756396002066448) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8120623129) (lf 9371846811632964010042) (lf 8120623129) (lf 8120623129)) (node (lf 1040479) (lf 1062939682751217700) (lf 1040479) (lf 1040479)) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 7084306412609045069848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325175) (lf 122607358967856) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 801730897652367396) (lf 16577798375) (lf 16577798375)) (lf 3211625)) (node (node (lf 7046766601) (lf 1144001175226777630) (lf 7046766601) (lf 7046766601)) (node (lf 8560226109437932765320) (lf 17181597756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114734831) (lf 1098971775351881770) (lf 17114734831) (lf 17114734831)) (lf 1008913529116033048))) (node (node (node (lf 11208302727) (lf 954870336271843392) (lf 11208302727) (lf 11208302727)) (node (lf 102816619585683) (lf 1080973869248479276) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777815) (lf 8707800029585975410702) (lf 1777815) (lf 1777815)) (node (lf 17249034485) (lf 8781695128555888640080) (lf 17249034485) (lf 17249034485))) (node (node (lf 14295441557) (lf 100059182366736) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550665770) (lf 7822347334334842257472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564909216) (lf 1062946279820984368) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309863)) (node (node (lf 319523) (lf 6863008534118911098904) (lf 319523) (lf 319523)) (node (lf 1153027620231053472) (lf 1004396186398179364) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 108807751488355205353373736) (lf 7674728330355460833316) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3252619)) (node (node (lf 1044931881915941000) (lf 8855364983772758523934) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 61028331806735) (lf 666607515668217864) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856716849) (lf 882802288551755824) (lf 62129856716849) (lf 62129856716849)) (lf 900827138461597726))) (node (node (node (lf 79791760605869320014209028) (lf 1008919579315667022) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7852154901) (lf 139646433427500) (lf 7852154901) (lf 7852154901)) (node (lf 6510288921) (lf 6567806583544469602324) (lf 6510288921) (lf 6510288921)) (lf 141304358887615)) (node (node (lf 1253401) (lf 864793387331960848) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 1080973869785677896) (lf 4094124077) (lf 4094124077)) (node (lf 1990891) (lf 140750240350270) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 10847144912192706764834) (lf 7600959361861928157208) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1026937276696404162) (lf 950356289807319082) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960491) (lf 8560081975002093977638) (lf 7449960491) (lf 7449960491)) (lf 89620398407696)) (node (node (lf 11068316686594672508964) (lf 7084387486198430908456) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 53331750412361) (lf 8707601867903835865096) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347153) (lf 8707908134668730171440) (lf 141303419347153) (lf 141303419347153)) (lf 102258474057763))) (node (node (node (lf 43431850270727) (lf 139651063988344) (lf 43431850270727) (lf 43431850270727)) (node (lf 105015642841239) (lf 954863184614424630) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007691) (lf 1062930883168141332) (lf 1007691) (lf 1007691)) (lf 3162371)) (node (node (lf 10671579283) (lf 1144024264971190288) (lf 10671579283) (lf 10671579283)) (node (lf 12953575611) (lf 116007604027400) (lf 12953575611) (lf 12953575611)) (node (lf 16443580645) (lf 6494019616045590200356) (lf 16443580645) (lf 16443580645)) (lf 3359063)) (node (node (lf 57727112241189) (lf 756691601769955358) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 1004417077924724784) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941739) (lf 792726996932493354) (lf 1941739) (lf 1941739)) (lf 13087211536)) (node (node (lf 16040419471) (lf 8855364989270316662824) (lf 16040419471) (lf 16040419471)) (node (lf 15101206729) (lf 1044909887320457224) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 882809985133166652) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 139651063988268)))) (node (node (node (node (lf 2483101701) (lf 1080971125435793466) (lf 2483101701) (lf 2483101701)) (node (lf 62125695639569) (lf 102262634922028) (lf 62125695639569) (lf 62125695639569)) (node (lf 729159) (lf 747675607495917582) (lf 729159) (lf 729159)) (node (lf 8523833459) (lf 1071986461069115452) (lf 8523833459) (lf 8523833459))) (node (node (lf 1225023082331250696) (lf 954849988058529808) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 335897) (lf 9371873833230728282170) (lf 335897) (lf 335897)) (node (lf 2089183) (lf 91270203015206) (lf 2089183) (lf 2089183)) (lf 3473695)) (node (node (lf 10805829785) (lf 756688308335345688) (lf 10805829785) (lf 10805829785)) (node (lf 1581121) (lf 116011631378500) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 9002812838871671652388) (lf 16577781927) (lf 16577781927)) (lf 3178861)) (node (node (lf 97318121824393) (lf 9371765731446508404766) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 1062965524495695952) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 8707746001783609655338) (lf 16040943823) (lf 16040943823)) (lf 107212585238552))) (node (node (node (lf 13355835527) (lf 1080971125838446656) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376620322978) (lf 1008919572671741996) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827015) (lf 738678309751390228) (lf 1827015) (lf 1827015)) (node (lf 17181917428) (lf 8781713156148537688168) (lf 17181917428) (lf 17181917428))) (node (node (lf 2080563219) (lf 113254932512784) (lf 2080563219) (lf 2080563219)) (node (lf 105015911211163) (lf 9371873836529263165504) (lf 105015911211163) (lf 105015911211163)) (node (lf 876645) (lf 140749435043890) (lf 876645) (lf 876645)) (lf 3244331)) (node (node (lf 1400995) (lf 8855256894083166552088) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 122606552842276) (lf 1614019) (lf 1614019)) (node (lf 132506789388489) (lf 8560226089090658467876) (lf 132506789388489) (lf 132506789388489)) (lf 3449251)) (node (node (lf 15772115115) (lf 9372026940224896368670) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 87970057519112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 1071953475719888944) (lf 62129454063665) (lf 62129454063665)) (lf 1080953531370700830))) (node (node (node (lf 110512261243017) (lf 116561319755860) (lf 110512261243017) (lf 110512261243017)) (node (lf 303125) (lf 9371783759039157452854) (lf 303125) (lf 303125)) (node (lf 14564368585) (lf 6567833605142233874452) (lf 14564368585) (lf 14564368585)) (lf 9445881521099197104318)) (node (node (lf 119307817394313) (lf 1144016568389681168) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356244511) (lf 1080977168320561230) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990819) (lf 1062963872007028816) (lf 1990819) (lf 1990819)) (lf 3195205)) (node (node (lf 11342766215) (lf 9371846792941266337816) (lf 11342766215) (lf 11342766215)) (node (lf 15503794375) (lf 122606955495466) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 882796790993616934) (lf 16040943819) (lf 16040943819)) (lf 107214597963792)) (node (node (lf 16040468651) (lf 7600923341861002149928) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412305) (lf 6494019600652427411464) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506789224625) (lf 8781713125362212110384) (lf 132506789224625) (lf 132506789224625)) (lf 107215269134380))) (node (node (node (lf 9961593097067841052682) (lf 819738698689216528) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1107989974220161190) (lf 1144014369366933558) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 7674701299961603538964) (lf 1827019) (lf 1827019)) (lf 3293443)) (node (node (lf 1269909) (lf 1080980466318344208) (lf 1269909) (lf 1269909)) (node (lf 106115691372703) (lf 122606285078542) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676933) (lf 7674611236765148987428) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 2751782921) (lf 8855193846986918133790) (lf 2751782921) (lf 2751782921)) (node (lf 99135164195684672269221896) (lf 1062972119417978928) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941733) (lf 8707655929791062081578) (lf 1941733) (lf 1941733)) (lf 89620398571544)) (node (node (lf 16040583311) (lf 1008898683561574440) (lf 16040583311) (lf 16040583311)) (node (lf 1080987069898670280) (lf 140746615652360) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443547861) (lf 140750239547452) (lf 16443547861) (lf 16443547861)) (lf 878307492667850806)))) (node (node (node (node (lf 4630814725) (lf 107214866939962) (lf 4630814725) (lf 4630814725)) (node (lf 11216124826914660876304) (lf 954868679756480556) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 974919) (lf 7010555459613533536270) (lf 974919) (lf 974919)) (node (lf 2056435) (lf 140753863868476) (lf 2056435) (lf 2056435))) (node (node (lf 1220629) (lf 1144001175226662928) (lf 1220629) (lf 1220629)) (node (lf 8120705049) (lf 9372026955618059157562) (lf 8120705049) (lf 8120705049)) (node (lf 12986944728738600517712) (lf 792727003643379754) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173)) (node (node (lf 123705863954585) (lf 864774695634173976) (lf 123705863954585) (lf 123705863954585)) (node (lf 1441187619047702576) (lf 129756533358700) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642313) (lf 936838887815741476) (lf 66528037642313) (lf 66528037642313)) (lf 3342701)) (node (node (lf 128104984289445) (lf 9371783745845017919518) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712331) (lf 140751650029648) (lf 1712331) (lf 1712331)) (node (lf 17114718415) (lf 8707908131370195288106) (lf 17114718415) (lf 17114718415)) (lf 89620801224734))) (node (node (node (lf 22541666230281) (lf 1144021520621748288) (lf 22541666230281) (lf 22541666230281)) (node (lf 417829) (lf 1080980466318344236) (lf 417829) (lf 417829)) (node (lf 2023575) (lf 6493992585651732906004) (lf 2023575) (lf 2023575)) (lf 2089087)) (node (node (lf 10268893319) (lf 8053424144) (lf 10268893319) (lf 10268893319)) (node (lf 855786745484361882) (lf 8855446067257749012544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 127554087092284) (lf 1925349) (lf 1925349)) (lf 3211569)) (node (node (lf 88255274378863047984037892) (lf 7822257240352062128152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734143692805) (lf 1062965521542905892) (lf 46734143692805) (lf 46734143692805)) (node (lf 1080992019110461640) (lf 1153035864822644772) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3416479)) (node (node (lf 59926672416811) (lf 864783491727196200) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405666967695) (lf 1071944681372106760) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107241) (lf 8707718983484380266544) (lf 132507192107241) (lf 132507192107241)) (lf 1144003926154002462))) (node (node (node (lf 900812294652502150) (lf 123158389522528) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7852236837) (lf 8855301946572114755638) (lf 7852236837) (lf 7852236837)) (node (lf 14564270233) (lf 801722101559345172) (lf 14564270233) (lf 14564270233)) (lf 17249067233)) (node (node (lf 972861642219094152) (lf 1008911876090232848) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823350956063) (lf 1144030862041350228) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852597349) (lf 1071984265401319528) (lf 7852597349) (lf 7852597349)) (lf 3375433)) (node (node (lf 12282290311) (lf 8265096191712208519192) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 1098994318964588586) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 1071947978161750054) (lf 1941613) (lf 1941613)) (lf 107215269134352)) (node (node (lf 12819243151) (lf 864783495485456424) (lf 12819243151) (lf 12819243151)) (node (lf 62127843385361) (lf 792708305234821128) (lf 62127843385361) (lf 62127843385361)) (node (lf 8892402629997261095088) (lf 882803388063383602) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 116561319460908))) (node (node (node (lf 113810124955783) (lf 927825091356721168) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653868811560468630) (lf 8265006138411358617658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 747687708834709540) (lf 1728667) (lf 1728667)) (lf 3227913)) (node (node (lf 10551960965571011592206) (lf 1144037459110920208) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117023) (lf 1004392886789505044) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369543845) (lf 1153014974101405732) (lf 15369543845) (lf 15369543845)) (lf 3473761)) (node (node (lf 26940786647049) (lf 837756396002181150) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 140752455073840) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503521126143666995278) (lf 8707664936990316838954) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 837759151089598488)) (node (node (lf 1071961176731369614) (lf 900819985864507436) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1990867) (lf 1153049057083326472) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 1071964470836232252) (lf 8121147447) (lf 8121147447)) (lf 1080971125167358006))))))
set_option maxRecDepth 524288 in
private def p26286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xde24b7c5f11e85242e333822706551c0e1cc84868d330e5c243427784ee26f44df89bb1eaa25bc4e084931caa19a422e890b016a1a647bd89c705ca333a34cc9bf13763d544b780e70922271416982f90202271c34c85fd0c361c0c3a5864284ef26fc4e080ed092639543348623084e3b4431c427584ea10fc13b49c1937e26ec7aa896f1ede26f407389c3091627147bb89c1121602d47bd89c70bfa0b9430d8e5d9cba04027bdc60b1e3d27067bb89bf13763d544b78f6f137a039c4e189c5089a0cb433089c705ca186c78c848913823de60578f729eef26fc17a89ba9edf27147b78f758536242a7b7c0ed01f63dbc4e14f738182116406e4f1f892e198478f4efb89323bea76fc3051dbd26fe4e28295137d3b8e771831e8e6714bc3994ea187f63a82363c73f0d8d3dc62ca8f6a9edf027c4e2844d1e062704777c3f9091239342f98eee9edb031c00949bb938a0a1c4dd46ef8e861bbc2124f6b8c0a182426d4f6988e63bfa7b3c3fb015e104e22c84129ecb124c1fa845b09553d8e24485f31dd51b4636986d09ec31d24373c72b0dcd395633484ae861712641858e549ebf197c2574f518926046c7a84f5d80823d6e05380d29eb3096c0694f5785da0ca27aac0e905ed127622583db09393bf63118efc9ea70ffc2434efd86020b0c16282311df93d46064830d1c953d3e17a832c9e9b187c31b4f4b87e612aa380c4990e013ca622583dd093d1c061788e548d231b3436787430e061a443808f2902013bde77b80b50e0a040434dc6d30d353d266628259190d3d1e12f8d189e8b1bf4347c7370d1d3b9e3a18ee69e87188c31b4f418d9a1b3c3a187030d221c04080846709413b8e77187409ca3126405e83071ca13b8624c83071dc13c6e78d86909e7f189c31284da9e7b0ffc31285ee9e271a64789831e9e770fec2094f39868e103a79bc0b91dd932b618e8cac9e6b0fec2074f338c3a18da798c7030e013c8624b861d1e413cbe04d82349e5b02d47764ec38a1a13b47614f2b8af216ea794c41b09413c9e2ca859b09b53c961fc8f23814e102a790c58f0ca53c7e30e86549e3b08b46ee4f19891e3c6278dc7430df13b9e2478ee685ef126417b80c9021d3c6625086f90e863b9e34887411dcd3c5e09280fa9e2b1c04789c7030d9d3c4637c8f0f8e861d02786c6231e1715d431c4f09813e03ea783c0f10932395416180c3019208e2782c6f91c993c0e05780fa9e03094c0694eff891e180c17386429dfb06dc26d4efb8606032472a4ef982c209fa77bc44f09413bd605480129de7124c2574ef186aa0e4a774c3f909123ba2777c6ed08153bb624882d701ce0402774c0a71dd13bae1fc84431dd3102c3768e4c9dcf040421186429dcb1c0c34c47398e021c0c39c4ee38e861b32770c0bd1ca93a562498e94827f007c09f46a7868e104228cc0490d4e1cec33d45178a32145c2204edf8c52182c32a4edd89de150276dc55303713b662e684ed0a2606642a046ab82721aaa76bc54f1d17018c0d94bbb97fa2eec7454ed5827217ac11c46db8dee1b6a769c6710d393b461d184869d9f0d5c1c94ecd8742121a765c54d0acd3b261ac80129d8f115c2204ec589da1502761c5bf0a853b0636087118e5e1c4275fc0f300251ade35b86751d2519be33780068ce719cc0034ebd8b5a149a75dc72f0e353ae6759822089d30cd4274840506893ade27c8142806f00dc220471f8e321cf435f41438266050a355c09b1d3915a62b486798cf21c7a338c73b0d4d051e09984fd028d158e35386710e2e158a33ac6750d553ad62f6863a9d671a9c39d86bc82c7136c009816309b6004c3068eb1819609f235ac73d0d693abe07682c29d5b13f40a4c13302913aae1128227137d3aa619b84ff069d053e097814e9d4f04cc27981428d671cec3594bbb81f22eea5fec13317f93a96217827c9d4700241ac80b108be0e4a750c45708253a7e39786d89d3b17ac11d4141826605020a2c13309fe0512350c72f0d413a6e2ad81b897632ec41298bec97fb052427e8bfd04aa2fb274cc5651d2f1acc39d87169d2b11542564e93826200940a84e918e861a42747c4250d2a1cdc3784e8d8bd617e2745cbcb17da09745d84e89827203ac076823a9d0f008c28281509d0b27142918a309d07221c2f988809d032aac14989549cff06b40d284f30a7d39ee73d8975135a14844d54e7d801a13ec1a74e7b9cf625e428f89769cf7148c29289b48a93174c2a3c549097a151a73cc49307ce0e641e34e7781d2043273ac5550b4139ce316862b09b50e560778012871f0e54215838e8aaf04cc27f81488aab155c2aa84869ce3117c06f4e6f81d6004a736c45f01c11bb637d852f8e7e1bb2296c52f096a14b220ec423083a190a735c49506aa0e641f283c69cd318a432b4e6789260fbc2554e658c4618ea731c3990755398624b860b0c52196c0f782c49cbf1244073861b0206397632182c18d321c0c3a540e38c1a136a06cc0e3085e036215fc2c1090a0afa72dc5030a9e15fa077c0c301de045272cc4ef0a7d395e2b7857709b53956078810e9ca7015c1c84e51822e392a727c5ab0b4e383a726c48b088612242504e4b81d2043a724ce4905260a145304e49929a0a0449c4e4781720402722c48b07c2113c2524e4389a612fc0a44e41813608e271fc12d027d) (q (ReplayFast.packedGroup 6 0x127c382868d0df21b8c748891f0cee406c7b78fe6a0370f9450e9011144e125c30e9019084203fc08280e508e20b4c1da85790cb60e7c2198486a033404451383b70e6e3e0405c89fc9fcf28844598a2307c2289480484430912127c37d852f1fcd405e07690158c461c0a809c3990b3e0f127f3c91f08be404c1c6833d1fcd404e21e8e708d330e4c1a8843106b239bc34c83b2a02315ec1db83b50842403e23880fe9edf015c7b78276a01b0304805c28713f94026221809f1f51401e01781a6a00b187432e8fd886f701041bd410f8622043a801c40b200317cc5124fff890218ea7fec2e51f1d3fee50e8355073216441e24ff987623d843204fbd816a01c4069868f1f7901fe03f8e769f930fac7e44ff787ea3fd622d84ac80df03a4035c0c9061a043a003c08f012e01bc035821d000e1b0a7d7c0e71f5d3fce015805a9fe302d47f7c0710e6d3fb637386969fd73e2c2434fc5889e3f127f4c52f1fcf17cc2034fe589023f8e1a783aa9fc30ec47efc46f0c813f7623986429ed33a447878e479ed2391a7edc65f0c3a3f66305830f0ca919de03380710ced0e761ce858507893f5e2a584dd0a521594385870e9fab17f43204fcf80ce3f3a7e9c2bd090d3f4619e838a9f9f01c450e83990b3e0f227dec6950dca1cda7adc0b51eb53bfe1738fbd1dfd0dee227851f06f60de4210841f01a610143094fcd8c363f2e2fe86429f930d541e34fc78c3a19b27e2c0a71f513f0e22b80f90d4d3f0629386f30e1d3efe1cd84868e77032c39d4fbd8e963b940824fbb8b220f227dccf1109413ede29786fb09413ea62448fa8923f289414d891e93770d4c4dd4fb58186004a7d9c44f09493ec61cc83c49f5f186c17089be9f5b11c41d94fab81da03ea7d4c49f0df614bc74346ed893e1bb42054f9d8abe18f27bfc61d0cad1bd600386f49e83055413e4eb182b63ac21bac3750c253ce60aa81ac86eb107c1ba4f298dfa1292775ce911d171be425246538c3a194a743c5f3081539861cc83c69cbf055413a473f81961cf601884408e7703140094737891a3e72245c48b1e811a462458690872b12641ca473581ce3dfa397c4891dd51cae1808e608e4b0b9472f4723840e3ce2390c48b1e5104fe275813e8e3304bc745471582f63a1a081c49102050536097814c894b122c2524151825e05420d9c131036506d609881b486830cd41a04343866a0d0a1a2c33506890ece24683b288170fe4205440787f2101a251c48b0945190e2478642820f124408340ff892203fa082c4910209191624786448c83123c3204649891e19221dcc48d07710ede24683b6876312341d843b5891a0ed233fc72f0cfd1bce39e86f28ce71cf433946d78e7a1b5a34fc73d0d3d1c2e39e87188d171cac34546f18e6e1bc2384c7370e6911d639f84748d771cfc35d46cb8d961c9237bc6cb0e291b7636586dc8dd71bdc37546898dee1a22340c6f70d011b2639186c889771cec25d466f8e7619ba383c73b0e411a1639d868489771c1c25d46f58e1612ea379c709097511d637a8474884b1bcc21246f18de210927d3c5fd1383186c07389c082a704bc0a9449d891612727d2c0b9020312440804fa3889e127e245849e938f115c4e34fa181d2045c7afc0bd021d191e24786469e5f04e47974ed7892e3d7a72ac4931ca913a600e84e89d3b04c476b4e77893239da746c4fd1d1939a609c8e9c97fb125c734434f866e0d3a2f7c3ff0bdd0276200809c82cb04d40b244b1892612c2256c493095912ae24984aa882b0fec20a441187f610421e3c495078d12ce24984b286c30ce41b041b9826e06e21e4c49507910f1624a83c4879712541e5465b892e196a329c4970ca5195e24b865697972ff45e5423b827208ea11cc139047108d609c8234846f04e411b4e4182723902089c4990225392e24c8e4a821b1264086410f8932043a088c4990221195624b86548cb3125c32c4f9788b63e5a4dec30313793d5608c8f549e7b181479e4edb826e3b6a74dc1371d35399e22d8e6681df12640774f9f80263bd405d80da822b126408a4f9d81fe11c41d94f9b801202c2791c3f909123c8a1a5c3fb0bee0d2a2b5c56b1ed53e6624a835508812de62028b789f2f124c1f784ac9d77085c2dd46d99d761b627a5c4931e953e5627985429f270e3c1c684ef0a221502185c0bd0615128624584a09f230f9c1d54f8f892202d40804f8d8d9a0c7a7c5c6210c3e136a7c4c4850c751b8639b86e09e4315c47904f878af207ea790c56b09b51d0e32e8f20895f124c33284ae8e831d0c24787410c853e1630d848f05c6180c3214f199e323e0e20d8419137d3e0630584970af20c3c32d4f7f889a186c1728f1888130fe42044f7d8932117408f84ae9ef7148c5f14f778aa23daa517c5210a4a28ba7bac35306f13dbe01d88b3042e025233bce6b1439001e00386f70ced1ca631187289def124477b4f658bee136a209c3fb08251ca618487289c8f12441738e469dbf125c76f46d3818227f2346c6d30d191b8e3a186e29e73085410988bc9cbb19947b24729892e1ca24e3c3fb1e711a9e1fd86a6938b1494228804306a60f4c1bc47298cba163c32b440f8e561ca21a5c34b081d270e2ba863a93830b944dfc48f1cb90be617c8f7a84ef271413b89bf02463dd24dec499019203c408a49bb8a3e) (ReplayFast.packedGroup 6 0x1f8614d8a468813001c3f086d3000e04642048925125a24142449031123a40ce07382e50c363c62818c9250912393437d852f02322414791840b0df23c3c7488e4712361bf438480ed0c460bb4161892b0bfa0a64309825304ae09dc28e90311d1a34a41938f24a06318ec693902f89f20522791c5f3125510262048a1d1dd2391437d852f1e4540b65278a211302285a792c155034d06b60d6805500253ba677488b88813001c79290290812287614d8a408813001c1f085f11c8a1bf434786fb0a5e1be43718e91091217cc3f587e9149e288450e80b51302285c076862305da18ec16282c30aa608c405380d3052e102413b902b8a6a14ec26d50299172408e2f988be9e4b046448f8e450df21bec7488f0f0a5e409c24490231e49409e5218a031c8e261a811c91f1c8a408c2f98a08a0471be42f9900b9e1e3a445278e471441247e45c891f1e091f86369900b0fc61f84807500ba0161ddc3bc900ea017402c77487df0fba403a80ec2f9201a0a3c3e587cd201f0bf47bb500d85f21fac3f48a091eee0b4c1798fa501ce285a7bbcf330c3a198431c84f51e3e3ddc32b500b8be23cce3308f329ffb0b0c31c85eb1fe313d42fc4fe18bfa291a48fcf0f1d22247c4578e4711813ebe0f4827c944f18a41614a25844609da511c071201e0ed2510c1191319287e08c897c881300ec0688408943b0d441aa8ff11471286e0db82c4941b01c407f49fd84460caa4c0c0e71ff9247e08c888c8da71b4c492844f14791b4e2248443124d164e36e86a4891b16642c984da800f247c24680af123e001c369848d08ba3a541d28410916702e47d747338e66184a246ca1f07f21b4c48f800708ba3e5c2568a1b079a0fcc1f384451446287424683531dae2894513851f0bfa15ec3eb86e50e8e3f823ebc6e10de20de405990228fa71bc43a346d3800e049448f437586ba020473c4007923e001c51283751ef2402a28acf3109410dde05f805c86eb247c0038459144202bc08b84111e7626044598a2509f6113480e82770da6286c1ee84a50df21bf474886e1201a286c19e891f000e02bc1ba84590fa61f5c06f803b00a20ddc737835106a6287424a83e90a2a27f40738a0c8da7407413b8007123e02bc3698a24a04b18a432d45159442112c1ba891f000e11641fd87d30fae104419e837706a20d4c2208a1d07d20e641e284870a2a39ca1bac91f000e02bc1ba50238076038280dc0c101c13ca61aa83c486eb247c0038a2308b228842088f3b144a0cf42f8844d2036286c1ed851f06ea3ca280fc051017e036a80dca25123e0a6413b86d380ae247c14386d31ce1400663a82571a510dd638486e106e915ae2b8856a9fd310b421f80da9f6f10fc06e467789f60d3a19fc0710205001e33b8a1b1442287c2448443000e027c5128fb7081614bc37d833f093d3ede2f98a1e8fab3edc20547d1822a1a6603e8012800f19dc50d8a21000e0cfe1ee88b2800f1a642ba8fe90b4619dc50d8a21143e1224221891f093e1bec37e852f0dc24004203840b067a0cfc7318a1d06a6289406c803b06f214944598a1d0886122424f87050d1a1f543e880a3000d40068008a1ea0270fa41cc8fbaa01339bc07d4fe98d32168c33b8a1b1442287c24484430faa1f4472686f90df61bf43828e910dc614bc38486e10d1a22cc1ee8a251fd20cf419f85751cc628744e283530be6102c804898100e2028c39b84230c260dc40035009822e247a7f4ca1f1442110c2448e4d1fd21bea731c3e91cc53986182865a93fb10841a980ff143a019c73046998cee286c5108a1f14460f6c51290091442287c33b8a1b14462894244849d0dfa1b84384851f0d320f6c221891f01b200ec4fe500382ae00e27fdc4330cb53dbe1db80870b751a6651086771436288c1ed8a1f0886122424f86fb0a5e400c48f811713021a645108a1f0cee286c511803b07b6110c244849f0dfa1b843848a250a3e27f61bc841f12df17cc30946999166288433b8a1b14460f6c50f84430912127c37e87090df21b8c748891f1ede406c512851f01be109c214842b085a25bc30e869907ee0e6424380e513fa019c7fd49fd81fe040c05c82d31e8227f27e7c067010e3cac1e5496f944228942448443144e19b42fe87350c2625bc50646998c3a3f3c34c90131439406e48f87d30fae406605f80bb00253dbe4598a210cee286c51183db143e110c244849f0dfe103c382868d0dfa1b8413b80431edd3fee2cf83ca9edf148c10b8379012a16ec1a8835300ce15e450e839907951a661a990188cef3dbc5108a1f123e1f4c3eb869900a619dc77a87d30fae247c22f80130176037233bc91f0076045c33b4ea380e2023a33bc98111660fc433b8ea307ae3fea751c4890886127c382868d011d1a663eb87d3123e407c29e8a1f1d461a62204d01b08113a8e1f88ea28d33247c22f869901b610f41f883928d33247c22f848908861f4c3eb8117130222cc1f8867707260e3c21b835506ae0d2450e8f8b07ae127c34c90218dce1bfa80fc277203b0a645124ea39d463bd2801c09f20053fa67f48a24a0370cf41c84f6f9446247c22f8a21143e122422188b307c23dbc512849f20121be47488fab141a037448f80c1017a27f44c08fe785c2039c7d24f9f817e3e7a7b7ca1f123e045c4c08a21144622cc1f084430912))) (q (q (ReplayFast.packedGroup 6 0xb644c8497b891240ca4b8c497093225c424b849912f625cc17289e092f7125c24c82d705b225ea866c2e705c62662865c02321692a161708a84a193099c0a750c780c606ca862c02302a5430e2d690c18a0614a285fc08d043d42f601290b4a17700940a64971939e25c44e9c2df13a542e60128150a16f143424a84970aa216fc2d050b58a0e054281bc063206d42ce012850502a142c61eb83e113dd247e25184a508c6247a857c6f90d81247e20b83b28d83110c48f467f8cfe1b02856c1510a5242ae37b86b0a15300ac04250a788ba3bca852c25304ae349a851c0171c7d40de2a7821f206e06ca850c21f1d66054284fc4b509721592775c07107ae3bac081509d86a60f3c1d9509b98f6426612b8d3e98f331e412b8d388b1316241ad83c4a12f0e641f48573069a0eaa84ac38509e20d3a7fbc1251fed424e22583cf093d424622584a4a11f02bc2084695889a1a54252508d881e1bfa34ac6950dfd13de27b84fb0c793a162bb8638945f09dc5178e8514953b162df8ec4a117187431c484190be147c420400b801600347b54d039a0636fe6df8d2d0396346a6dfc1c7039237ca681cd031b7e07346d6508990b621041e8884e8ddb110c3765087812e421634687049e3f04a472a45e98cc2187431c85e91e3e10cc216849707523b4407b8410a10708b450b5081833a0502631c25904ae318a83fc4551de541f622684a0a0ef0bec83b507b876a41e6231849ea0ef04641975075885e0bec725503d817217fc22682e7207a3ba677484a0a0e70fc42ba85e28d2b103c2dc44918d2e1b9c34a849100e20d4c378846907653dc623783b08227044c241843d07953db629e839282b3056428d439581de3db408a839509060d741e346a788ae1a9a32ccf6b0cb13cfe72580c31ed9195e79f86558caa3dc432b5071889e1282837c61b0e8141b624083aa9f4b10bc21e8390881310247d2506b885e0e3282bc4cf0bf130e661c90570496091c6434c39987232cc12e8c848fab12243ea50698b260d02833c1bb1b51419608c90588187030c72550638a520124830c6810e253ed60638fb499c3147c67044b388b60fd4259505f8106044282ec2fd0cb1416e07580faa0b303a407d50579876091461b4fbd86a63ef282ac1bb0392071c6c550538382070c6da4ff1899217e22f4cf330c3a3c7c31c85e91fe1257e226895e9f7b01047de505188ca12824afc44708a6257a827c5110a1e1102826d04d078d2546244840a8893112456d844d08a611444a8444988861124222895095b7258c2278adaa09b07dc1e2504ba05e18e431e861f209313f42fc4ffd89de3ff27a3c131037604fa6f6c1c1038e35ea6a4cd491bda3d1c6f34ded849209346944d499a9237b470f5043a07e410a820c6030e831d0424f503fa07e09248205043998a410c65a50478c460b0a822c5eb1c81410e1228c92a083097c642503f99660934643503d88ce11944df4ded848a37b281dc3f3096140e622d8ef2a06f1ad435f503587c2128a816c057018239b2513c0ed144d40a633c85649fcb39741f985751fca3c2a813c5751cc51d063a086f8a01f1cd448e500d8aea0eaa805c0831cd53e762f88f9c9e73088c79c4ffd89da18f27e2c39901060f2a522c08314690dee003812706f5281e7f683b686f70dec0038119140e0be47e28a45124e26245248a470cce02d42fe8ffd20513f1617c81191f8a24944948905125a24ac24486670e6a3ff448e4fc585f204647e28987148628fc52080b50cce3ff47d38a109f8b3f143338ffd05f2102414d902c9ffb03b431182ed1ffa3d0a7e2c29b14953dde4c080e705ca186c34986950d8e1a3c0698f0104820ac25fec2f51215281e5fe8a07144328141438a46940f04645038925120a246c78d892c940f40745038e4d0df23a4414d9036940f281c50fca21051e287a503c623140e3d6e3338f0a940f29345038f1b9c9a3ba67b486f897fb3ccc330861d0c7213d42fc84d709aa403a179cf330cc2187431c84f5092e03b41798bfd058a3c7c2a8813708663dac723c33b090d28568198a14943b089c177832a923f122424f46d38b1a0f12204cf1b1c990dee0038127206a10243698007123e0be41bd8921124a21d449684890e421bf4384892b0be6147c2fe861286f7001c20486d31dd2287472286fd0d1e1b8438483e11c8e01041bd8f5b1441391e7e28a30923f1b4c48f87770ef22484492891b07b6122408c849f120a1be47488f0f1fce24741778f771c8e24b248fc119201a247c8058e45204e2902805ce4d123e1be437e8e911e1e402c38486e10d1e0dec81c8982a01b403480eca41051e280a806ce4d0df24074748900d144140e64ff8e47146540c617e859f0cb10dee1f0837a9d6305547588275045e004a791c2e101ce1be47488fa48813001c20486d31e4640d2814c9c114253c8e08c842d20622494482892b0912393437c86fd1d223c3c384903912360be449685fd1e461cd4309891d0a4240a413b50399c8e24b478f82d305e63e94073891ca0630a6c81850278df23c3c7488119203a409a814c42f085a0bb47a04ee9a0523ba280ec6f91d220a3c80e8a1ea06310bc21688bf1442391437c8e91201a402c81682ed04fa0554818500ba016282281bca211412285c07382e11f1d102620490358fc2249a818c29704ed) (ReplayFast.packedGroup 6 0xb9430d8fcb0e8a1d1c36387090c26095412182b0a33339cc243519780e2024a8cac5fd0e493b2619c8ec8a32708c48b351918c160c3c32d518f80e22eb28c6c1bb1a51462e276853ea3130c04100511d9d223c3c88e4edf8cba3b7a2b5c5f70ae218ea28bc61d0cba15ac3a1415b8012056c0658e6904fd0d6639d835882cb145c0b251879a8205ac6b45185899613543079116a3071314266853ea21f130c265853e8e7f11fc060910f222e1cfc77a5181833a051a7a0cf41015205548bfc27d04ea181c11d4f4181823edc7a0517d844645e28bdc04517fd2f060308bc0a2f3049c3348332a2ef12fc2638540a2bb188c07682ed22ba35fa8bac3870a8d45ce19b8ef708523cd28b8c09b0475401e8038055035d45be31081b8a1f7049c87d516d81ee121a763ced505850d661ac8ec6a2d7071c6a35169835e40ac8af5167827208bc0b15165866e3bdc2148410a2c73c3c7e55161829217dc27f8414a2bf06bc0d285131cb1457604d82c2a2b703b431482c487230d641c8515985ca22c249dc29b050e24ea8abc223065145561ac8055072106a60ab81a8a2a701c41d95151805601628a7c60b02aa031613a827d018a08ea8a6c15f04f9452e05a8a0c84df09c41378440a29310a424351479cd230e28a2c2270665450e1ac8392a28315e4100513f841204f4680513d9b2235ec0e38cfea2770d741e55139a10234a2803d007035d44de0aa81faa26b3bac4994ea5885a3a92803d00700b5446e88d8d9ea2670b947e64e339c1a36740e28e32a19b0b4c197c227065d15ae2b5863887d70fac86640998132392a898c29b129544be194827d225b065c895c02f00b944a6455804113cd449e068808e835b04dc1118155036e40ac0d6512585360a1c49b4a57885a10bc1a7499f816a27024cbc2db05ae295a4c8c991132e267a891c723041a09da10ac215041e09da88fce911e1e447a881d103198144860568012a23f0b7c88ecfcb08e63e3a881ce1b0952381a6f4c0e705ae0b348814d7f816203ea6bbcd0b15b635da60dc5ff0bfa298a60acc27182a070460d42a5854a364c6f482a91be50a9688e8d8b054a35fa88ec2ab054e378288dc6111b49446672181b8a22f0ce41fe84409f3f07740ec865a9c7310bc7cf4dd383a6074413e4da19ba638e40df8da0a22b02ec04e4d059b5e34140e68dc6a227109c21a80dc9f6f10b47db5111817e00e2801c3592005443e09c813504f5443621983ff047609ea885cdaf1b72101462c510986b200e24cbc2d7132d013e015805c809b0134000804ea19b164479450a5861e182c0608f408f471e8c3d2801291870b5c16d88c281b702fc02980daa0af12fc82b40c78c16181411c4099818e02640094aed899a04d409b84d30b4207ea488c5210a3e24424cbc2d505b2265a573cae715d93f963328fe49dff02e477f505385ba4332376c4890dd93b1612d90a498c708fc6314adb8376414a4afc95f15b50abe27d82ae827f1434762410f8192043a096c12d027d047605e811ca20f115420850a7824a429a78fc45d1e3d0d2e22b834aa20b186c16c8fcaa2073c4c081510181d2045c07d4701893a0f6c37f840f0b79047608e87009d8f0fec76350ff887a10bc29e85c9072543f6018837d06c132b618c8caca1f719a483f50f985fa17a287bc2431c313e4619b833b1f211f9e22a8f348fb71f6c3f7857b0fcd43d628f8c30a1e7125477b4e2f9c5a37242d48e2e9f5311347d4506f8bfa41ba878c19d028543be31b90ed890a03ea618c57b00e230c2875c4850c711e363cb85f30f19439e3cb851f0f0d2106420885aa1c70b94870c6432143108c08042b7856e121a847c6230c71419e8338d0e9ca7117c19b83390a7a394a806c49707fa0ce451bc60b146d3bde19d83fd1daf03b43118486867f0b9419f4de387d2345619b833b20192e8e23183b496ff11648474b778c3a125c5abc33b07fa03a42434aff833e3a9a51bc0c1088128b657f8251160d28a6514823f047a3492514cd1504a2378a1a7c155060209f2157c40d069d0ab61578473055922ee22e8ed6916f3c447c248b5892a124c45a88b7146e0f4c51648b787ae0f7451448b5892a124c45d88b7079e22d25a8c46508e63bda599c12306f52cbe5998b5116ae071c5974b51837a438a599cb67166607045a84b6185de3b6a5a0d0e11682071c0e68b7696832ccc0e58b40969b2d145c981c716fd2d2e8738b3a8b0f162c2c384da9643055413d4b0f961e2c4c0e58b20967b2d840e08b9295f715ec0388afa96572e841d38ba296172c4c59081cd16152bd609c8137058d2bce5878b13038e2c2a574c02521411c56097871495cf2b9c2ea8b4d168a05b457a4ae795d22cac59e817b15cd2ba65a58ae902de2bca5a5c16d030e2d2a874c02f00b1439e5b781c7170d439609b81b909a2004a871c1bb166d43865c58b6703922cda86fc4970926174433650dd83d60b1a86dc0e71f1d436627981a10285434e0cd90d2a1af068c2eb822a95ef173411548d7870e017244fc89f05ae235a542c07115ed26a654289a8a1ab0b945284b49a1aa2ccc0b58b48a1ab05c40be8b2aa1a7144c0178164a1a315340d9473589121cd2576d0d116922bb40b68b32a1a343440b4817315cd4346574817f1655433e2a585649cb70ebc72d48b38c0622ca4c8c2df05ba)) (q (ReplayFast.packedGroup 6 0x3a0c1f0844d094a16f42fe829b0dfa1c24056890d035924460389010921b188c0918fc3121a24442a386130be2096412a863b1d6e3482486c0ed05da188c16281b7058608bc1188af50f1a17c42fb861321ce058a3c6ca5701da188c16281b7058645cc90641ad815a16f42fe829b1d0611341f084a50dfe103c382868d0dfa1c240918317035a0dec108920b0c261474488919b1e7106b607682ed0c460b140d8844d07c2129437d86bb02460c5c1bd8211035a0a6448981cf839e3ea20d6c0ed05da188c161822f04620b140d6822309863bdc3c685f916f502b62268e8307c2129437c8f0f0b7a44cc2fe829b0dfa1c240918919121a0bd40aa8223127602b449e851f0c2617c47528f3a92770bd40aa8275138e1aac3534919927e481c48645bda1f2048c49d90f90536048c2268e8307c2129437f840f1232259475089570a3e03b41768623058608c416281230f3606dc49682110b7a157c31d85f722cd3a8607682ed0c460b0c1178231058a048c3cc879b241d259607682ed0c460b140d88123089a0f8425286fb0d760c5c4b28fa906f608440e7c25304ae073a48cc44d1d060f8425286ff081e1bf437087090df23a4414d90f90246251407382f5242e3a844ab851f1f32108c20f80ff06f2019c0218087123216ec0aa822322813e664ab851f05ea113414c861304b2096c12a89190be2055411180ad0197310c2ab8414815b09d4056917f0476032c264805b1cfd3a8609190f905363a0c22683e1094a1be4748921707f61e643cd86e308ae3a842fd8423083e3fbc4ae873b1f313a8609190f905363a0c22683e1094a1bf43848ea10be20a6430989190a3a088c90ccead1e493a8609190f905363a0c90b80f91d41485e17a844d07c2129437e86e10e1225942f9829912320554111921712ae147c30985fb083e03141bc84c9007639fa90bc44d07c212944b2829912321be4748894501ce1b8c9038423083e03fc7f780671cd62572903c2f502aa09d411183e11f5217cc22684a50e0a1a3437e87090c26094c28e8f391e4a00ec7468097205e16cc70c4e83824643e414d9207111248142268e83242e21f48f586fd0e12147c07682ed0c460b1416185fd02461d4414c861310e617c431d855314ae483290bc12321f20a6c7419207240a03b41768623058608bc11882c502461d3c3a8920f836e483a903c8890bfa113443c861b05ca1c941588fcb00ce147c3a5887d1e6239ac25283d510fd3a0e44485fd240a1d4422688811d06122472692070dfa0a6407682ed0c461c2443982c3058a184c118822f0a3e06b443e52159da218ea909c623242340bc31d520d84624832907c34b02c5483679a834d22cd482e0918623062e17c431d855f24160dea49ac935207a2592905c2110c2216f2904c3a707460f12903c889206621e2902c889207a21da901c39f090d480621d8038a29f05841004a23a29e288a8ffc529068247f636b870e94470f5c511519980e2288c8a7c421076d449e89380d2a0f34644312914e9e530e641f28f289ffb0c2432a49fd85ea27f227bc57507320fa473185891e1613dc7c549eb8d2e3a4437386f920f20eca424c4950b123d4a376c0a70dd917762ba83d7089a1a5c748905d10921b9c34586f90af2024c24f820508c617842ee909d07e214cc4ab82a113d521261eb86971d224174373868b0df215e4049849f040a118c84e85750bc217741f88ffd109621247c5507ba12e46621cec3e90732162424a8355073a3d4c2b983491cc53d4e26d8e731ea53eee233849e9f47019c7dd46d381fe288c23386e30df23e8a2c6c6d30876163282ec6971d221b9c37c907a8b1b163482e46d387320fa436951fb8a620e3a6b2c29b128d243614c890c97f32fe469b816d1ac93e7e1878f9f04f91c0628f8700a3eb47d43a247338e66102a0a5c14b0af207f28fcc35b08810b0616081069df30c0477c51f78c3a197478551f58d8e0aca8f9c0ed15e9243e14a829b0532243a8f8c1c3194147be22c901f002546260aa91889cc3182c73051ed8cda331a8f5c3db09491b2e36586b093a70b5c4e945158a2a1b3a8f4ce570c75458e398846522c5475622686cd0d9e3c3c79891d4a3cf078c8c8499785be265a8f2c5f92085423684685ba951f0b5c16f8a8ea3c714f4336417382e6432a8f0c92d207a246a8efc319063632aa8eec0671cd532b66568cb8a3b704e409b82be9527184c2fe91b095171ba434d80fe950f2a1c1ed83cf15252a1e54383d5151547663a387090c25475e0158012a3ab41447e5512387ba025a391c6d1063d08563919123042a22aa8e9c0e7067d4746106831e9e273c4c08051cf9e4e46428e6c1550c160c3c13e511f889a0b7c2fe80b5223e2d448e1c6f9238626fa8e5c34716fd47267cd805aa38f10c4243435986b21a9a8e2c3e709590d661ac9120a387119c250494fa3860f641ef894ea38721f41e8887ea383254c4ac83d3110946fe2cf9190a37b039c16b8eeaa377027c74351b988a2147c15850d585ce43528dbd13314f146d614c89d4a3670a644e751b1853227828d7c09f1f5546b614388c4a357197c85351a98c3a46428d3c68d012546961808155044a08028d1c4c909aa3bf28d0c60b060a40928cfc0c101bd467606080571ce1466e01d809688eb0e5c23a4931850e24c2158c5fd01ce) (ReplayFast.packedGroup 6 0x1a3437e868f224d368627d83aa98f3113c05a87050d1a1bf4347803f224d1616316858516552ec63718e9100e2041408184211f592cae24a839907d2471c7d84aaf87c22aba489c44d122524c614d8930955f3c542524a7d8602453c77e4a5d96a202d422685fd223a470a528c43d04f9278629b853109b525761048742927f0ff4723493587ae01c410680928f331e643a5433d87c212920d7c295015a113419e8e4d094a06bc49f91f7125e472c49a439d87ae2a8a0d7c44d067a129472681af015a126c07e80f901ea04ac1ce892f0d4e24d646e83e1157124be52888d907c22aa21cec3cd1a2a0e741ee8bb10eba237424a83990b12425c1fd8fea873b0e744978aa511ba0f5c0e78aae925f0f345bf86a7074223645568a7907ae17f43928fa315450e761e68d15000e15ac55288dd105a0e741eb8aae867b0cf44ae893f035e02b407a800723ee18748528c78867b24fc0d780ad0df23c3c4ae89350dfa1c247308a7d0be60a644f0844d0df614bc4a8892f0e0a1a34371849b01ea0cf43368b2a867b001c19e85751cc62ec452e863d0c76120431083ab0372174c2ec8da106e239f416788cf1d4629ea73ece191b1e06fc6dc4a5d8aea29743178b2ba096095c1298d2894bb0cf47318bb1000e027c1b1844d1cfa2c8473485eb1d5a002420085f9097a14e41b08b2b0852035c2438397073e2972595c0c1165611025d8c3dd079e236a52ecbb106ce0dc452e82cf1c0939f621984390bf6181c24386130bf20e7c12b825306d213f468f4e61815a1be4787895d126a24fc14c89e116fe0d34057849b074a0524730866d14a2426a730c00716fe0e941d480f5066e3d9c59585dd0c4218bc0dc8e3307ba0f3c3ae84f711b52cae1128b4093c3273c89989e096430304590495d835e24fc4ab895c928b0b144a28e6092bb188c0768935015a126c4ae866d14a218e4549c55f07460e9c5958b9f090d257631185750c7617c40768af5126a0d8c49f87050d1a1bf438481af015a113407c8965000e15ac60d80131cfa398c52b8a930a4a275c451895d07ae01c41b8808e9837130c26a85f894af03b44b2862315ea03041a78a570872306c77b80128ad703b44b286231e1615d457a91650ad617740098149087210dc5a085cb0baa3bf40af851a983701448cf4a5187ba0f6c470493594a218740d78935015a24fc07c80f523ee001c60d919d18f30504115849723660b3c63c829911460f841088b65240636c263cc8e1227e277260dc299214a2752528c0ad0df23c3c0d7893f126a294407c919d236644cc8d84abd8aea0fc41d54a7d957a44cc53e495d8df614bc226892f12b92dee1ff85f894bb233c53d807107ae0eca528d1b7155924d60d7893f126a255e3118e6101da0c1416289458c1603047d7493581da188c57a80ad035e1be478787050d1a24fc4a286fd0e121bec297849b01f2255c3368f431d0a24d24abc9650c462bd422685750c7617c44ab845f233a0fc47648a9312ba14747e8892e92cb08bc88a495d853227624abc5f1155a17f430991b50a3a0c040aa822505863a340d349459ece2dfc2fa84fb066e0d1c46c8825128a29e48998aad0c3a473a4a2cb7f068e3d9c27d80ed0c4617741d48007029212545a08aa3040a1d0a49fc0ad093603f4095493b81da188c7a18e8515ea24d68d185f892670e641e441af850e06ba489c4891d0d1c0e2268eef14d906be14a80ad035e03f424d812b01ea23142268a5f07c2129437c891314a23c3c8998a630c3a125c4628a5f000e084422683e1094a1c1434687f50fee17743814913918a297c0038211089a0f8425287050d1a1fd43fb80ed0c46024c0388a5b092a0e642ee848712261004009492f8912101a48cc399238e0f2a381c093122601c40098a5b08021c0a489ca5f118a001c52e83e10422393438286ff0d1a103c04b809300ce01c452d839906ba39ac7e7851f14b1055e0ab9110921b0b348e841af852a06ba3a1c3d7232d06be14380ad035e17ec3a18c1a835f02b40d78a51118a113448691f714c5243607382e50e4a3bac033901314b506be05688c501fa126c09585750c4618ec8fb8c1b01f217c4076844d053227244868a5d0912393437d86fd0e0a14bc384868d080e184c112833d0a3a398c52d83d700e2023c01d8ead035d24360038b7f0d4e0d342ee83a514b205241ee8c79170e073459d477b841a084c13b45dd87f63b345bf40ad8bba2ff405645dd815a199c78586230536177481e863f02461134902877d0ef624bc27b80e705ca44d23cccf3109491e3629e838a8bbb048c056829b0cce43e4444879b0f323c2c27b862312ba251403880e70bba040c11386bb85a60caa2dec3fb092a0e641f4858920f50fae24a8702839f0e641f541ad892a0e641f485891cc615cc2b68f5282c70f5c75140ad824643e4056829b12d622142fe903d126e06b44a080ed05da188c161822f04620b1409187910f2606dc0e78299122a1e342fb8162839f03b41768623058611344b08e4d0be61bf414c8709122a184c111851d1e4a3a3490841ad889a40cc89984890e9625847988fc3094a0f744a940ad889a3a0c1f084a50df23c3c3718e91053643e409185bd207a44cc48880ad126624bc17784950c4603b416281b123c208440d6893507f61c0a0d6c44d094a1bec35d81ce815b)))) (q (q (ReplayFast.packedGroup 6 0x126c09589431036207c5508819103a06b454e848d0b3202d44df89111c8e2a54033806900da096c0508f01014a0a5c17a867313a21f56354822302aa053410082751ac2165c2ce85eb1ec91d0e07e849b0256032c0d7866701f21a9c0b18e910df23ac44238ad1151a211417284f71cfe2b220b1c0fd093604ac33380f9019606bc30283dd1d621c143468163067e1cdc1f48c7a8e6f2b644c0895a82c703f424d812b0cce032c0d7881b103e123427b816315291816568895513022a322b5c0e7020603fc172856a8b33250c24680b5089e034a2c2cfe71272260453b433f80e2039c19f80ff0ad702d44b6448d951a01044a141ad928629544df8aa08197032c0d6848d035e048c471862301da0a042cc88cc835b06bc0658123091a188c076849b0ede15ac479849507d606b42ee83ff0cda3d0c74285f88ad7240c47182df0c4603b42c286f90e0a3da432386d1119a15ec4808575060218ec16188bf0ad60b447468dbf063d161672688f9015e472c751909111d91236065858512ae12322ccc305128912363a18585092e3bdc076862315ea032c0d7860507d610041ff87370b32123472b8e850c76193c763473781da188c0d780cb0b0a1d0c30283eb0866258a302c4970bba3bdc8fb80ed0c462bd439b821906121814162859503de075c3ea884905b636b460f807105a228e2424ca6b202a29ba3eac64d1d0a3daa39bca7315ba2b5c16d8b2a8c0b125c77b91f701da188c57a80fd06120b14161865b036e10b4219843b0c0a18247b584871cae18ec27784fb047200241cf808507161cdc1f087d505b6389471185a51c411f565358a0905a201c4611473794e62b745678ad70172122439b45dd8c4603b42ee47438b0a032c09181af23ee188c0768ac307c23bfc382868d0612001c1088743156a0fac2cf8ffa8b0b032c09187d50b0a188c076849b126a12541f58ef707f606b449d47d58b0a295c0658123035e03b43118af50936421c83d849507d63bdc1ff81ad0cda18e42ce8e56835b0e643118af5035916160658123035e2aec076862315ea126c563883b0faa0e641f583fb127606b62ba83e90b0a06b431d84fb10912aee0658123035e188c0768ac714c21f547b483eb0df20fec7268aba96570f5c7e790ae94af404431180cb024603b40d7849b20a224d41f58b2b07f624ee336893a926b032c0d789351c9a3ac452b82df1fd942668e58ac894af2b7c8e58ad0926b032c0d7893501f2295c14889f0926b1c1434686f91f9e0b7c49a8a4ea0a3188c076908720f612541f59051123141ee83d86f91c9a3ac47f6ce7f1592472c56a4e7f80e20f5c73f84a508ce118c20b81031fda454a83dcfcf20f5421e16d82df14ed41ee56c8f6914d540460658123035e4042828cea121ba0b0a545c41b1515404631180ed09362b1c3ea83eb165610c43368fb1074e18e23eacab500e20f5c77f86f90faa3a44371901115853bfe726909112bb2aec8e58aaa8fab188c2ba863b0be22ad477f8a610e0a1a34003856b1576110c3ea809f14ae25744ef456b815e15aa812c467094540562448a22951701c454583b4974701c45d18a22a00f167c4b14a2380e20f5c73f84a305a61be432d8e910dc615e45114fef8886094c12a87d48e471c8c3824fad9ed23eb24f5c35313d53f46168831e9dcf0b7c7734fcf87ae2ec27d7c103020a11cc20e4eb187ba424273fc3d709462ec437c4c4586ae0e2a39bc3d700e2112c39083530df227ac371873692c70c2481240cb8196126c07e82f30255191e7488f0f0c8a191c23990a08197032c07e849b062e04aa245c2df0d9a1b3c2458f0f1e62414420e40cb835e032c4a680cb1dd606bc44380f912d20f843ca879712da03b44958211188a258c22184891c9a3ba437c870512723a44371868d05da2444049809712b6019c01d8e6b12aa010c48b82231d6205543068e7e988b25a41f0896d07f61a9c4aa844b23d61be474886e3122231144ad4eff85ce01c41eb8eff176211947d6c6f909453e6604d80b09e8b13cc0a440cb81f2032a777cf4501a50d36756921081973bbc24d80fd0256032c1a6837a945b39342528add07c223e21a6c0ed035e0d3405380d115ba23e41f08211210e39121a6cf3b145a0d3463a8c43160a0c9c62c862303923b44637434d84aa09446238c49064e18d461f81cb06993cee7569212988b125480a434d988a094463740cb81fa126c09591610d4e032c12980d104ae09041a68ec4819703b479d916107f6100c22780b5035e032c516868f0dfa129475190151c690d3617791db1d5a2f1c6948d0f00b601841938009001a401c76a8eb10c1a3962065c29701a600ec1a685f104aa0964065434d8d4e0d3463a8c73064e3ab462c915f1886072413b434d8d4e09447cc8415188e0d340a44f999d5a31241938c3f22be072c13b4f3b9e76094c12d82571f32348c7d1cead1c313e6612b8253205e3b1431a8d289e773cec637825504a231f47568c449e770fec8178a2d1e2b188c7684e3595ae0f844794c7b98f6383484c82611d5a38d2777c0fd093604ac775c6231eb53a8e1eb83cf11f21a9c4764ea188020ffc11c479987aa1e62743c5f10e5d3a0e73581e31e51398e1cc913a96a33cc4772907108ce3e3a4dfc44f016a0b9c3018ee916a2119c4df4e6196d2121a723c0b50e0a) (q (ReplayFast.packedGroup 6 0x188c0768fab069a02a477a8a9311f217f42268b951cca17c402988e70a3e1ce45cc861308ca0b4c39882c506523c3c0eb86410e4215ec4784053817e014c7364b99889a17f428f873922c6184a5cac7650ec618d41d483a3074e2a5c473851f07b62e5459c8b9b04be2e125cac3eb090e23c45ca90b70af62e62549c88102463eac05480ed0c4622e447b8f1f11ea1d943b1908f07522a4c1d383db152e239a440c88117462d5c47d8c4911a60b8c1728bb098930b4c5ab88fb0eca1d8c31180ed18920b0c44b82e7118e08bc6bf8127019623d25d1cb5711f61d943b188f91746234c31180ed1892225c52e88f50926049c3348b2718c73b448474c49823211c25d1c61b1f961d2c7728981112e3d545d14bb1912e3d5446348b98aea22e431e866711b922e62ba88b91d5a2ec4311862f22de234c61ec2cf183f386c6948bc1838636425d8cf5b11bb23e414a88dc8ce719cc40c86f896af2d5c87c88dc97470a3c4634b57852a23e2595c3f30aea199431c863d1fca12046d04b1ba3be32b257ac2ef03711ade35b8718882b0ea420a4adf95be30ec12d8cc495bf094c12a8c3c87c71534863424f8b4e0ebc1f1424b8496093c6494545870a151256cc50702d22ba256acaa707a62ac2563cc63158e2b54693824f1a1d2b5612382611a2d2b1e6208c430492311a2d4c5a9219d2aee2d390ce956f2adc00d801f18d12ade621801d1a392a868a8802b1f42021254cc6b10d7206ce0a88005036515162788544952f117c764801300a60e3254ac04117812a2e17d905e85ff0bfc2f44a7b8192020c53bc0e902290dde06e837701b129be11b8c3894d70c347d04a57815e048c7d54a5583863b2a516ca2d14aa31241238d1894ab09741228c64945b34a463a824b1bcd288e5fb83711c0527ae0998135034919fe33f804c812742140494739889a147c24e87390c2527462f58236932f039c05c82e1020d026607c8098932304644b6c09920c9259626e850506e616c4294495f89c21c544aec34112b71b5c3544957990e06ec650495182e243224a2c9451a2e09446f24945847a08fc693494396322c6c243493b89322d5a49cc9351e22441249ac44d094921b63718f0f083d21a60918f7890ab0a5c14c892a822303a408848498c3a197c31b4491862e0a54724447185e202647d5441f876e0ed420f8fde88db11c432187470e961bc4772846d020d11c6239846b1d1e041a211c3d70ad61be48128490877304140818421084611c423983b91ec219222c2c6f90b0920760938ef28faf046c72547d586e20d023a1c92f154e0f7c55f466381ce0b5c08140d385be198a047c1af01a6023c0918eb11c9a2572390c0811cc5034e06981230df23a4407f80cb035e2a0c7f38a610e421cde2cf91a88e43032c0d78a8310322b1a069c6f91d2203fc27b80cb035e126c07e812b011e1c847f382fd01a624e44b4860b0b3e40c4794832712aa41e448b80610a8e085c0218f7a8e4313dc06581af128519ce073861b1f061292331cf0f1d223eba302c60505ca0b5c55b460594f60b7c54b4585820a040c20d8fba8ad71b8c74891988abb1a5c82e86e7082e0eda248c4a3094a118c54540ff835e157407f83d723ee38d207fc491035e15ac07f86c115aa472c8488ac881ff03fc2488123035e2ad416b855d0df21c1474886d11fce29ac85289f104260b2c18f456b8aba187407f84910b1a048c0d782e105ae298430591910af22e8c8108efe81ff15742488123019606bc5418a9507ae01c407f8bb10df21b0454c91cb151a1c840528467020503fe30e807107ae0b6c52a860b232215e45d18a230dd21b8c233869b0df203fc20d84a48abb124409180cb035e18142ae83d70ad515760d784910246032c302855d01ce2ad456c861b1e323b9c24486f915aa3ac484c456b835e048c2ae856b0b0918165508a83152a166616f859787ae16365d885858df239fa2aec2e50ab915ae74891d31762157616b8ac68923126c07e849089ef126c07e80cf092304ac87c808e891b01548014449932e26421bdc44312a103ce079896481b7117c06d433f88a21f5a0d6c3d91edd058e1e9849081cb476c78340d38cc61632052c44b07ba01c44f540a187361572047c0fd093604ac06581af0142023c37c8e4d1532215442b8adf12be0b945168e7f0cce13dc56a408f8142032c0d78e9102c60cfc04780d323ba15aa047c1af019603f424d812b0142058c19f86e31d22250c40d881f035a2a7424680a5016a0f843828495073239ac794868d00ce023c63c80ff0b2e167401d89d101ca3ce429d902b07fe3faa19fce91093611243028a2d0dfa1a3c19f881912da2b7c05a8f5c867f126c2248a2d0dfa1a3c4a18a99014e16620b1ce91014203f424d812b062e032c0d78f5b0aea199c310837b0372058c1f88d151c660f5c19f881901a621ac27b433f903613dc54a40a1835e1d0c05086f91d623f0c19f448d9286391454e433f959e39144aa40a19f860282069c33f0e6d02965508a9d152a0f8448840a19d2203f424d812b019606bc302844b1d621bf4347848d067e16142b58fe70e6e019c034806d103225b4435886f10d221b405a804105ea3d640698f01052e029405089f90ce61f5240cc0e71e1e3a4430d90e2891b06bc0658e910c0a3ac437e868f07ba112c371874301fa) (ReplayFast.packedGroup 6 0x22fc43a828f115d07f6144829f141101160fe8fdb149e0114490473f9d920e4a022cfdb0cd23c7c093892d083e1cfc50689fd145e09dc2a3804500c22ffa2fdc35307a215ec7b88fd483fb07f40038669024e3d3a0fec1fd0bf61d5614a892a8c8719947a545fb8c2a190c20f83630bf607f433482f520fe23dc4fe8ccf152a456239fc6652075190e09386158526001a2fdc615023617ea30ac06f0bf707f42a4c98d09a70a6c48241fd9e3e001c092806f03fa085614a898c83fb049422e84af1e3e07f4092841f06c628bc34990a70a9209dc00380c108ba0384269802f028208ac10a8d4f02d63422269c125083e0d8c060845d00ba03820fec1250182117424980dd01c202a402881fd0c463bdc1ddd1f3002507f622e81250182038402880dd01520554257841f00de1a4c249917f221a0eec2fd860d04e207f4242834d07ce18fc5d886151cde134c3f4461589a2168439f44d386c618fc26991830fca1f643aa85a121e907f602880a9024a11742578693214e3c7c00382df083e18fc24992030c2a18c431786430e8e1b842499203090200ec1e683e7074a02146ca90e503fa435c0ce85010e7e3fac3f487e50fb211444dd473f8fb628a21ddc0c101ba02a4070873f07753c1606491cc84f3181c11882789e03089c47a4eff8c8e3c12335c45d0cd62072779c60b1f3d3b9e40c8f8c9da70f647654ea39d46432a20fcf97083d3b2e16f83b89d8f0a1c4be49ff817a3792490c295000d107e490841f1e3e001a20fc29514610ee62bd841f00e20ee2490cf97124227fc003829f1461041605a807105be107c0824ebb9da61c52751ced3214527fe50689fe82230bec0884a0d88b639524ffc921146228344c18f55050e27fa506c0b51462124c72a8669084e22045078fa721f228ca503c3530af601c45038a0c9937262c4c6851f1305161664d818518fd029603880a51f9e16123eac0190fa903360068011019a445a74bca9317a53a3e20083fb08fe35fa746c1191d0b0bec79f4e7f923602e44824ca585aa3c72640cca51902157c6d04d95890e187473a4ca18a0a05e46ca4c81994232040e28557197539de0688015009529ce281852914e61c32736c7070afd392e02781e31e52392a650cc81037e0714652855f1b4232ac650819d033e06445db8cbf12be325a653c6710e261a0c862852b051e012a4afc3710032257a650c55f194a05046d04c81994a32047568ca104aa329a725c1df1541391e0b78505004a42b2720c5051b2b00946ca4da19902323c0e28c8699b3124c24b866c8ca707843294c9f993e32960e691f0993f32940e08cc094eb14146ca4a738ce21c524abca7314ea36840de895694eb29cc64f8c81038e3282539d02f14ab29545398ca5037a3302539c1cb037e328252acc9f195e071465548b989ce3a5c52a434f81820d3a323c2df0c8d1a5e66b8cd50b4a3362349c1251171107e34d874d0d2e1b9c038857b083d10763a286930c36107477645938b2604b2538c0af08b2037a454c8a90d8102563468095007639b2536c44d079e29b484e86e30dce1be43a4849f08ca3f2a536c44d0bfa11bc231874094cb12243484a5f822e03a47814a53893201bc8c249cb822e02f40418e76932b0aec7e9496d8cd212c249bc1211ca9128e04984a29197010489147ff817a37940ef8fa08e07440405e8de501521a6217ec2fd14be0a5453942fd85fa29d43fe89950e0624dc05a87ff14a63e9c53947ff85de1ffa17ec2fd0fff1ff44ca87ff024e29c40d78a728fff1c0c49b8a730542455c4e547fd85f604643fe87ff12d91c0e78f8a710e0602bc88089952396299452b8a531196112c1ee84a51c821be2381c12314da1d944ca8f1f14e2393437c87031f56294c720c81921f229d2381cf1f14e21c0c5394e399c720382381c09f015e1c0a71ac43b0719389609c813504e91f5627087d48367141c2a781b28e3319c43598e9309721c625fcc437085610f4218904f03460e042a1413b827633a40bd8bf8827704ec0c38bf89bcb045c73b4d9582a242ac2934bdb9b2a0dc45ed4dbf86e234ba6d0cc9f195607046414d27868e0eaa48cc4951231345e18980830cb6120424283cb087a0452656c0571cd901fe05f807e98f7148475d42c9827204dc1644c7987fe08ea087c0e9021d3196106876a84170854003820b13ba0844451420b8412082c4704a37892e28da631c0e90f5a1eac7374c49a35a238a5d8c0e901090d861bf803106c12e8e09a813703f92e6e8ea831e95b72e6c82a8adb1add2e6e6808d23037e33ca5cacd2902d6358a5abc5fd23b244ca590ce1f0c223852549c18302ee339a53dcd5902d6347a47dc24304b2343a47cc09b1c820bb411d48f7a2ba3eaa47ac1231ead23c60e88328896719ac259432f85f60cba473c66b2075237611292188a2b145418f43bb81822c848168051047613241ff85ed0882121c1dd836091a73efc26d48c786263e8245cc45d095922a643686f88d2311347dc910489171b3424586911e1e10647ee430386063e8244bc0c90fad1c8639088dc9103188c0768c628ec70c3453d472191f21c8445c88f716ae23ec4408f1f11ea113446981230ec6225c3b2c2fb1f411d8e15882870a42147c46388e7205a22a2398c63922de307a390c8b911ee2d5c47d88811e3e23d409187650ec6))) (q (q (ReplayFast.packedGroup 6 0xede16a884c820b160408380b3020a1e5c7fb91ab0ede218c437811f1da61ef2082c107016639743b7858110c60f641db865f10de04143de811b00de0a2440043b79cce02ca0d6c33702072dfc14987968167041c2c08103035a0edc21080b310be211c2258a0d0f2e47ac37c8e911e1e3cb442787bd16ee21ba059c3b7141a041c08181ad076e0fcc2c08421089a0f5425286f91d223c3c882829f0f361e1c059828b053a1df48e687748f0f3bb45bb87728843210c431885b08a20f3c50687931272129443386f91d223cb45bb87b8876f041c08181ad052a0eda1f9c1ad0206443c42083f316ee125c30e87b5127e42242c0800d0ed22ec41fb807118590fce26884cb10b6160443085a10cda15ec71e43b78b02217c431885707aa1b0437c8f0f109e21bc5bb84210edd06b6081810707e60edc0d6811b00de047c40082890f2d06b63e28581023e212c882857b0e8e1d2437086e7081e0a7c3a881ad0f0d212e14f879a8f8b218c08d806f05160bf21dbc3f30206041c2c083b70f72218c43391050e963b948e9876a876f0fcc08385810f8a211c43787bd06a60f44427857b0e921b9c1db80710edd1f161f981070b021f143d787c1220a15ec3a387490dc21b9c20781ad0ea51f1608384d10206132c1f985a1221e16043e2829f0a3e1604006808510961e6c61887509097147c0928cdf181215ec03887708f8b212c88287490e961b9c77289810f0e1a4c3b083cd12210fce08391ab07e60a4c3c343f3820e040c5bb91ab001a1604042800d00b6443c32f83f30ea21dcc3c9807121ce30ca1f9c3f30f8a0a7c3b747c58082463a1f9c7bd0ea61ee4020851f17fd040e1f9810702060a5442340c9819229da398c5d90ba220aa081c2a309a206e42c0810702060f3c2618d150aea47dc3e282cd0e6217640a48ada8e6316041e787c5059a0a8c26187310286089415184d103721f1416687c79b2236ec0df8e1a8f8b1fac49c87ee8207041c3e285810ed2217c47d89450f6a0b5c0738103053a1a6c14587c70e9a1fec88290a510c1251642f8a6b05161fea47dc06700e227fc3da47c590be0a7c3c7442190be1ef442383d705ae0292083c9970ebe108441d8581020e20cc1eb89fd107e1f1447d86f91e1e3f341698fa08f8b25143e249fd96ee265a083c107235610843e28785054220ea083c75f07e6041a4cbc75f08421f1441d85810f5a01c41508785132e20cc8d59195107d265e150878507fa0ce41eb858d11f60b9417086fd107e1fdc3708a37138a117c413494585421e12210c4210ebd23ee19b86c116fe20ba320cead0fcd108632081070842187432f8107092e0cec1fe8487106e20ec2c084cb0986003447d8c63176201c46198e670a7d23ee28f8e67104d108632088371066041c2c0833711f620bc5bf87851c8a1be4748842091f720dc41983d90d821be474888fb0f0a1086478842091f7429446387f70f5a01c44cb442196ee1eb2083c581106e0f6441d883f0c3615ec7ea874b1e62041c49a8832820f20dc2c0883b107e15ec30d8fd50e8e1b843a486e7081e06b4413874b1dca0f644a2842111f6039c1728071020d23ee2c0883b107e15ec30d8fd50e8e1b843a486e7081e06b447d8826928b0edc03888fb9f2e046c3d641ad87b2114428f8353035919062c091f707e620ec41f85fd0c360a8c19b84d110660f5c22681b911f6209c1a9864108c612247fc882f0af22dfc1128785051e267c3fb87ad061a44da47dc33706762af2320c61b0e82424c16982e30df21fdc787822502aa3e1c320478d866e0ce422d83f50f191ff67aa87fc91e3039c8a547578eae3d543a942a9998e32a41548cb691d7251412a88fa90a70f5c1ea88ea90a301045d6484f85b2186c2bd8644909b039c204482b866e0cec1d547f989261ec6076893e8b07188c2c143f387e6345208fc45d023e02f4529478b813e244a2c0c8510b020a544154583893203c449f4581909a1e2c2c1811d0f620bcc4298f1f109e214481e87f901820bb43118ef701da160421c82c511e209f2426c29b10a1202e2498ef68b07202c517884d13fa1fe417c8853066e160c42885fd1eaa267c3d84a2f90a228bc14387f8945f004426a823b10160be44298403183621442f98f55145e1ec4334897b109d28be31e902f128928a664f8da0941b0cdc5bf49fd866e0a142c1cb7f0f15160605681190f6112e62c084b90b05038e16b8a9e818b17ac4e88e69018a004407149bb83d60caa0d6c1ad1ee922a630d8fcb1e2241f23ecc3d50af622a20fec285124d01160fe80450cd2058e1408006808b01140b187d9000e248e49b88bb885e0bec3eb47e585120a2c49547d99efa12420fec04503fa001c14a8a0883fb011478f8a090536246a0b1c163024e058c02281fc883f0a1c45f41fd824a001c0fe841f053e246a2ffc289000d07f649582891411058e02281631e3e001c0fe88bf051622ba0fec45d095a0f342578f1f000e22ec0fe897d05fa282c76583e7140107f678f800703fa0a2c4c641fd88ba12b41e684af1e3e001c45d828b1496293c76583e71471058e02287d903fa24ac482891b1cfe058c334841f8516001a0b1c92b0bfe107c228849309622c9c1f38881124624740b18fe68fb70a3c4be41fd8fb21f6c20f8363152a07f48be80068fb719a40fe80068fb3) (ReplayFast.packedGroup 6 0x17c403806f007e16043ad810510260f5c2c6842305be0b6c2bc882323521fca082c75b100e041422e81252356208c2578ed3102d047e02f8129023e00fc4098807214e0412094c03f00de06bc1db411f80de00fc02f83b9023e0cbc03780fd00be160400680851e3e20243ad8071001a1e0402d8850823f01bc07e803f00be160400688170426027c1f98809221e11441e8851f025202143ad80711f7a047c6044129807e017c1f9806f102602b409443f380be01bc01f82a10773204c05683b68543116c40e41298252205a109c21300be205c01f858110260f5403780ad05410ede03780fd00be160400680850eb601c460642a199b603ec1d390ea8427017c40b803f103a049c22d81299012443c670411f82521e02037c03f023e017c150878100de0a7c403406f8426017c03782a11246204a150c5830425047e109811f1dc2045c109411f842601bc02f88132356047a072c6e50e8e17ea037c21300de1d9401f805f0542046417884d50c460392150c781051e3d543f9406f842600fc02f8583100e01bc082c29f0f0101be02f82130b0600fc2c080bd1f423794169806700de20245368b77104501be109845f022e01bc0824213807e00440068213007e0a84189c2950f590a8602f87a905423c041f942a1862616043dc84d100be1ea426580a505410c4e2c083b9007e017c3d483f3014a1ee43da83d5066e2dfc3d986c10df23c3c37187c10cda17ec1db81230f5e0c4c3ce43f3807e0a6c3b943b980be202c3d4432f88b60cdc19c800d09661e341fa838d02520162150c5a10f8204862bd8111974a3bda085d0910c8e1be2063c5231ee9029631484970f6102562028c6e807f029401f80950f7900fe063858100be207c00680fd010a1dbc3cb885f021615e407e803f025604365428ef6821702d403883d70aba1b4a01fc76f08461dbc3cb82f310de01c42bd8863044e1fac01f9189137e200201fc7970ede00343e48059007e08245d440c78ede017c40f8581066e004404a87bd014a217c1eb8b7f10ae1b0437c856b1f9e15e4169810b10020b9c4378963018e289a085c579234221bc2bd82df10c63c0441d40a580be202c40f409580be160c40f405f812a017c052886302161ef4088885f0ede0484086879682430bfc4378e450df23c3c7c28f55100104462c0805f014a218c04a810b0f7a0bfc437857b09a2132c2d08f1f126e048422d910f108e0cdc0068cd319be0dc402d8bbe8217017c0528863012a1604073810b10be049c78f8669096240e43cb83cd108e02d487c886f140e1dba085c05f014a218c2c083d5022221bc17283b90edd029602f8581012a042c150885f014a0aa687c886e814b0cdc19d82e51a2a2af43b783cd014a211a085c05f02161ef2150c1ff0129017e154832f054202540ff878f23ee017a0ffc12711cd017e02f8095065e0aa407e82a309a20034430861b0bfa0b944c0869b0e9a19242bc8227010a06e40ff82f508a50aa6197805f012a199c0d782a309a2135400881b904760aa2197c2a100be02541f9832f0f2602d47d3866110cd0cbe2c0832f07aa017c1f982a1012a24d437c8819084219843cd442187aa24d437c88191d2223c43308770865f0cbc1f9805f05421e3c05a80951f4e198443043f3865e0a8402f80950b020fcc210878f016a3e9c43082f908a70a3c3fd442181ce06bc1ea89350df23a4440c8fe7065a0b4c7c7877d05f21e6a1f9c793016a3e9c87c8866865f0a8404a90fb0022306c09386690c6e12146bf42a1866e2dfc02f80fd012a1604006808507e63c7c150807102460cdc5bf82a309aa004411d8c1b1816090c60242a18ee21da439a872080bf02542c0805f05420cbc33587b502221f0422986670841114e1eb875288430cdc5bf87b30cd61ed424484470246186c2fe90cd0e810fce19b8b7f09aa130c2fc8f32865f025487c82a100be02542c087c1065e199c3b984530ea645e43da83d7094a1be478786bb1f990cbe11380948543042c02f41ad9b0e35cc0e38cf6821702543338119065d017e04a810b024e017c45d8e5480bf1ee404a810b024e19a481c910f22fa049c33490390f5e147c78f8773001a1e7402f917a8217160408587b50f7206b43ce83b705421dca1dbc3d5066e0ff40088339001a2dfc3d986c10dfa1bfc370840f051a1e8c3a98c7b138a15ec3d780b30f8106b608583b7035a1dca1dbc58102161ed43dc83d5012a048c18987af221e0fdc28f8cd486270044006902d04270a1c3d141ad8b02042c3da87b902221f0430d857b1faa1d2c7988e450ea5044687c8094821704345bb8095066e3d5424c81ad230a130c26582130a82003402c8fa507ee24ec08c833b0222042c19686310755044608880948427025410981ad12760cdc79a862f044641da109c095002204640748d7e8223046408841ad812a046483a410d8eca0252083c28705f9025604a8295020d041624c80bd1f420c4c8c240b388be28da04ac107020a217c0d688571c9a1c14368809510de0b643b7890d0fd50256083810510be160405980950f2e06b442b8e4d0df23a4479683f2812b06b442b885f0912110c22f83b710c6394c3e4876f04260f5c24f870507ae02548de87bc812b03a405e8117021a019c04a43b790be0f5436086f91e1e213c437900d10020edc1f9cb770f79)) (q (ReplayFast.packedGroup 6 0x544365857c8eeb18446d945fb8eea15021e8c3d10a3e17ea53ec4a907191c9e7138e210952332a2fdc57b0b761c9c3718f0f0bf50d861aa8360922f245c65c457f8a0e15fa114c667045122ee18b88ba94ef12f47f8479d89ba1e721a1c4e1068529ce2d58e5a92cb05ec4b24187802e061a4f5c9eb22d111b6247846c94db05ec5394471823211c24dcc4e31c8d1076172841c8cb3140c32c458d875e1632164cfb5059104ee09d8bba80bf182c02f499d933a26e2529c0ab01e528de24a860d23f10ef61de8440945f1a9c1a383f101562a5a506c2190de9195619c833b0e4518963128654940f25144b142c981e20c1c16447d19e7a2512164c2c90fa1234e73988d293fb0f1c01f499d85b20b7c4ce49c583d637ca37ac2df1dcd01362969061009902de05b86f493830f9c7d848b7810624ca2a1c8b71c9913c62788542932f0c6c6f94981863637da11cc2d50a2903be0778238929f187432d49458b3e00fc793493f813e3a1a49bca8715362a1c5448a8707a22a4205fc0bf01c124d62408483058508a629e822920e50b06073861b05ca0b0248bc325122d106e791833c8833206437c833d083610644e045938b2640d2491c2871405245e1938dac8e470f2c01f446b823612c2234c46b08d1164e10c872288d311a47fc447188e20bc48ed41298b2604a2473c13902662b1a45dc90f05260a4448b41ad835a239c0e088ba91cf239c68f4911a05e3ab431e48fb8046141483142c78c460b1a478cec10441239e0d681bd1a0d22ee6c381bb1b61215e89e8857231a36ea42bcded037a34321e2c33906760f1401f485195b6214442b81bd039633ea42bcd0b038a33ba428cadb20aa07346bb484f9db645bc31c484b9d72053a2c3c591007e161a423c4810b123e2a421c43707151fae22c87ea903b03047a047eb8aae1faa405ca1105ca261a3fdc19302811fe63fc8c55048236023fcc25b0486313a3f5cead1e691f962cf83f68f8b03b476842c581da0b12304c59b0c12258a2c2c58502f205ac646409387c2024c72240b1a0fe429c0584147828e1f143e486ab0fc51f163e281478fca32cc1288255190a051c65a47e5847e090c11e8cc5028e321a3f1c7e3190e095c61d47e384a2094c61b47c99e9209541288c928f8b1ee40a38ade8f7345c426081428f63346c3d8825904ae37d43558c668f63346c11f8ddc8c9344a448a42c1878a0f1c2bc8067058219223d7c2dd20811e8e106820711591e762d290ce8cb316947eb418789c6061c71f4657807e195c2d0451980461c541b980150a31189e5f48bd905562f9a312c6250c4e3c9c32c4793a1ee37823c7c4b322e223aa3c3cdf70f0e379a3c6c135026e07ea3c3c2ab1b211d4e3a98bd28efb057413e477589e213bc79a47538ea6356a3b9cc87047e32ca3a9c18719cd1d362008c788e8343cc01f47338fca246a398c17521651c760d380ad04ed137e28184df0316184475e46bb8a0e053a18ec6db0e3a1c4c84f852884db47f4294424996aa11fc23e83ff0802092416282c7047209941368b470e622d3c18e81710d762cb48178b5d03961ccc86c8b5b0b661414037473387f6100439980b104a62c02399c435084e037c07c80e084932d541ff840104762d4c35d8b2d07f609248248b5e8e631aec5968ead0e621aec5968b5f0e66059c0c8819f168e2d6c26f86110aae2d6c2828aeb00462d6400c83710a561c3438986710d02054c142804a8e671aec0a08b2c8e631aec8408b2c8dcb138c0b785050a511b4e010808700911aee1288b548d370ff420091d68ce719cc59f81c5165919ce0e681c116b919ae21391488b1b141c85e85838d9615fa2c0c025075e42f4357868900e915ae1fd84868abb2a9c55581af1341134622f80571de112ce2598ec51886096463944b39d8a094412a8c46856f0ae415b437d86d204321b0c35706fa0d841d5448b86e22fea1a1c3710685121616f848a88a718a47fe445185ae19ca086c01f0219055e0288156825313ac09443e3837e0f8a03fc11700fd10867c8803e87eb378c01f43f3974629f21dcc4470e650ede4a791c0868b112c8f5432f8c1a3be2109c2df21a904a600f83448243048c194411f84323c4c18f841b155d04460b0827c821b13ac834812c820b139c71f40ad815a05ac0b881791a1102b6056817d030a353a056cce5031633aa052c4e7214501be10e8eb3029d017e2cf8d16807f041405680a500be01bc07e803f0b0200340428eeb10661d7c0d7810c815b017c31187f9014a017c0568111014a017c311806f01fa00fc2c08337001a3bdc0d780850aea2a1431d87711836447c5bf87508223130c77b8f0d0e6215d43f18149168102b602f8729014b017c0528111015a01bc02f80fd0b020034042810d0ed5044626884cb0b4202b402f806f01fa16040068ef7164a15ec0428a850ee10416405805e815b017c052810500be188c05687f910b502b626884cb0b420414056805f0b0204442bd880b10c104460888cd91ded041603781af007d02b6037803f015a041426884cb00be0bcc2d08121023e049c4304121824e216a08fc05f02421602082c4d10996017c17985a100de03f401f8581001a19a477b80ad10c2216c0428afb0ed1017e02f81291046041408f806f0b0219a43338813102e15ec211875a82530414330811e820b) (ReplayFast.packedGroup 6 0x6040148e0d02fa009a086cd29004e05d42a88b8f172613b428685bf021a215c0f783a31db604dc15b86230cae18dc7358e58821b019401381751b7606346b181690b7e14341d48e03021a0d8c8c5418d8b7e14342768551026a066c76181f5063905d60148e0d004e01941e28175205e38746dd8b8f172634a442b83a91c06007c275818d1c2a06041b48341043747f4861418d87463b6c15b8137031a08040158ebf1e2906362768137005e434c0f3818c82eb05d4817802682eb00a470680271b7634a40ba8e15030205f61d4837d1c0505d669480291c1a36ec70e85af02ea30ac045817d15b2358a0bec0291c1a36ec69481751856022c01384ed1c3a16bc03290d3043605f45d4421b80ca00bc09a8029078a009c0c6cedb1d7e0fca0bacdbb1c3a009c03281751ac605a41d4818d1c0636440868363174906360f5821a82eb00a41e2802700ca2e3c5c9819b21a6144c09a84ed009e1cec1c083890a8211042b6860713c100a61d38027804e383470d83871c2a13746dd85b3005206346b181750a0a08743e381ef185607b404587310ce21af44c08220843b0ec4135418d9c3636ec0fa8c2b03d236443e3824e80530e1c01385e31c1a36ec70d8e150b6600a40328e1d078a152c0c687c70ff6358c0ba858d185604cc6dd802b137607ac0098df71302099c17e8a97045e44620c6ce1b1c3a152c01383870bc638346dd8e150b660194014818d0f3a1c5c33c87070d8a08746b181750afe19641e9821e843b00ac70e819300ba0d8c1f14027870e00a40328e1b1c2a13746dd85b3171e2e4c1d28027043a1f1c0f481ef0ab2358c61581ed037205d472080ed240618ac15e8df71ac6379c134813304ea2c8417e836589fa161a10ec4dd1b7616cc10e8d6302ea14140d28d9103da086a10ec1f30435009e7018e1b1c2a36ec5c68b911c3a1fec6b18b5f02ea04bc281854b066a13742d986590f3a0db41b287170e3619e4338870709761c4436286bb02a215f430086170a4e087416e80270fa63f2a1f1c18b0cb10e1e0148367a1b20192157c3870b8909ae61581ef1b2206962a69029153100a66948dbb034a00a42f18e1b1c1a16d40e4826b117a022c1b3821a84d736ec70a81811c1a16d40e484e71c3a2aec32c85030e360d8c1b486a10e22380c082852700362c841578c74834b386c6dd80291c1a16d469481c909ce06946b1816904d638741d88c2b03de36442a685650e2e1c6c35986a121a2000c08243b18b6a022c574821f0e3e427a135c1690392139c55d87170e3619c435090b5000204120d2ce1b1b7600a470685b51a5207242738065033606940fa81e918563644127c54d1d320f8a0d2c0651c3636ec0148e0d0b6a34a40e485e1031a013c0f88f29154106367068c2b011622f2014ce1b1b7634a40e484e700ca0e94701801f005238542d981810ad20412014cd29003e386c6dd81c909ce14740c68d6302d2041408681290d3a1a9422286710cf216a470e8029034a3642014c3cd00762e345c881ef1856009485c8029029a14241bc86df0dde09ac0f68df6831b00bc0cd88d680cb36ec5fb8065031a0e9c706808d07523adc701816706d6093c70a85b70faa1b6c389852d1d5a2c8218ece6b03e6195a127c01902ce06546b18023009219ec33e86710dae0d0425a8150831b386c0328bf71b760c743e383b11c1a06340f48d631e8a385438a90ab12c906365fb83b11c1a02342da8e1d0a9606340a28167084a385426e837316aa1c3438986710dd605cc1278b2c884b059c04681951ac605cc3658671075e1af4615822103d626021d8cbf7074a380c0c68e1d03d2358c4af8f451c29063670184e517ee3d1470a818d06df288c3ea91fd16a90c7670d8bf71b760c7470685b5011a22f42f18f4500c90d9e0fb8c2a863b386c0328bf71b760e9470184e51e8a38542d9818d14460c743ea421b9b7626041958006834b153427286a50cf2159a0bfc1951d4d01965fb80651b7634a40bf8017074e0ea47068e03011a13ac1b5810d0682215c36e86830da60124615802316b101966dd8e1b1a5207245fb801702fe041434f86bf16b636ec70d8d2909ce07245fb801702fe041435286790b52387434f86bf0d461b6c34e86850d6619c45c68b91079a0e94701834106de0d9c0d28c2b010e00841f18d9103d2358c0f690b9029a086c6fb850904d60b6c212807300f21b9c03283b0834b34a46dd81c917ee05fc13b81f5034929ce5398b528b8b17145a34b2d965a358a5d4cdbb1b22215c81b4ba59e8e1a7433886b303663a746b18c2b0336013a2b4c5690d492e8e0b3814096bf1f1c5aed08f109d1b2e0b986cb0afd2d6e70685b5217d2d660f38d6296ab169486044f989f243c25a9c1db18552d3e1b48340968f14340d08f94965b079c6154b0183c630aa57dc26721752b6e0ce819f15b52bae14a8e808a17155c70140298a1600a40a84adb94463852557c1dd1ac5223e16c888e81c72b6c55780e315892b6e4d289b705b2266a557c2df05ca2a0254fc1dd172929d626e8a74952f277472f82fc952b423c70d884f17812a46732863b22de2142543cc81198111a61cd8e9b15ea24d2088c60d02210cfe1cc8d2681cb17f42bd80e506a611a2072c5fd091e147c0728353067d044e17d8a8b0106044a3bec60d0ef92a162a780230a0e))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c291908c8cf316946e64659909e215a2b6d0851195159e2b6856686cf059c1b345bf862e2baa1fac3f5145d0e562788394892312442df4509880214221b7c25106dd195e26e8b548cab064c87443f38caa0fca0bdc17b11f514660bd85188c5b0b2c652462b810600fc34c46018c5a286a2f3c91704ce325a232c2df08c912167dc8f8488cf40cc348898c88cb0c7c36684851d223c3c233846521c1178e1888fa08a170c4406444498a160bf2077c9bd01dd084e2248212856314841584031806239e2159c61b0565178606080dc82b316740ac45c7a14a23122e2c29b156916a62d4887a8b8301c44c945bf926239222d4c29b11c5160e14d8ac28aff186c8fa4213842626a4531457d91ca159e2b388908427084c82989928adb0b7c447456985020bf22b3c2e5119d159677191048a83046c3eb842f095914a62f38fc08a0f0e14283434380320d0a285c287158514260758486880b361462884051b1d141e7028bed06e237e227cc031071513c619c833b13f913b6794808489d722ac85883dd1d06279a10ecef5201104b60968db3031e2f7a024c049043a2f7a21fc43f2401139e61381bf183112ee75c8172896b0344637421d843a36c201bc03719551116016873c884b077c7bf43e39cc60fda032c4d50676251403243b184b2382a1c4ce97152605ac5e3436d864228a2136c26d06da05ac69043879a4a070c6c64385870a37ec1b98bea870b0da41b58bee82df05bc7074381978e2fc40e18bd886fb0dbc687824118850dbe11f825718bd031609c80c486db05e4136426b84d6381a1b3c90f11760a5c4a643659b06346c0e18df2868310b471a416d82da1d4a0b7cd21038636220b6c16d02de05ec5e3431d9822070c60c416d9a422fbc0b68d5a84db356c0c28ce684d7361c0e18d1e849f0dc44dc421f8a0a149a10ec0891839035606b80d5088106ce0998364827f18144d141159f6a0452024c04917da022c5d54037827e301a019c085006600da0cdcc65106d0636219801a831335846ab84051895060605a80411eb100ce019808482fb023465e4145821204aa09fc087176d04b60c5818917dd04360e48e0e814b140c2838d5a80cb0ce43914049811a021c61140278a0e160c865401b81ea121a00bc0270036019400b84f917ee2bfc70a804902f62aba024c02700ca005c27c8bf707522bfc75b8e031c2a064456d84e100321f546b186d50db61b740118505194d005e00d802700ca34a400b816703ba358c0b7813f1c29005e032801b004e005c5fb812d014a36440ee8d631a520e8c0f18c2b00523854282810d12b63a4a014c5510b8213b428681a315ee2fe487c83c70b41005e694801b004e01940148d63025a383401180170752380c275836b06821b74341804901122c02096c3a700cb006c0138e1b00ca38540968d29174604b469481d71b2215340be8bf703ba358c282819d028a380c8c08e1f03ba358c0eb8d911c96078461580631d261aa435a86d7036a13a415187870f7231d20bec12d1a5207746b1818102fa38320c0c3a512be380a0bec9650e1e1b5c3ea850a825b07746b1816f03ba358c28281d71b22070c2a686b71601019600d8027005201946b140a5804e075c00d40659c362bfc54f8aff1a52075c6c881c30a1a171c0f18c2b0e321a74052812d17ee380c0d1838509e100a600d81dd004d006e0138e1d003600a427c8bf700ca38540be8d6302f6140c5fb83a7075238347018a230b56138413687d482fb009c00d802903223ada032c02715fe00a600d8e1d1a52019470a80291ac60e9c1d4810d1c1a380c36d85ab06d21c4c372410d89c60e9c1d48e0d1c06007c5a740299c3a019470a8d2909c6006c01380291b220e9c1d48e0d1c06007c1b483410daa1c1c53940659a52006c70e80270b9a13b476c8d6300ca0e9c1d48e0d1c0605d45fb8bf903463ec457b8b951c96080c6158321075e12c4086417589d6007c0b6802306d6257485a41699db6054631187c4821b27bc082c9ed07c2229a032c01b171e2e4c4408eda8037009c70d801b00ca2d746c881c32271019670e8e1b004e2fdc0828aff1c2a13742d2810d17460192086caff1c2a05141d281911c1a358c1b98a6c820b34a454a801a80cb2fdc1b78e028037386c01380651c2a006c082908117ed041600d8e1d0f3a1c6c74f87170ce21f5470181050e2a358a082c0270322051200dce1d0f3a1c5c3598671004e34a400d8d911d3a30ac0ed8d6302de06ca00dc79d0e361a84694818717ee1c4438b86710b4a04dc0148d6302de1b9408290bd025a0d8c00d8c2b1c0631d401583371dea016a032c06515fe009a032ce1b1c3a009c0328bf7034634a4273854b021a36440a88c2b1d3a1ae433c8abb0aca38342d1917482a3139c015804f11ae0d8c1c28e0d1c062aec00f86d90681043669484e70a9607540e88c2b1ac6141c0868e0d0b4e2aec1d78e6d0e2d04360d185d722e9019669484e71c3a009c0868d9100ca076c61588b91d390436273802900cb358c0b68ea280530744013c0291c1a05a470a810d004e01946dd85b707523adc7018167032613841b48d6300031414294870d0e1e19c436b815100020d020b4c367021b05d40148e0d004e36ec694810d1c2a16dc0b4885703d207bc1d48d631856380c1b489b882d334a46dd810d1c2a) (q (ReplayFast.packedGroup 6 0x30e061804302271d5400340c38c2a010e201831716660a3408980c3008601142449033141e0bb48ab8277053228c2146c0c3051a40b40a086cb00890a36146829b051a044c061804508061cd447b891c851b044c06180450912100c81988f7142d07f614d898c8227030c7aa8043130626340fe86fb0a5e134c02280c108be1e2c06e40c38226011422184891dd2030c0898217850e2632061c0c30e8211c20fece4d0089044e06182ef22ae09dc14c8a08818f186c30181fc8187031c08980451e3625fc074840305f61d940618d7e8227044c06341fd8172039c23a82c08227150c02240c793f60114244903312fa1f343e58e848087031c13b82170086011424481fd093a1be4787844302263e148ab82fb1dd225fa089c045115e27ec20c897d05f6455a063c2170086011424481fd093a1bf437083db08860a3445789fb0d06031c20c85791402044c4be428d808a122424e86f91e1e0a347c28a16842f011424481fd093a1bec29784431f56027c20580ed008a17c473283a70c460f6c0c0c3a31285010e022848903fa127437d852f0886100c02182ed1f5623dc04f80c1081617c413c87410c46476c08891e88123088c7ab40439eaa07f40c082f50086455c13b4043911a0114244849d0e0a1a3437e86e107b6110c10b8523018e1a0c02189850af20de41a8839901220f2a0c0c1fd008a1224819804509121274382868d0dfa1a3c1ed88b1030209dc10b8043012d060602284430daa24740c086ec83fb107c14d81fd083e0cc40228489080618fc482903d0d3e23dc48d41fd883e0cc40fe8317008a110c24480e905ee15fc43a891b07ba127c37c8f0f1f0a0a3448e8eab05e20ca22bfc29b083f0cc40228489117e24ac020841f131a40cc35191af142d107e07482f7050a2822198c1fd0afe0114244841f20660f747d68667044e287419882f513f5107e5fe841f115d15fe3b2898d0eca2ff476341fd9496011424481fd20ca3eac50a898a83fb027c0228fa907ba22f2022c04503f913362ce89c083fb13342bf8a1303fa048c08c8927131243e436241fd8bfe249c2bf8a1303fa3d5417c89890d8b29247f0899e83fb28140fe85ff8afe291c1438a0505321b5413b457f94421f8449384cd11ea088c13b8299148d13360038295148d13260b58d5a88df0b942bf8fcc88970f5c227886d1d15104e3bc87771d190dde74a83a5220d02f605e8045147902f61bb8987017a045c49284130c2902f605e8377130e112c7708924889702f41bb89871df6280c2ff8413817a0ddc4c382f10fbe1f744c840bd942202f44928377130e104c0038f552039104e05e8925053e290205ec377130e27fc7d080bd022e019c1698413000e1c842258a2b08de28d41eb84c9099a0c7c656877a899b104c165800689931b3436786e31e62247a237c3771396261a225c377130e27fc52287210826001c75886f90dc60f742258377130e27fc0338fa1213a11bc23184c914861ebc1868a0289930ddc463898688270ddc3b2898686ef2904490837714861c8481e8a03099229742cb8925146a104c003829d04ee06bc8168a2b1d620f7437c810b1272034c2bc8a1100ce188c076891888271c842648597146a290c81e8a03082606bc50882ed0c4603b458a83ea8993290c81e8a0301fa202c16f8007035e23dc47a82991449104e2fe82e51f9a1d2c798872105ca165c20c87251d6228d451f806714560e647e4437785f2248a1afc2050db61b721a7c1cb037e36243088d8e84f71f1c0de81cb1b4d087e0bc821e82c3307c0b08d47038a33fa0b0c1c1039a369a0aec3d907a62aa2055d1cb069e133426484bd015609ec0ae822b0b0e058430684cb0c46294c1dd835f0a36175457b8638869f13240ae834f08b203048b880df08250d3e30680c10dbd09ee0ae80ab0c1a13240608459069e0c8413d86c520350d3e060811084f70c8447c837682bb02ac30684c9018205743be827b069e0c8447c8f72869f1834060815d04f6132422c834f22e2178409280ab08b2132430680c102ba09ec1a791710822374c11291cd0fd60fec51b83f70cda0ea43728007213624dc16590008dcb38cc61e89368157183426380c108b20fec3f5816104fa09ec372904f08821c741af80ab056a06e2055c4cd0996116442883a9082202ac00946e58c1a03041fd845902c209ec13e8a370926125c5a486e504ee1c742998535116a0fdc5d082f50cd91b965a08b2f056a3b6a36fc16104f519e633c8dc91b9e169c6e846798cf216c42d58dd68cf319e46e546dd9c5e16bc2da8e368db716b42db8e308db3071460746d585ea207234fc69f12091b4e36981c7039a32ba369cc830396323a365c7e3127e1f222cac851037245bc2ca91908d8b44ac13d46bf85360a5c4e6464393a23d3411b436f86de094c11e8c4088ab2cac22a86428d7b0a1c35e433f87ca0cfa35ecae511662a7205fc45d017e3bd205ac0b51eed1ace3598f028d770f5c4d746b980aa450a05fc051017d0386215843d01c1024603380908d6f3e2475b8ac68d6702bc06d8e6e846b3cbc82d82348a030e9428046a58be22e62351c44f016a3bbc83840df8d5639a434e80de8d4328247748a4e8d3f24ac807892c8d3b002402e4683842e1a0a032c4c300c91a6639c8f9d0e01031e02180c68d230f5c5594683893a) (ReplayFast.packedGroup 6 0x112087d04b02c101160038337007e409c04880650cda04a408f8045021e0b3400b4129a01600fa08fc337007e409c3a08065103e208c40788170bfa12241f084a30d32019c735811e80cb43e40b18b770c3a066c32e874109b2001c048812903fa01948f38067042e1ef43d687b30f521e942268489059a08e210bc0070122085c6f4881f05161fca094c4d91066204c3da81291bd108a600d895683fb001c00680110e82439430e81fd12ad085e0038091001a0044872883b106e201c3af844d035e106c1f08c810fee3e0434a419b8c3a00fc87c8337204e001c048819b196207f601f849506760ff400d419b807e13642cf842500c9058e60d88488253019c032411f8e822022087c75f0f0a20dc41988270ada391205ec1cd1a1902de08c8a8a816b00fc19c83a72412078c278409183360844107875e80db09ec3e38d7b038a376a034c1252389011600884d90c5627fa00ec5910789001e034806d10ea0114003806d003a03b478180bd1f56027c811872e803b011408b80911119001e0368069003a01144608875016e22340038091835e22fa003c06d116201a443a801d118202dc44680e70c3a011400388af05c2102405e80af046a08a2003c06d003a230417c8007052a22fa036c06900da02d405b892b0122248205bc61d008a045c52f9101021e0c2c05e809f069a08d481f872e816b01b4034801d0fde1fb4381892c812301b400e811905fe1fbc3f68e8480db01b405a82f3000e04a403680b5023e46842bc860b092e01a40228edf016e2414048898b01821bfc1f08219081e16ec2dc8c7b1936157c13b80571cca467453885f1013e1cbc05e40b7823e02d4036812923420c148ad8045035e02da094c0b500da047c8d085790c1601144c68423200e28e208fc06d016a047c50482f302c5047e08f80b500da01a409482f3000d04a602281af01da1ca47d5809f0516246c17e8f0307c23ea405e411f842e25f2048c091008902d6036811f131a085c05a897c8123393475880910179047e094811f03fa01b4022828d14123f9c170884d1d2202f437c8f67015e1fac75889d118723f0c518428d8c3a01140d78235008a08a404f80af1ec602f2114c34d18710856756863a83fb27ec1438a16823f01b408f80b5142d047e036804501ce07f417c800705ae0b2c08f41fd80da0be40039005052a292a094c06d00d224ac143891b016b0be449040918f3e1e841ac898280db00744c7801d00d224b403686fb0a5e1be474887ed0fde011405a80bd091204a40488a330302027c4898a4e8303036c10e4091803a01a4496806d0df23a4402280b5017a122409483dd149e3ea404f80911d5a2b7a094c01d008a032c04780ff14320b2c16b86630b26019c8098a4c822703b43118e65074e060205ac01d00d224b40579161149e024602281af0fc501b600e80451c9a3ac405e91cb146501a630a8069053602d2034c0910526001c17c801d11820074149800714320074022844f00d239340364069803a02447aa898f008a1be474890db05a60a5c13b822300d20ca2036c0bd094a391475883d7149a28cc0368a3a818715e42cd83b5072e365205bc1d71635024630a801d012243e41438a0a812300745278091016e28243308643210632da05bc119016e287c45f84f7008902de02281af0fb502d600e82f3149d0246179801d050a282a034c1af149d007600e80bd016e02bc089892b052e09dc0948007008a113c45f80690122285c20c80b5149601041148a308123007405e80b7015e044c495829704ee04a40038069008a26fc50480c3012104a600e80bd016e02bc08982931255044e4908113008a01a481e801d017a02dc05780c3053621541288875123609dc094866712521064048891c8253244464a41138226030c05b801d017a33142068cbb1d5a321c05788550251044e06185f10c221f247a28cbe816f007405e80b722c2030c61c40b781863eac00e80bd01f603ac73484151f1101a60618069003a02f405b89051ece02bc3f5898d1f5617d414a800710d229ba061c0690186152403480c302460a32061c069003a02f41fd8045093606bc45f87e90186001c095859916fe28e424a8101142e10642288a4b07ba0fd4518410181da188c76640c3808a06bc45f863f062e023a05bc1fd00d302dc0038069003a02f40618a5f0e65030e0348a6b022602de034801d017a297c20940698c2a3d54034806a80db15d419f406b823203a4545803f1d1901a614287ca80871134837401d808a007403480ed0186100c7d5809f0e5e17c4732902f1afe026c821401d803a010c003821500d2030c7704069816e01b40748069018601142218489090a01ac50440b780d2010c0038a65008901b6021800700d20114244846680d3285c0218920803b0114221848909421bec29780c305e217c41bd809f1f56011422184890086001c25086fb0a5e0bc42f88407066a0dec00e86fd0e121be40698f0f1d2240cc77f82df0f9e285c2fe8fcb0c2622c423986190c2e1384281806900da02dc08042f1808a1224021800720660bc414a8a1685e303b40218007008a110c24484a10df2034c0338eff0af218fc24d8e651e8619b42b885d107e60a54350428d842a001a061c0c3022e010c003828d04290b0618081111df90a360228489206601140d780cb142d))) (q (q (ReplayFast.packedGroup 6 0x39ca14bc00d1cad0a3600684da802700340094283840a45e213dc1bd223500460088dce84ef07340c1816b17a909a61348d410382367a134c1cd038a33e212ac18502f2339a126c4c91a4104361268d21021a36ca126c24d038e07346e7424d9a82072c684423b8476373a125c1710496062c6b4424b839606fc6a5423d838a35c211dc1791aa108e6141829914c108d611a83b11a3d08d612882551a79085e032836d000d07f648788bb13bd06b6497874311bd058e5a2823f170104f621984391da104a65b48b79160503360068f3e816f331c64a81c1195102c6058825b048237aa058cc7d04863182022cb391676121a007c0b1008a20e40588045001e0a6c3c1400f808a02c400784d7098a02dc0668a5f0bf103367b3882d1f420b4c0998091100a231c41e8fcd0e8a14bc7628912816f011405887ab001e06bc06680b71ece17cc41640cd89ae04cc262813903f902de0998139035e3d9c41680b70e5d02c614980b109ae04cc2628139052a1eec3ca811714be4792058c00f01620334099813901221dfc40d80af035e30e2066c0b1001e135c09984c5027217e4048880d103617cc7b181af016f092c65a40b1859604a407c813302721dca007c0cd001e46ac0588293052a1e52058c0451062003c0228839050e3f6c3fa400f808a003c05b80cd02c602c404887ab040a201441c85fd133e1e0c22e8693024a01a425783ef105220d41e8882481631ffc0228783050a3d443fa400f816e033409e8163001e08140d687bb012202c43d341ad819a058c09e80b7035a024414982050cca429c3bf80b10f2906b61498163027a033405b8205026e04e410b86930f2a02c40d6877e842f058c09e80b7040a085c09b81390eda02c40d68758842f058c06682170f223b4c1f38788842f135c09984c50272049482181fd987202bc2fc40b185961592007c1fd0236003c01f80b101d2124c0998139042e15ac31788ea842f046c1cf8e9483fb003c08d80e90ffe35fa0d6c0ed058d058e022883d052a21aa09ec0cd008a04dc09c82d3057e04f441e88210c5a0b5c40188970f7d04f609b8139019a0b4c15f8045027a201417182e50fea3d443d5413d826e04e416982bf05be0b7416c87a71ea21fc2066c045019a20c205bc0b7026e04cc09e8065008a20c409b813901ee0b1c40882cb035a18d40b18007041a1d9a0d6c1370266066e42b8006828719ac25640b7826604dc032813d01f203dc05b814282c704cc09c8da91a0209346dc4143826604e4821413d826604dc032813d0c6a239a09ec133027228b2094c1330272040e1b7837c819b0a5442e40b7801e03ec31a80b080cb21440034045808a04cc09c80b706460194128823d1a3102de00381370266214442b8133027202da048c62323e5019609981391a5208fc6f34045808a04dc00381330aea089c4284045826e04e415f800700ca011404881c5038208f440a81330272344c1d380b51a2203343ac4091800e04dc0998139047a33c40e3813d012235b2022c13702720afc40a85e9000e04cc09a804515da07e43c683bf0eb206b405a80cd87c22042022c045026e04e415f8007026604d411187c3027a346c67382691c4a1fc2022c13702720afc00381331afa343c022813d0123088c3e14065800e04dc0998139059e01940488d0f03860a943c380b78c6a23aa05ac12712d902460328007059e04dc09c82bf02660aac3d84065800e0b3c09b8133027235f411f8cf2808b04cc09c9066807f046c82c401d8d563ad48b8400d898600340a48128801b00fc006833716fe007414d8784807f0a5400ec00d066e00fc42f801d020620ea01fc00d066e2dfc3cb803f052620ea01fc2a9001a0cdc5bf8797089e1d0440f861b008a20047aa87bd05ca20645a886f90e96129401f8644808b003419b8b7f050a1e5a01fc3cd0af20f1200ed0fb001900463088dd8801b00fc008800d07da0072006c011001a019401f804510de20fc14f83e70d261e6a022c045002200343a0803f012220ec40385fd133e1e141f38692812300443a0803f0122207c14f83e70d261e02048c0450022024414a886305962832048c03f0ede44cc3a58ee507ce3cb43498750808b003402283130f7900460068741008a019400887bd0f5a1ecc3d487c114ca1ed2008c00d00ca00440068741012220bc403897b10650246006874100ca00fc19b82df0122409c05b8007016a1da440982cd141902d63a08451052a207a048c03f06760ce41e684f1078a41342c881e30cda37040488006802321bc14a883e801b1d040228065007e125419b84d50996130c0069027016a108441583e50a7e04a40a1801102460332008c00d00224394003822314a904a600680110e82439405a8007023f05844288327145102d605a80110e8200fc0038495067613541fe8339074e413408f86590c6218d4243801b01ee455c11d86b6823f130c0a440cd80b6118479c860f0199011603280450e421dbc3b887410eb603f408f8fcd0e8e1c2422385fd007e0cdc813876b02521d8428f896e823f0b6417187570ebd02de431881710b624e44334045927600fc022842107ce18c423540458986132c19b803f204e0194094853f0e82001c19c80451026216c4308841042202dc33688331baa0b647e281e11c4d02de07480b7007d011601f80e9016e) (ReplayFast.packedGroup 6 0xfa0b7c26902dd12ae33584aa8997132c42b44d389a607140e08d2c89a733d40e68d9289a32ed40e08bb2899740bc0364359868e210c1ac434ba2320602176c347138e2af41a585f507360a320bdc5ab02f50a1625f82ec82c700640b14135850a1afa01ac13500690aa618091db05520b0c3008231051904e609c85eb0519132616b8486834b06fc0d2446f88de2f82262cbab038a2e9a261c039002508be07c84b280870c047128043045e0afa252c1b91d3612fc7f144a384922cc4250cb3f03962cd2124c249038e07345ba4249971207245b241c38ce609245c481c31669127e1c7838b00b210ec222449d9d36006a23ac4751b9511ce24e849f08e62f1224fc1c903962f1a24ecbe5179e071c5f84475839a341a239c1cd17bd11c60e38d3088df071c5e4446d838e34ba156c149205e0ab201ac035002511ae17e82850239119e5b58e6088c32dc45b9848688a7188c90a4367950629fc0d7899883fb0d9c0fe44498b52111e14a88868063016c0158030883f06b420f8f290873031c34888e0883f041c79480c687b70b744b1437786ee0f841ee89aa86ef224c1ed889a818f031c55883d911bd031e1f083d511b502e630180b90e8a031c3a3435f813a004a1aac62305890d4e2ac81b8845f08bc00940f181e20c1c82342ff8cf20d7c2d986dc85db131c1cd82f8855b13cc2ef42798a360a3210bc557075505ee27083690a0647fa0b1c4e106e205ea08ec11d12d6058c48482ff129625a4145829d05fa3c1448a4163823a25ac0b190f91295058e2b4811d12d618748c88fdb0b3e15e408389590846221208ec16312d244947aa8909023a25a410b8403129608b424481af11ee40cc4a042178c7e01a44b082790c7e01a410b888484f318fc116806902c5085e31f806904f2085c48442798c7e01a47aa8162842f18fc034800f042e250440c82e50df2165c758895912a60f941aa84570d4e0d1c735838d00560c1210bc00f0c7e188c07683fb00d2032c1f5895907ae0bec08985f70581058e4a5811d852a25a2034c069045a003c091816314ae0474311834d06f6085c17e82ed04f2087436587c90bf213bc8ab815f0b0a27ca10bc217050e26d210bc28715ca3c6c56e416382c6003410b86bd05f9085e03481230daa051a0b1c06902463d3c0348123065a0ccc321822303a6050410b8a2d1a92058c05784f50c6617e41ff83fc80d310e40348107055a045c470808f13490ab60348439055a2a0407686230cda107c5c7863917263b42156c43911c201a40838439158a0ab44d280e91ebe297c1698ab91586122445442ada066122440c8ab90df2472c7588aa880d310e4562849b0d261174156812506da2b0c1e680fd06ee17f455c806907de111c5598aa900e20d4c22480e3150211b47e680b90e8a1d2417e852f0dce454c2f08463237511265618835024a3eac14c80bf13b910e621c845d024a003c2b480c108920374228c0bf028d1126311843909261a4c09280ed000e0b445889202887319b48538017083f041c00382d1059e2a040768e51134a032c7818fef1571105616882cf15010d461688016818f1bc41a880c687733b6c10142ad855a26921b6c22d11c20a5448042ad801a3df2116c107021f049c33490fb12da395424984271102001c42783a7021d06ee1118140820f041c003885907722a6c167822d06da17a44d98ae305ca039c570846f037636b411181410f6106ee0df81bb1be640bc68d422d820e001c1dc8a9b059e0b4c20a80170cc20c945708ae31f9a1d14363841f087206c415682b3045a039c3fe89b28873001c10b8b2f081618c431a83fd0965107e00381491d5a40bc27991190c760044876834f003a1e4a20ac107000e2a6c1678323002d0ee61dc82fd050e2b821dcc1070772088c4fa829915c10ee608382ed0242259c14d8ae0820f2afc14a8ae080870c048a6400d801a29ac20a800d0eca1122006c415134a003433489b2801b10544d28661136e26d4083889b024621a44d880431f5600344cd4043813e12242fe85f31f520ee414c83cd07ba0f5c28e8977135613444d7400d90d226c424480c11136048c3db80d9001a3edc4d5912f07ba0b4c0214415883e231c20a441f883e26dc4ff8865084b4404054862a883f0c5c31f841f0cd901f64ff807d001e10861719100883f10544ff803f00fa003c1714377815e0dda20ac2951369104e16686f4881b254c554829f159d102e124840b037a06ec59a440b96ca07045984409807e084a202cd5517d237bc4af8df0812b442c20281bf012a37f2203c38f07e23f1c90143fd81ee3b421fac6111c1d0fce1fa83f31b9d0fd60de81cb1b3d004600883f5038a1dd473e43f59af218446ba43f3838a35d21f6ce071a3e07246d841818da6330464381c91955003600681808583003416040bf801a02fa1e5c00d0d650b2600682c8878b00348f4421d801a087208ac00d02290eee00688d2876b003442343b1801a18921cbc00d1e410df60068e3886f7003480c4379801a114a1b7c00d07750db6006899086b300341ac433b801a3d4a19cc00d23dd0cde00685bc8663003428b4313801a464a185c00d13d502660068098860b003489042fb801a1cea17cc00d1fd50bde006902a85e7003480442f1801a3e2a171c00d1de90b760068f6a85af003473742a9801a)) (q (ReplayFast.packedGroup 6 0x3fa407d8e8904fd0cbe07a90570ad62b9c19f897105a22e0a134c4db03ae0a1c06085cd01ba07440ea8edb01da04dc2b982a906fa1834197851b057a10dc76840dd83a2074c0eb80dd0b9a3b6c2b980ed050e09a415440dd89b6001c3ff822508aa089c14380c11ba6182c24184eb01ba0b4414c833e81bb13ac241828709b6030400381d303a213c45bf8ea508aa037404f82d10532089c11284f689d70a1c26d80c1044a07446e9860b09d61ffc0ea901308aa089c28e85850a2f145c4bc451d89060a1c26d80c1000e374c30587ff08aa089c168833311c5145e4fc89df115a27dc2cc89f089070a1c26d80c1044a07446e9860b09d61ffc22a8227040a09b424189f913be25e423289f68907136c14380c109d61ffc11281d108aa089c6e9826d0c16120c14a833e89070894113845503a2136c2788b7f09d609b426c86390bb20eac24180fb013e0a5427bc9d9039e3ea44ed44f1850e074c26d84d9138613ec05581b9098e08940e981d109b2270c26d80c1026e415c176869d22fd02ae07682c3055217ac05585f889d7089426d85d50bae0a1c275854501564252275d06d0c71136e113822503f91366311916e89af07547258381870213640e681c117b9134682280f7058513161e788de891f309460b84c512be30821edc137036e0f6a223cce9039a359a1fcce650c76084c18a862103720d92127c3f9088e07346008c351ad638ec1278e2a888f38547018d6312be2fda1fccd431a6a33b44af8bd0858f411c0e982c687a30cb446d439d82c2001a09dc26b03a204ea0e7c227044a276c45183d707ba275c0e789d4870f0e1c04c433f9146276c0478972850f089c112823984720a4414a8281139908e611c89df050e2722199cac1011e269a196cad507ba0e72191ce0f12be37f20bdcc6902f631c2177cd1d02f63492158cd591bf2257c70242478b82296a122c247048a2bf2150cdaf17be36cc4af8d4c850715642a88064844722944ba807113c502e614980b5889202d487c8888816b134443880b5017206bc44340b9888e21ec191844710f602e443c82ef03ff0cb401483288173047405a844710f613444388887089a0ac411180b9066607fc150887f050621f2158c4d110e20ac443942a189a246e44384283938e18d419f41ff816a113408e84d110e20b943cc8fcc81730b947e6874b1e621134247872122ae0fe424486c105ea0f341ea8877017221fa05ac44710f6220c33480b50542221c43e81ff07ce047443f828307a113563368b2716522202269c2d1173513463a7844700d621ea261c02b0025111622282d688d323b41e788f288a729ac44e4391a05e3ab41c843c789ba14140d243b9877216cc2db8b9687732db42d88b748713155c1c4439188fa18ea1c4c1330802109c0a0814909e64554009435d85de0b12193cb43168a121a191c667228909de5a181c716f909a63068a510a35085e8178216830703d44ab417782ee18d40c142518c623b420c1c029000e102c5978177030609361178328830712cc47583fd0bda23e20bcc02912ae001a0bbc02900c905ae6438cc3003e32ea0a3cb1f161207345884105801e087202ec38d03460e2a014c223028219a4113810502d60bf40a383231d4a00a4193822300ba09342c2813705f645dc2a381110bf606e402988f682d7001c1938177028e089c111805d0cd20414126816b064608142f381cd1912099c63f417784460c9c0a082688053089c111805d0cd2041412683cd028e0c8c1938007190205ac0bb81790306392c10183a30051060e1c484d10306134a126c4eb020d041619382230282001c082826914510416003832700ba088c0a0824d0cc219a40a381d703aa094413b810504d205aa082c3cd1266041213bc3d907aa15ec47f425183aa075c003832700ba088c0a0824d028e0c8c6718b25164618d41dc80ed08a509362d38c8103ae330c0e68c9082f3088c75b41779d6e16120b5cc9d02f205dc0b590d9191d02061ae8081078d08d66518cbd0382322a02ec05d0c6a088c75b83a7046901760dd805c830b111402c4177993a05dc5de4179993a05e466e405d89aa19a40ea81d7028e088c1138327000e0614126825100ba0f8c21742559a6e0734716425186c610bc8ba8255191e0944660425584aa32446018c7f191a42f4855865684ab073465f8c971986301c2d289b8849b13540ea83270cd2075c0a38227000e2c2c126827704aa10bc1d2839107c510be6458cd7039a32f213bc14709aa04dc0ea837d000e0c9c1118185161609340eb822705ae0bcc13b8ed7085745bc243437d886a10c420084c284ef04dc1d08469073e026c5dd838f002609541be86970c910956215842f007109360ea8137028e088c11383270a8e45dc0dc8fab049a3b5c1d08469073e026c0098ec920d64422126c435080244240094185828e088c113832704ee061412a824d22ea29ea0c2c327044e088c0a38277000e06142c29175191506160e6818502d6461c8ba8d6684ef09dc003405380a6087213bc38904ee134e63f817717650d962698364863b305418e81cd09ad09ae13584db038a073467b44db9b36070469c44d5864e135226ccbc3038a2f3a26bc6d9182913565148006803f007c0c2817a84d318d43e44147864607441aa8223064e051a04ccda31c2e07046a2403f8132) (ReplayFast.packedGroup 6 0x3dc318866b1e6a3e6a03cc181205e01e20bdc17b161901e601780779d5a3992002c077000a01e2082c0510209092e49a8e9a8477092c11d424983960714626422f849208ba134c1bd17b9093e62981bd18b509366da8e0f0b5a385a008c01104920d3c13d83f4845f39f41178dd8849339f40e581bd1b49025604a8e18845f07146bc417982f200a41178328848733746688bbd12be3272117c00716c22bd4721818082f72c7c0e58b10824316c42db8db4815b05ec07c8121005202b20bdc029000e048431a8180824305dc090809b096504860bd82370242090c1178d7e848705ec1fd8177046e0ea479a842904833b6c15e8ed0824305ec0bb8b610052048211bc2bb1db505ee014806502f60ad4126417b8052019400384a316823a6c0dc916f099e08dc17a801b065102c60bd80b0814f2a940538946845b12541de422b88620ffc13c42278872031c08342038caa07e20bdc17b037e1fe20fec3f108ae0bb41a38531188907661fd8b7a839f0a4c22441358fa20f6a056c5eb1d1203ec0038ead0c6a2d042518065044a0af47669203027604d400783bb09de043405681271a0a0da40e790f9057a0ad431a81d92342196c17f842d08760bf41c582811551076615a8ead0bd6003c0f781e90c9a03bc0d3865f02560dec13e8238839f3a2490183eb039e076408c822d0406032c35d41d98cda0074253840d093e3c9423540ad8bd63a240038ead0c6a003c5a084a301f601941128135077613bc15e920307d60ad42ef858f03de07a40778455034e02b4485833f052a145a09ac5eb1d12001c31a8ead09462d0403280fb044a0af4901813b001e12f42fc85dd0d4e04d42c38eeb0bbe14cc0fe41358bd6128c7448065057a0fac15a81b7076e0c4c76a800900b60c2c09a41cf85fe0ee41f58e74824f08140ec80651682089411381270232073c083820301963b5c1cf83990d7604ea101c2031201073e10281d900ca2d04112822701ea405c10281d91682073c09d839f1dad073e10281d9168216dc0e7810d0a1a43e473a4227840a07640328b41044a03d4113822b0c52480c1f5813b0482041c10780c6848308140ec822701ea2d040328225045618a4901813b07d60c24681831b087108ae102822700ca19b45ae422781f203d424d8f17015605b408e836d041a160a112ce9b22de006a101c1270232041c0d7889a839f16d42d781ce83b703d4161849c83b3092425041cf9c2e071c6a2417b82f6096c1208daa82f731741218c56824b13d431a83b105ba194a06cc1eb03de253a017c02b005e07e41a98200817f00cc115401d88ba0494007801d095e08ac00780d9024a02fa00ec0d9003a429c31a80f70c5e117409284af0d26124c003920304923ab405f820b166105b6108820f01b9007606c812502da05ec732801c82f740bc3e4416d81b20494475902f1cca114206cc12508ba124c07d91131f6e111406c415f826604dc032415d997233340e68c8882770fb423a81cb038e34e206fc15d15660f7c55140dd81ba1c8402988df11ca1d7447185a9089a037c52f8f03015e0f2c7b3889101da03ac46c85f1119e0ce45ab8525114503fe31d8637072e19b206ec5a900a6237c72686fb0a5e110c24480dd119e03b46248a6b1122238c079c1af1e12244a072c0df11c5014e22a805281b70fec1f48399212e162417c40538b52312447088e311ca1d7406f80e511be19b4535821d00a63eac06d90ef0afa1a9446c405391ca238c47080e511be037c3ae809f015e1c847d480530359039606f8693079a11748e28f9711b6039446c40df822e049444881af11bd037647288df206612144488a6b1189033618380cc81670a6c05a40ab8cbe422a019c225028200ca04cc30922b500e604c8387038a073467e4033844e089411c80b301ba174400380390bb217542e584db08aa089c11282050ffe00cc0ef8301061e0c7451482d30182003c0b7826b01f212cc31780ab01ae040c2f5827101be0d642fc84fb01e62adc13682ef04ae05ea079c2cf05a20d9a055c0f502de070c135838106e60224055855d11d223b426988ee8157117c1c78393086e3b32019c4db0ffe02cc01c80dd0ba2001c2ea816f0386176413585cb08aa089c11283650406392c26b837306aa02ac514865d01e6117c7788393087600ca079c55d05a22a3c0b6897481c3159c44f857c8167136c003803901ba17642e8800f0182076c0ec815f0ffe0d9418e85d502de070c13582252026087400982e301e6038489680ff1de602cc240836081ff136c3ff8455044e03fc1488299066615f207fc0dd0ba2001c01c85d904d6115411281cf13a60a544ce40e1870239c41b9818f044503762ba839d007309a401c85d516b902ae5738970807309a406e81d103aa075c00385a30072176c1d2824e8073115414384db200a1ffc13480dd03a207540e98007044e08942ec84d90c7609fc05584fb071e00e407082d102da04ec1c288a512ea279480980fe82770ac45dd40e1807203742ec800708aa136c14384d904d218ec0e981d1044a089c3ff900504fe02ac27d838f03aa038409d833e81c3089c2ae9013065a13141e8403981ba136c0ea82870182074409b8455044a089c00381d30ffe401426c82690c7609fc7d582e301c200e213fc4d91d3606e4267832f04fe02bc82b427f8182)))) (q (q (q (ReplayFast.packedGroup 6 0x3a408e92030896192c5624027804e004600a80051b6a057c0018e1717122e2c703808b011a309c5f88cc103ee37cc008801d01ea046c7f991510aaa42a422d81ef0b3a0f041e185910b3e01940d08e0f0716048427f833b01c500460028db50022084400340118006385c0028db51c0e022c61381f7000a36d47038cc11c36022c61380150006385c5c48b8b1be60c6c01585c31c1e062c2c8832d03de07d41b180651aba099c282806f029e1ac437b852d1d5a0042015c2270782006c325866c802b00146da80031c2e001c108801503de019466081190056381c0468bf121520f0410b402b8006385c1df80bb0232386c85485c917e20a3c08e4015800a36d400380bb0006385c5c48b8b184e021c0458bf11982381c07a92031c3612042e483251dae049c1128202800b079405f82b7033e00145f880151aba000c70b81e3184e0c8c04483a51c0d008e75d8186800b000c70b80051c36008c70380031c2e075c6c580151aba2e2405f81e103c6059c0ce81a31be6309c6918e0f04ce009403184e30a0a054c35786b10d121bdc01583d907c20f7c03d852b01fa0fd470c802d009a084c8ed803a809b167c0558a68805b389413a8ea50bd600ec4a291cd214a13ec21e802d0716016a01dc66d06aa18bc30283eb06ea0b5a015ce0f09c6362c0318d5d004a37cc13380031c2e26e465082fd06d20f4c1fa8e2504ea37f403d8e1901fa13ec2f5894506aa038a011c03b198200546ae82050006385c1e681e30952025c61380bf21ae1a2c346819d1c1e1bfc3968d230b7226e48488106802b000c0ee8e16800b172c70d4003856e000c00280150045001600182b7000a00560c88220800b00540028db4802b000c03582b70af205fc2ef400580d6381c2d7800305760adc4558193032a05545f8804d1c1d000e0358e070576357400a8db50b5e008c0158bf10976265c001806b1c0e357400a8db50b5e008c15d802b17e212ec18b82b70af207ac6c58a850c7e0ab41b6849b198201a40a2400380562fc46ae8015004601ac7038db50b5e0aec613858d0b02153c00180051b1500ae6ae80151b6a0adc86c8e0f00560b74613402b805615e403582b721b2177c0118e071b6a16bc02788e1063637cc6608109010a0e6410b40239b6a001c0358e07056e15e4045808d041a309c5f88cc10056436402785df083e1a4c08d84ed1fe5005611082b7002a02a45f8806b1c0e067c7278162802b02a45f8806b1c0e0aec0448c27198203e40ea8c6f1b160054068802281530b0c15b406b856e0b3c0548d5d032a383c0358bf1057a36d415d83a51bfa1f542708371043502a60358bf1056e0e947a2832280d70af46da82b701524364707806b184e02ec32a82dd1ab902ee09181791c3501ae2bc82b70152013e099804f1e5201ac854404f809e3fcc091810481530adc09982bd05be052c26181f11fe602ec2bc8273034209340b2802b17122e2c16b80a9043a480c88080d7215208b40fd83e90ca201a20f8c2bd0af20adc13981a1049a383c0b28d5d05760d8c1c181f084e705946ae814b00560af415d8579009e235c1b183831c1e09340f8cdfd09c200020b2c2b702660af416f814b098600ac6da82bb17122e2c0c986552256117c05d837f02ca11040f882731be60afc152831b139d052e15e82df056e052c3fd8d5c85bf0adc15e8db521b2383c28182cf0326357416e8c2705be386426f870d0ce225444e242df9d5a0ada16ec2b70e621ac437b84df1f450b3e0a082b68587067411042bd85760adc110819d033e06445f88e0f1aba029486586b10dee0af46fe84e106e214ac1fa8fa2857b155c15b42bb82ce08846da818b1c1e3a9c15b404780360af41124027879a440a011d0cb0d5e1a042a780230096011c1e983df004d0ae626c801a800b36d4613828f1c0e16bc1d780870042001215bcd23198203e412b8c6e851f330407c84b4844302fc0f2c0291c35013617e8373009a0a2c147867f04410136026852d051223c209cc4ef0271058e70781630aae37f2002c0470cf61a0433886850e0e1b0c85e8005097208846ae82df03ca37ca158c6c905d50a66133850510950a1e09b86290cbe18dc05584f506f109b63198ead074603e4136427f965e102c1fe414381ee03e40a1427d896203d4255427b886e142476441c19a7e38340e08d9c84f3139c60e42719d5a3d147098cbf01f2096c63641b7806606020bdc033152105ae112818082d30cb4072415d9c12073469d414798d2312c4af8c6c821f316c62c81cd187d01e6087801c805f36fc5e5401f803e03ec0768179005e074c76d834a805f03ec076813705e600bc05f819d0fc5007e0bc8079017e075c0ce81a3028e437c1d483a702d22c8c58e8b171612007c58c414782f203dc03c81d3017e068c0ce81d702f6057401984d9028e2c2c9018ecd085e107c18c816b197d065e74d842a82f703dc2498f9702f63a6c8b7856b239105ee7cb805b005a01e40bc80f703a602fc0d1819d032e075c0bd84d91f2e124c9018e95239105ee0db8137084e10cc23e84ad1ba608ac268850080f301e41388b0f03023ab403c827101ee05ec7ff82b7085509c61d18edb057240bc136caf322da2c2458681c7162101e607b813700f2004c200809b049609b48238eda84db2c3c26c916c80f301e431a83a30752) (ReplayFast.packedGroup 6 0x2dc04c88250c3a0cc45548aab089a106c52c9191237e15e42118094816f005400e894705362aaa050c0a1052a26b405b80bb852a2b3a05bc099052a23b410c846505a2001a050c729014101fe03f8420815b3ab40c040a98c4615d44e180071d5a06da050c295013b0264568809d135a23b42cc809501421be406986471ed2019c2bc8a67234a0a444f440a181da211472683371595027604e80a081470f5c04a40a1802a3a0204ec3030502299a04cc015154e0a54566409381d2178c28580670e562a24468893d0432024a04bc42513fd025600a8aa3052a2b22045c43509460754246408581d20452041c2d706bd0206168846480eb005411c405386b61332027c0d1195603e462c40298146316200ac053002a02b403a8178802b00a4847805300222d840ff8053009e03e476d813707520e8c19080f50c463d0c82385770cd617ac00a841114ed013e003832b16c2215a012c081004a013c6944025804a45aa040cdbb004a376a03dcc13039a30ba03ac0f9020501ce09683f3031e00aa037c0011c2a169470e40539e7600a2027c1c9000100a6014884f002206ec01480070996213c014c0070052013c0bb8edb007d013e0bc8029000e40bc07c81491d5a12fc0dc822f0087096c013403f80ca128c5a0816a804f009c0008c51037e3162015c02b04d22f92015c1c503962f5a013c249049d00960e580bc802b0bc414b86388023009400780070022005431c8f0b074e0e8c0e0802704fa1424009808106a2089a00ac0070022188c30f81610c661e3a008c007002218d431884b311d6009413f90df07fa10d4219874d00863a82008c0110c7639940154011800e019401280bf002205bc0d1838103321754027826b002a18bc277866d00ca02fc00e84910072022418e81df03c60b1472f80a1018900e60e780dc802301940198065009e009400a800f000e004401c8083116e07841ca403984d6019401f85ab0b6200e400081e105a21504063403f80d2014c01f866c80a70c34235401180ca001c012804f04d600540088e8300a601a400a8065000e0094741804f04d6047403780e306ca077c0f0831d00720ebc1498ab280df188c162830108d5014e03285ab0b6200e400081e105a20d9406e83d906aa04fa008c065000e0094027826b03860054029849507320204037805b07020dcc76b8011081a0d942d580e1007202240f1831c80df01a42d8800105a200740d6405380a601a42d8800105a201ae06f80dc80a7014c0958a2880a70edc14980df00a5013e003806b009e12a41d38a2880d715d42ec8064809f009400a866c809b0d6c0ac403b8c463b5c1628431209900b61d383a304f90096003811f004a188c319802b8c3e1e3a012c02500ca00a431c4025800e0e8c0128177004f11ec59e8326804b0d742bb83a30a1200940148637004e07648b640279cd200a451640258746001c2058228802b00542f48025000e198419080b6804b0054330819a802b001c00a80650816125c30e81831da100560038015001e28a42b781250f91005600a861d013203e4012863b13a2040a012c00f0ade049425940158c3a47dc24b800f000e02fc18791e7237e3f6c7ec9191214a166c064812b145218d414b83a707fe08d41fe822705a2331461d8263190d004633683e703be0784499400d846e0902002c277171d000e24b818d0cb5000600180010156386c334801d0172014a001c0051c3605e41928df30232000405d80b5005236d400383170006019407c8c6f01a22fc486c86551c1e08ec6ae81f9053216dc7f98e0707ca42a2001c001000a386c0bc83251be602ec05a80291b6a0c5c0018e170ab207bc0f48c271aba05c413390bb0d5a1b24008800d05d20a8c0dc4011853623f2006c0051c3605e45c48b8b01960892002ccc1000200440028891022e16a2002c0051b6a001c70d80031c2e0034325858f0c763ab4093400d802200040068899022e02d414f88fc801b001c0028db5041e081c008815f1c3600040018e1717122e2c14980b5001a17242e185911c0e045c4458895079e224c22f80570d7243fc1c782e30e7e0b5c8cf8101013a155c4e883f88023000c70b8e1b01fa04ac0088df30c9e001c0028db502da01a42e18e0f000203740fb81f303da309c6ae8d8b00c600541328731062a1aa435882a30d6a1bdc0da84b70516087a00ac0031c2e00446f981f7184e07b46c58063000e00146da80011c36193c06e81f31aba0094103814d0d5e1a2403a83ad01fa03e4637812b0b92170c7038e0f0a322fc400a88c901960c5200ac0031c2e162c0f680f900ca000400a90fd16fe3ab404a8720802b035c0018e1717122e2c06a826f0c0e37840d990f6802303f409580051b6a000418d80e4800b00040018e17017e07846f981d7002203f409580fd002a009c00290a522b6230a013c5c701b9005617082e705b6233c04c88e48023000c70b81e3184e075c6c5806303ba357401280bf02ce000403986870cea2bea002c35501c10006003802d000a36d40158c27010e2fc400a80031c2e00440138e1b0b92082c0c98d5d042208241578e0f074a37f4270800106c61f94336402d800a00440018e1717122e2c0328283073e3b5c0dc402b8006385c01380111c3617241df8067002a00146da8b891716001c108820d020e2acc21189a5001a)) (q (ReplayFast.packedGroup 6 0x13742b18714819f019c02f800681832f7c5e98bef078e2f6205ac4a714f902ce04c861d0c7502b625484a71d4e029c54881011dba151c7c985110a1e02b2057c43107520e2a056c0d50309028668f825718d5026e1b88dae812f36c46d983691b5d02465f98dff06e23842040cbd31aae0dc46ad407f9b5e08f46e34067871e141c00540398a660a3200ec00700ce03b400e80fb0c4600e403f8081058e026c822830106aa0dbc0eb91a101a6124c03c8f9b1d1e480c74a408180ce03b401c801d01f609b4056407f803a00e4756807f0c6a06da03fcf0d00cd00e60338e650aea019c7328f43003a03b407d8623012202dc1fe843307fe00e404c8577140d00e6033801d01da03ec73286231e8602dc1fe83fb080201e46bf401d8072019c048807f003a020406d407f80fe045c059407f81460a54070406780ce02d403f80a101c101fe0578067016a025c03f861d01a23de40604097801e187404b80c181720d3400840b99db606e482b863a80ff01fc00380af0282029c0088edb0b2901fe03f803880cf00e4067829f01ad0076033801c815f036c050c2950071025e0578459203e0bca040c079053e02d203fc29d05162282033c067061e034201cc0a10072019e03c80b88073001c03389010eda028401c87a30662020446a80ed0c4601fc46683011d5e08c407980b501820b04088853911ba037203fc0a100fe0a2405a407f810223543b6806712020cc448188fd1ca222747b486f91c9a01fa040c76d00ce240405083311206020446682891f0a02d43a580971dca3cdc44e40818eda019c4808331120623f407980b514d622744bd807f8e42017c5bf403980ce2404050803911aa01fc16c82d512064014466407f91fa028404080b5089e01fc03389010eda145418f84890d9e1c8479881fd00be409c2348fb28073020403389010e5200e2040c081119a0a04050408180fe020446a845300ce24040508413200a240a040c067120223f405087290606240c232889c80ff0b44050406781fa001c47e85a300fe1c1436880670142083c7e880a105a63e8444e82db119a429414888ac80ff0d1472680fe80cf240c47e89010eda028407980b500ce23cc03f889d0102001a033c105113a27fc52f80670fb21c82082c57b07aa028477f810b01ff1c848e5800a81fb02d4079c2930141039e22d838a802b00540b4406b802a01aa01cc0150071039600a841481c700548f140e1802a039206fc01501bd037600a80fe81b7005406e40d9802a091a06bc0150b51034e00a84d481a3005462440cd802a0cfa065c015080d032600a8408818f005411340c5802a107a061c015041502fe00a8490817b005489840bb802a171205bc01519b102a600a8834814f005405f40a3802a04aa050c01511c5027e00a8ab2813b00544a44099802a19b204ac0151349024e00a8ac2811f199431c405f875200cc2ab805f01da00fa02fc55700be0ea401984d900c9017e00a83a907420e94335805f086210041fd807d0946070c09b817b017e004c33b80551ed901f61fd83891d51017e1d483a1090e155c0198b40803b2124055865f09ea0ec2005c01d0016017c05d401d801e0cc400e405f80160a04005805f052a299a02fc05f003b00740478ad080bf002c04e8fdb00be01f404f805f0c3a02544d6809311d9025630e805f001602642d1844d012a224c1bb8219067a1bfc20785a3214a464473d8f2a812b187402f80990b4606bc85291bf0a8e088c04a83f70a420f5466a409f920e187443e809380e246fc04a407d80be01f443e809911da024c4498e4d035e3de4390409391da026437d852f0df23a4400588930cc606bc4688f7901da03cc390407d81320f8403e86e90e0a0cf481a841708c60ecc39b809480fb02641f0800b0432469a02fc50b00ce178c07484970132168c02f809f012a0fdc03e887d1f661be43718093170a030c8d440938a1603a4395809311a101f600582190b46017c1fb809f0a160c4430e91e700fa36f2049c2cb001501f600582190b46017c1fb809f0a16182c8d480d903c635cc6d882a70125007600a807d003a026203ec00b00fa027606785be80fb002c14a8955013a002c24d82950c7e01a403e80a9000d01f603e800b052a26b204ec5a300160a54050809d05962a3204ec015013a126c31f91ec8103083c04040a18016028c050809d001e0332051c0150039027e04c88530ec6025204ec00b052a005400580a7000e002c04e8acf041e027c4d6841301422a3204ec00b01322114003863f013a2a3416c82cd015226b424c80e9022e23b44aa820d121a113c28a86cf09123cc45658fb301b6028a054c00b0c7e027454682cd05b2039c209841d0d8e0acc2ba81bf0001007600e85bf0015029e00e85be813f002c08b85be811f0a54005c015011e2a94555800b14be3592047c015155602dc04c8e4d0df614bc48980150806002c04f9101014d002e04780a90e52005405b8099125e02a424b808f01da268441280cb02263eac2f8809f0e5e2a941fd83050bee17d4142800b140d02a600a808f134202dc04c80a901961352054c015011e02dc2ae80a8811f005446c89a1016e02644128a79017a2ab420c903305ca2aa42448597154a02541fd90970aea023c1cc83e9204e12541da863b0a12155c8b69146817b005453c88d91342) (ReplayFast.packedGroup 6 0x40bc00580110062012c2ab8023000100ee1d383a50022029c1c8819f033a064402784970c3a480c07a803a809f00cc02780a7033a06440cf8099095200ea027c63d1d5a0582025cd991c5a0714702403b9902090a018c04f08aa124c025800b003a0f7c1e6807900ba0e64018800100be00ec072405f83ae07541e4405d8096002c00e83df009e115403c811d07a62b5c14f809e809f012c005801d07be0f74019810680970f340538049002204dc0eb84d90096013c02e838f00aa0b5c02f80e7071610a42168ed1032e00cc5ae89630131017e1e680490022029c025805d071e015c21e843b1ba602fa02ec0a7009e012400884d903ae04dc0d1853b0a6a0d040e9865b00ba0e3413d8ec907363a6c125823305190176214845b01c62204427404f884e10c402e404b879a01240088137014e0ea402584010116004a025c3cd0092004402f83a916ba0e841a384d9016e3b5c05c40498aae029c0ce819f071d011e05d809c80830dc41b5810d0ba604ea01ec0a3030100de09d847306d6002c1c785351f2500d668281cb1a0a071c699402f86e201fc0de81cb1b2d008e5ed81c5004500a61c7800b04aa008c0e6802e8047122c714402182ba38c200cc3690015005e6e183711b91000e32d8098800300a400b8023008e13f401a80290032000c57f8067008e13f432083ef00160004020803700f23e62000c003003200a457f80a70322005c000804704e213f40108167003a020401e837114ea18447004047829200a2010c01700420064014800315fe019c053819102ce02440374041802e000401080190052000c57f80a70322059c5f58bf317de2fd45d784e5014a169430884e923fa149a01bc0170002008400c802900062bfc053819102ce2fac5f98bd317de2fd45f3833509ca02942a585a5025e184429440178032000c0148aff002d0086001801900522bfc03383a70032000c0148aff03c2078c0eb80a70322059c000848f00422fac5ec8bd317de0cd427281310a9a018c28290b30d521ad436b86f3036a179415186271d5a45c45fa84e9175d008601481490032075c014800315fe029c0c881e30002123c543802103c2101426084fd04e2011c01b8040808f36144af8d4a806f018c01b4041805200640018aff014e09c40c881670d5219f438a80811cee03e462540378002153413886b50dae06d415182ab006e38046ef917104b6051a01bc95f0686354c8b881888053006401481d7002100a6014801903a20042014c0190052004409b8037178e095c12c823f175e2fd45f384ef208a1aac07b82fb058100de00c80110006029c0cc81d5006e011c59b8b35190e03e40208102808f029c0cc81d5006e011c5898b110fc61f2411f8cb30d560e7c4ca4047814e06640ea803701f2040c12b8b07160a01061cf8046806f007402480f9014202246088c29184205d460b40298356029a00bc3a700cd000e1d4801900660e841d28557006e005c00580290006003c249804103a207541be801a808300741c0826b00820f7c0674017802e00a626c8028802f005c01bc019074a007401b81d5176e012665e8089180d00de1d48a86802f0e842ab8037003200cc001c0170022075c0e98003013100de2ab83a50742006405383a909263fd401b801b0802070c0458137002500de1d28019002e0d240538ff5001e00dc29a82f0806f129c76782f0806b02cc00b40298aae0042011c0330033008c00e8017003200dc01a8b6716ca00a4655403780322bbc5788029176d00d6046817d170e2e14014c0f504a1008e1d38019803a0124011807d005200dc06080188053035c054802300fa03440bf80d30136002c024803507de03ac06580168033035c6b7827900c62f7c010801d006e04c406980a901a205fc07c802900e6035c5ef802101a636bc00c80a901a205fc04d804f009500a65ef8daf00320cd46d9867b0cfa19bc36b80290685034e2ab80a880fb02a400e8b6500fa034a011c0a9003a2d9c7a285570045035e0548049003a0e94069cf45004503460548049003a0e947a28023054102a602480651682128c1cf80a88093007402480d301a2128c5a0847300ca00fc04681ef1a0236dc0f38d4d02ea04046d740d588ee085a069c13b01a3155c7a280668153136400d81808127136431d4087841a0844049402381520824033808715de2bc45fb80230b9e00040df8bd903ce00dc060c0f509b2480a043c20900ce021c00b80230b9e00040df80c107e2079c068800a81833084612837107e2002a054c067041a084400b80c301820e7c1d380a9016e02cc317850900263ab40d440c180ce12a406083ef0015033e03c811c8123024401180cf03ae001c1d380d301a9033e1d38001019e09c206ac3a70429034e3178a87095202ca067c5570b4a2fcc6af895f1bfd0246003801d04220e941504023819e173c2ec80910046001c1cf8b41007e128c311801a804706046438c97176e008c65f4091819e02441d283f1001603065db8cbf06e232ea048c0cf0bb20e941f8800b0122026e5ef809b1b65024606785c9074a0fc4005809101020e7c2e785a30182034c5778af105722f62069c0010a9605cc354870b04e213742b040d19b120dc46c240c1819e0e941f8800b0102172404880a50b9e00042ec85a3036206fc0d280c101a213946fd40d18a96))) (q (q (ReplayFast.packedGroup 5 0x34005918b00a63b5c0a1800f07be01ac1e9820d02522b4a007cb6d038e2ce2006c02507520e9c0108011001e008c31a8631000a124c7fa80b5068210c41ab800d0bde0f12012c0230042000c548862f000a005c00086d30926019425180790002129c25480f5044a3b3401a8037002613bc15480be8047008400180250042000c32c80050c4600b2002c0210006008c42b884f004a00145a681508047008400b8023004e18d42b7800f002215dc1d18099092e182409a82370675009e01180210006128c0328b41004e156c76b40278042000c5a084a3004639943118017004e3b5c0768ecd073e004a013c0990c120c2409c8a2680470084001803f00423b6c0084021803e40bc7568003045e0004130802701f2255a00fc4d90699005e0018575002e006e31c86210c4606e403640178036007c88c801b000615d4000802b002e085200fc01b0aea01da00dc57500062a442518b410c5e00fc0768ecd000615d433280ed08e6000401a804100162d0425183f1019647ec29e8537055201d200bc00302be187c310801b07e612042ab8abd005e002a009c38f0016000400b8013003e0dac5f181c71799007e2388dc4802f0e3c0058001003e00841b9846d002d00862378000803f0da41b88bba803713cc01c8ea6802734dc0e38dc88007008c09b81d709b2029c010839f074e2d742ec81d103a6075405b85090036004c218837d0006055c254801e8037008c01083a716ba07541cf84d903a607442ec8093074a029c0eb813700623b5c00d84c922da06e4263800300f202ac1f7801f1cb210fc0ad80c90e4e2ee464c895f1991000e1f18055087e000a010c02309b200c40108b5d109e03b45cf8ba11da1008601181d503a6074405384d903ae04dc01880210aa615dc1d18edb0c6a03b4757813d205e0114014800d0456068c1be4029973a097c5c340218046024c7568023006602dc04981d3026e075404281d712660744053801d09b200c401081a309de00041be844700f610bc07a80f9044a076c025828506260c6413380d88043008c01980b70126074c09b81d5010a029c26c80310076012401083a1028600a47cb8fab1d2a1292014c13709b2142400980f5003615ac04586768043075c01081d51266074c0e880a702ce00741d58e9b054600a400f80f90142111c03d90bd0d5a1b24025831904ce0ba40388046809731dc12e8d2a805300a40004049814610ba01dc03303a601e40eb8021014e04dc05b809903a2075431f865b086610ec0ab821d05c6089415180a10076388c0e68d2a8077029c0b3844700f642f4356831904ce0ac2011c0a7007600440cf819d0092) (ReplayFast.packedGroup 4 0x3c00084d9000a000c2518093030203d41f590a901f200f40478287220e29dc2d09189017d0036007800109b200140018013094600340c080f524063b3411280f9002e00f402c8061011e129c05684f8802f00140018079002e003400e820d0412030c32e80cc802f043c12b82531a01004e00f800e8023001423c8214801f00340028003001e18bc00880b101f22952008c003000a0034007862f045e187c032807722e2010a007c00500060854032400d8006006c002c0010006003409b8edb0aa615d42bb83a301da001486c800f00220cec76b85130a1a1a6c5b28201056a2c345b180f9048900461d38493092a2d9c5b782d1018d003e000800521b2003476d83a3074e15dc2ba8553026e0074001820d001e124c85b80c51695003e00e8211041a03b419d8609010e01a405e40058002003476d80ed09b204f41d1866b07520e9c2bb85750aa604dc00e8003000a083410880c3001e0cec76b8509009a02bc34d82c901be027c04a807115f1003e21b849501aa0e2c06f8b4a800b003476d80ed0746136433583a9074e000c2338461000a40bc76b843716960e2c00c4005815e0014005400da05e0042002c47f08fa2da45b6836908c1000601180250c6a18c4002865f0926008400b8001003a000c00883a707520e8c76d80130fce)) (q (ReplayFast.packedGroup 2 0x445a04001801e13640008003000a057c00984a3001603a41f58285032e0b2407883071ca2002411980ef1542016c0f382f7034d002e00280030026128c0078001012613640af801d030203e407a822524063b341f582850276003400b837b00f21774028805714ee020c0058015027208341688096802f) (ReplayFast.packedGroup 0 0x1c00080050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26286 : (runProg 6 (evenMask 217) (s26286,get4 s26286 0) p26286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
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
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h70 h78 h87 h90 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4504 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1199 87),(R Z5447 u86 86),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6880 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3015 43),(R Z7780 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4745 u72 72),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5713,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u109 Z2325 109),(R Z7294 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨(R Z747 u16 16),(R (R Z4898 u72 72) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1609 87),Z6182,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2574,(R Z7425 u94 94),Z2574,Z2574⟩,Z3762⟩,⟨⟨Z1002,(R Z5212 u86 86),Z1002,Z1002⟩,⟨Z1873,(R Z6532 u64 64),Z1873,Z1873⟩,⟨(R Z2811 u23 23),Z7586,(R Z2811 u23 23),(R Z2811 u23 23)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4550,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1226 u23 23),(R Z5468 u86 86),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2223 43),(R Z7138 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7803,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4787 u72 72),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u28 Z1433 28),(R Z5751 u124 124),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7323 u16 16) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3491⟩,⟨⟨Z813,(R Z4957 u86 86),Z813,Z813⟩,⟨Z1659,(R Z6280 u16 16),Z1659,Z1659⟩,⟨Z2646,(R Z7456 u94 94),Z2646,Z2646⟩,Z3818⟩,⟨⟨Z1031,Z5268,Z1031,Z1031⟩,⟨(R u102 (R u70 Z1976 70) 102),(R Z6672 u64 64),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨Z2834,Z7625,Z2834,Z2834⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨Z159,Z4604,Z159,Z159⟩,⟨(R u28 (R u26 Z1310 26) 28),(R (R Z5496 u86 86) u124 124),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u107 Z2241 107),Z7191,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R Z4812 u72 72) u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1514 u94 94),(R Z5780 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2508 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3547⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z5008,(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R Z1754 u38 38),Z6336,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2676 u124 124),Z7479,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3880⟩,⟨⟨Z1100,(R Z5321 u86 86),Z1100,Z1100⟩,⟨Z2038,(R (R Z6778 u16 16) u64 64),Z2038,Z2038⟩,⟨Z2870,(R Z7666 u64 64),Z2870,Z2870⟩,Z4252⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4708,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R u26 Z1326 26),(R Z5669 u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2294 u124 124),Z7244,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z616 u92 92),(R Z4864 u72 72),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1584,(R Z5863 u124 124),Z1584,Z1584⟩,⟨(R u49 Z2525 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3654⟩,⟨⟨(R u87 Z980 87),Z5043,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1833,(R Z6448 u64 64),Z1833,Z1833⟩,⟨(R (R Z2755 u38 38) u62 62),(R Z7537 u94 94),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩,(R Z4016 u72 72)⟩,⟨⟨(R u87 Z1183 87),Z5381,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2069,Z6822,Z2069,Z2069⟩,⟨Z2890,(R Z7701 u94 94),Z2890,Z2890⟩,(R Z4350 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4520,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1213,(R (R Z5451 u86 86) u124 124),Z1213,Z1213⟩,⟨Z2177,(R Z7063 u16 16),Z2177,Z2177⟩,⟨(R u107 Z3042 107),(R Z7784 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z360,(R Z4750 u72 72),Z360,Z360⟩,⟨(R u28 Z1419 28),Z5720,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 Z2330 45),(R Z7299 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3388⟩,⟨⟨Z758,Z4933,Z758,Z758⟩,⟨(R u87 Z1613 87),(R Z6234 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2590 49),Z7429,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3767⟩,⟨⟨(R u28 Z1006 28),(R Z5217 u86 86),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1883,(R Z6586 u94 94),Z1883,Z1883⟩,⟨Z2819,(R Z7600 u94 94),Z2819,Z2819⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4562,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1245,(R Z5474 u86 86),Z1245,Z1245⟩,⟨(R u107 Z2227 107),(R Z7142 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3147 109),Z7819,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4793 u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1471,Z5757,Z1471,Z1471⟩,⟨Z2481,(R (R Z7331 u16 16) u64 64),Z2481,Z2481⟩,Z3500⟩,⟨⟨Z822,(R Z4962 u86 86),Z822,Z822⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z6292 u16 16) u64 64),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨Z2651,(R (R Z7460 u64 64) u94 94),Z2651,Z2651⟩,Z3829⟩,⟨⟨Z1038,Z5276,Z1038,Z1038⟩,⟨(R u102 (R u70 Z1988 70) 102),Z6736,(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨Z2844,(R Z7634 u94 94),Z2844,Z2844⟩,Z4212⟩⟩,⟨⟨⟨Z164,Z4618,Z164,Z164⟩,⟨(R u26 Z1314 26),(R Z5502 u86 86),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2246 43),(R Z7201 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3237⟩,⟨⟨(R u107 Z557 107),(R Z4844 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,(R Z5799 u124 124),Z1518,Z1518⟩,⟨(R u113 Z2512 113),(R Z7370 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3610⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z5014,(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨(R u102 Z1769 102),Z6356,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R Z2680 u124 124),(R Z7488 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3884⟩,⟨⟨Z1108,Z5353,Z1108,Z1108⟩,⟨Z2046,Z6786,Z2046,Z2046⟩,⟨Z2874,Z7673,Z2874,Z2874⟩,(R Z4304 u124 124)⟩⟩,⟨⟨⟨Z302,(R Z4725 u124 124),Z302,Z302⟩,⟨Z1371,Z5688,Z1371,Z1371⟩,⟨(R u45 Z2306 45),(R Z7258 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4871 u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1593 u23 23),Z5976,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u49 Z2530 49),Z7405,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3688⟩,⟨⟨Z990,(R Z5051 u124 124),Z990,Z990⟩,⟨Z1849,Z6466,Z1849,Z1849⟩,⟨(R (R Z2760 u38 38) u62 62),Z7557,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u87 Z1187 87),(R Z5387 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z2078 102),(R Z6848 u94 94),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u113 Z2921 113),Z7708,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4358 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4534,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1217,(R Z5458 u86 86),Z1217,Z1217⟩,⟨(R Z2203 u110 110),(R Z7073 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u28 Z3067 28),(R Z7788 u94 94),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R Z376 u6 6),(R Z4774 u72 72),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5733,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7304 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3460⟩,⟨⟨Z774,Z4943,Z774,Z774⟩,⟨Z1617,(R (R Z6258 u16 16) u94 94),Z1617,Z1617⟩,⟨(R u113 Z2604 113),Z7438,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3795⟩,⟨⟨Z1016,Z5247,Z1016,Z1016⟩,⟨Z1887,(R (R Z6599 u64 64) u94 94),Z1887,Z1887⟩,⟨(R u87 Z2823 87),(R (R Z7604 u64 64) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4570,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1293,(R (R Z5478 u86 86) u124 124),Z1293,Z1293⟩,⟨(R u107 Z2232 107),Z7164,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3186 126),Z7837,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R (R Z4802 u72 72) u86 86),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1489,Z5769,Z1489,Z1489⟩,⟨(R Z2485 u110 110),(R (R Z7342 u16 16) u64 64),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4992,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1676 u92 92),Z6302,(R Z1676 u92 92),(R Z1676 u92 92)⟩,⟨Z2660,Z7469,Z2660,Z2660⟩,Z3858⟩,⟨⟨Z1042,Z5299,Z1042,Z1042⟩,⟨Z2017,Z6758,Z2017,Z2017⟩,⟨Z2852,(R Z7654 u94 94),Z2852,Z2852⟩,Z4228⟩⟩,⟨⟨⟨Z175,(R Z4664 u124 124),Z175,Z175⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5653,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u43 Z2250 43),(R Z7218 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3250⟩,⟨⟨(R u28 Z579 28),(R Z4850 u72 72),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u26 Z1530 26),(R Z5815 u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2516 113),(R Z7379 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩,⟨⟨(R Z959 u23 23),Z5024,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1784,Z6404,Z1784,Z1784⟩,⟨(R u113 Z2708 113),Z7508,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u87 Z1175 87),(R Z5370 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2055,(R Z6792 u64 64),Z2055,Z2055⟩,⟨Z2881,Z7679,Z2881,Z2881⟩,(R Z4329 u86 86)⟩⟩,⟨⟨⟨Z309,(R Z4734 u72 72),Z309,Z309⟩,⟨Z1399,Z5698,Z1399,Z1399⟩,⟨(R u45 Z2310 45),(R Z7262 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3318⟩,⟨⟨(R u109 Z660 109),(R Z4883 u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1601,(R Z5996 u94 94),Z1601,Z1601⟩,⟨(R u113 Z2551 113),Z7412,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩,⟨⟨(R u28 Z994 28),Z5197,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1853,Z6474,Z1853,Z1853⟩,⟨(R u126 Z2771 126),Z7571,(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R Z4048 u72 72)⟩,⟨⟨(R u87 Z1191 87),(R Z5400 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u102 Z2087 102),(R Z6852 u94 94),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2946,(R Z7771 u94 94),Z2946,Z2946⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4541 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1221,(R Z5463 u86 86),Z1221,Z1221⟩,⟨(R u43 Z2213 43),(R Z7098 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3119 45),(R Z7792 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4779 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 (R u26 Z1428 26) 28),(R Z5740 u124 124),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7312 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3465⟩,⟨⟨(R u78 Z806 78),Z4951,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u28 Z1626 28),(R Z6270 u16 16),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2617 113),(R Z7443 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3811⟩,⟨⟨Z1022,Z5258,Z1022,Z1022⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6664,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2830,Z7618,Z2830,Z2830⟩,Z4118⟩⟩,⟨⟨⟨Z139,(R Z4578 u124 124),Z139,Z139⟩,⟨(R Z1304 u90 90),(R (R Z5491 u86 86) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2236 107),(R Z7177 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7844,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4807 u72 72) u86 86),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1507,Z5775,Z1507,Z1507⟩,⟨(R u49 Z2495 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4999 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6326,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2667,Z7475,Z2667,Z2667⟩,Z3863⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5311 u124 124),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z2022,(R Z6771 u16 16),Z2022,Z2022⟩,⟨(R Z2864 u64 64),(R Z7658 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4240⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4694,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5663,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2272 107),(R Z7229 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3262⟩,⟨⟨(R Z612 u92 92),(R Z4859 u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1576,(R Z5851 u124 124),Z1576,Z1576⟩,⟨(R u113 Z2520 113),(R Z7385 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3635⟩,⟨⟨(R u87 Z969 87),Z5038,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1819 107),Z6422,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2720 113),(R Z7533 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u87 Z1179 87),Z5376,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2059,(R Z6809 u94 94),Z2059,Z2059⟩,⟨Z2886,Z7683,Z2886,Z2886⟩,(R Z4342 u86 86)⟩⟩,⟨⟨⟨(R Z325 u23 23),(R Z4740 u72 72),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1409 u92 92),Z5708,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2320 109),Z7279,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3328⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R Z4891 u72 72) u124 124),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1605,Z6146,Z1605,Z1605⟩,⟨(R u113 Z2555 113),Z7418,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3758⟩,⟨⟨(R u28 Z998 28),(R Z5205 u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1862,Z6486,Z1862,Z1862⟩,⟨Z2787,Z7576,Z2787,Z2787⟩,(R Z4064 u86 86)⟩,⟨⟨(R u87 Z1195 87),(R Z5416 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6869,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7776 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,Z4488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4510,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1200 87),(R Z5448 u86 86),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2155,(R Z7053 u16 16),Z2155,Z2155⟩,⟨(R u43 Z3018 43),(R (R Z7781 u64 64) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4746 u72 72),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R Z5714 u124 124),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u109 Z2326 109),(R Z7295 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨(R Z748 u16 16),(R (R Z4902 u72 72) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,Z6186,Z1610,Z1610⟩,⟨(R u49 Z2576 49),Z7426,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3763⟩,⟨⟨(R u28 Z1003 28),(R Z5213 u86 86),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1876,(R Z6572 u94 94),Z1876,Z1876⟩,⟨(R Z2812 u23 23),(R Z7597 u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4552,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1232 87),(R Z5469 u86 86),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2224 43),(R Z7139 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7804,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4789 u72 72),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1466,Z5754,Z1466,Z1466⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7326 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3495⟩,⟨⟨(R u78 Z815 78),(R Z4959 u86 86),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1660,(R Z6282 u16 16),Z1660,Z1660⟩,⟨Z2647,(R Z7457 u94 94),Z2647,Z2647⟩,Z3823⟩,⟨⟨Z1034,Z5270,Z1034,Z1034⟩,⟨(R u102 (R u70 Z1979 70) 102),(R Z6700 u64 64),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨Z2840,Z7627,Z2840,Z2840⟩,Z4206⟩⟩,⟨⟨⟨Z160,Z4608,Z160,Z160⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5498 u86 86),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2243 43),(R Z7193 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z551 107),(R Z4838 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1515 u94 94),(R Z5783 u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3550⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5009 u124 124),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1755,(R Z6346 u64 64),Z1755,Z1755⟩,⟨Z2677,(R Z7482 u64 64),Z2677,Z2677⟩,Z3881⟩,⟨⟨Z1102,(R Z5322 u86 86),Z1102,Z1102⟩,⟨Z2041,Z6780,Z2041,Z2041⟩,⟨Z2871,Z7667,Z2871,Z2871⟩,Z4270⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4712 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1327 26),Z5671,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2299 45),Z7246,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3299⟩,⟨⟨(R Z617 u92 92),(R (R Z4865 u72 72) u124 124),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1585,Z5865,Z1585,Z1585⟩,⟨(R u49 Z2526 49),(R Z7392 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3680⟩,⟨⟨Z982,(R Z5044 u124 124),Z982,Z982⟩,⟨Z1837,Z6450,Z1837,Z1837⟩,⟨(R Z2756 u62 62),(R (R Z7538 u64 64) u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩,(R Z4026 u72 72)⟩,⟨⟨(R u87 Z1184 87),Z5383,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2072 u38 38),Z6824,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2892,(R Z7702 u94 94),Z2892,Z2892⟩,(R Z4352 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4528,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1214,(R Z5453 u86 86),Z1214,Z1214⟩,⟨Z2178,(R Z7066 u16 16),Z2178,Z2178⟩,⟨(R u107 Z3044 107),(R Z7785 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z363,(R Z4768 u72 72),Z363,Z363⟩,⟨(R u28 Z1420 28),Z5721,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7301 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3395⟩,⟨⟨Z767,(R Z4937 u86 86),Z767,Z767⟩,⟨Z1614,(R Z6236 u16 16),Z1614,Z1614⟩,⟨(R u49 Z2591 49),Z7430,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3773⟩,⟨⟨(R u28 Z1007 28),(R Z5218 u86 86),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1884,(R Z6588 u94 94),Z1884,Z1884⟩,⟨(R u87 Z2820 87),(R Z7601 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5475 u86 86),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2228 107),(R (R Z7144 u64 64) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),(R Z7829 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z489,(R Z4795 u72 72),Z489,Z489⟩,⟨Z1477,(R Z5758 u124 124),Z1477,Z1477⟩,⟨(R Z2482 u110 110),(R (R Z7334 u16 16) u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3501⟩,⟨⟨(R Z828 u72 72),(R (R Z4963 u86 86) u124 124),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1673 u92 92) u94 94),Z6296,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨Z2652,Z7462,Z2652,Z2652⟩,Z3830⟩,⟨⟨(R Z1039 u92 92),Z5281,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z6739 u94 94),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2846,Z7641,Z2846,Z2846⟩,Z4214⟩⟩,⟨⟨⟨Z165,Z4620,Z165,Z165⟩,⟨(R u26 Z1315 26),(R (R Z5503 u86 86) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2247 43),(R Z7206 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3239⟩,⟨⟨(R u107 Z558 107),(R Z4845 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1520 26),(R Z5804 u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2513 113),(R Z7372 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩,⟨⟨Z936,Z5017,Z936,Z936⟩,⟨Z1771,Z6384,Z1771,Z1771⟩,⟨(R u49 Z2682 49),(R Z7492 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3885⟩,⟨⟨Z1110,Z5359,Z1110,Z1110⟩,⟨Z2048,Z6787,Z2048,Z2048⟩,⟨Z2875,Z7674,Z2875,Z2875⟩,(R Z4322 u86 86)⟩⟩,⟨⟨⟨Z304,(R Z4726 u124 124),Z304,Z304⟩,⟨Z1377,(R Z5690 u124 124),Z1377,Z1377⟩,⟨(R u45 Z2307 45),(R Z7259 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3310⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4872 u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1594 u23 23),Z5978,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u49 Z2532 49),Z7406,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3694⟩,⟨⟨(R u28 Z991 28),Z5053,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1850,Z6468,Z1850,Z1850⟩,⟨(R u126 Z2762 126),(R Z7563 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R Z4036 u72 72)⟩,⟨⟨(R u87 Z1188 87),Z5389,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2081,(R Z6849 u94 94),Z2081,Z2081⟩,⟨(R u113 Z2928 113),Z7728,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4360 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4536,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1218,(R Z5459 u86 86),Z1218,Z1218⟩,⟨(R Z2204 u110 110),Z7076,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3073 u64 64),(R Z7789 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R Z4775 u72 72),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5734,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7305 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3462⟩,⟨⟨Z775,Z4946,Z775,Z775⟩,⟨(R u87 Z1618 87),(R (R Z6260 u16 16) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2605 113),Z7440,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3799⟩,⟨⟨Z1018,Z5248,Z1018,Z1018⟩,⟨Z1888,(R (R Z6600 u64 64) u94 94),Z1888,Z1888⟩,⟨Z2827,Z7608,Z2827,Z2827⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1299,(R Z5480 u86 86),Z1299,Z1299⟩,⟨(R u107 Z2233 107),(R Z7166 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3189 126),(R Z7839 u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z512,(R (R Z4803 u72 72) u86 86),Z512,Z512⟩,⟨Z1490,Z5770,Z1490,Z1490⟩,⟨Z2486,(R (R Z7344 u16 16) u94 94),Z2486,Z2486⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4995,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1677 u92 92) u94 94),Z6304,(R (R Z1677 u92 92) u94 94),(R (R Z1677 u92 92) u94 94)⟩,⟨Z2661,Z7470,Z2661,Z2661⟩,Z3859⟩,⟨⟨(R Z1065 u23 23),Z5303,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2018,(R Z6764 u16 16),Z2018,Z2018⟩,⟨Z2853,(R Z7655 u94 94),Z2853,Z2853⟩,Z4232⟩⟩,⟨⟨⟨Z176,Z4672,Z176,Z176⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5659,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u43 Z2252 43),Z7223,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3258⟩,⟨⟨(R Z587 u16 16),(R Z4853 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,Z5839,Z1572,Z1572⟩,⟨(R u113 Z2517 113),(R Z7380 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩,⟨⟨Z960,Z5025,Z960,Z960⟩,⟨(R u43 Z1789 43),Z6406,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2714 113),(R Z7513 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u87 Z1176 87),Z5372,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2056,(R Z6797 u94 94),Z2056,Z2056⟩,⟨Z2883,Z7680,Z2883,Z2883⟩,(R Z4330 u86 86)⟩⟩,⟨⟨⟨(R Z321 u23 23),(R Z4735 u72 72),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1401,(R Z5702 u124 124),Z1401,Z1401⟩,⟨(R u45 Z2311 45),(R Z7263 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3319⟩,⟨⟨(R u109 Z663 109),(R (R Z4886 u72 72) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1602,Z6012,Z1602,Z1602⟩,⟨(R u113 Z2552 113),(R Z7414 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3721⟩,⟨⟨Z995,Z5198,Z995,Z995⟩,⟨Z1856,Z6476,Z1856,Z1856⟩,⟨(R u102 Z2772 102),Z7572,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z4056⟩,⟨⟨(R u87 Z1192 87),Z5404,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u102 Z2089 102),(R Z6853 u94 94),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u26 Z2962 26),(R Z7772 u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4542 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1222 u23 23),(R Z5464 u86 86),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2214 43),Z7103,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3121 45),(R (R Z7793 u64 64) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4780 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5743,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨Z2435,(R Z7315 u16 16),Z2435,Z2435⟩,Z3467⟩,⟨⟨(R u78 Z807 78),(R Z4954 u86 86),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u28 Z1630 28),(R Z6272 u16 16),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨Z2626,(R Z7453 u94 94),Z2626,Z2626⟩,Z3813⟩,⟨⟨Z1025,Z5264,Z1025,Z1025⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6666,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u87 Z2831 87),Z7619,(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4120⟩⟩,⟨⟨⟨Z141,(R Z4580 u124 124),Z141,Z141⟩,⟨(R Z1305 u90 90),(R Z5493 u86 86),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2238 107),(R (R Z7179 u16 16) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7845 u64 64),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4808 u72 72) u86 86),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1509,(R Z5776 u124 124),Z1509,Z1509⟩,⟨(R u49 Z2505 49),(R (R Z7363 u16 16) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3528⟩,⟨⟨Z883,Z5001,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6328,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2670,Z7476,Z2670,Z2670⟩,Z3866⟩,⟨⟨Z1096,(R Z5315 u86 86),Z1096,Z1096⟩,⟨Z2023,(R Z6773 u16 16),Z2023,Z2023⟩,⟨(R Z2865 u64 64),(R (R Z7659 u64 64) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4696,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5665,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2273 107),Z7234,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3263⟩,⟨⟨Z613,(R Z4861 u72 72),Z613,Z613⟩,⟨Z1578,(R Z5854 u124 124),Z1578,Z1578⟩,⟨(R u113 Z2521 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩,⟨⟨Z970,(R Z5039 u124 124),Z970,Z970⟩,⟨(R u107 Z1827 107),Z6430,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R Z7534 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u87 Z1180 87),Z5377,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2066,Z6812,Z2066,Z2066⟩,⟨Z2887,(R Z7684 u64 64),Z2887,Z2887⟩,(R Z4344 u86 86)⟩⟩,⟨⟨⟨(R Z326 u23 23),(R Z4741 u72 72),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1410 u92 92),Z5710,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2321 109),(R Z7282 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3351⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4893 u72 72),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u87 Z1606 87),Z6160,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2556 113),Z7419,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3759⟩,⟨⟨Z999,Z5207,Z999,Z999⟩,⟨Z1863,Z6488,Z1863,Z1863⟩,⟨Z2795,(R Z7577 u64 64),Z2795,Z2795⟩,Z4074⟩,⟨⟨(R u87 Z1196 87),(R Z5443 u86 86),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6870,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,(R Z7777 u94 94),Z2999,Z2999⟩,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4514,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1201,(R Z5449 u86 86),Z1201,Z1201⟩,⟨Z2175,(R Z7057 u16 16),Z2175,Z2175⟩,⟨(R u107 Z3037 107),(R Z7782 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R Z4747 u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5716,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u109 Z2327 109),(R Z7296 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3382⟩,⟨⟨(R Z749 u16 16),(R Z4922 u86 86),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1611,(R Z6198 u94 94),Z1611,Z1611⟩,⟨(R u49 Z2579 49),Z7427,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3764⟩,⟨⟨(R u28 Z1004 28),(R Z5215 u86 86),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1879,(R Z6578 u94 94),Z1879,Z1879⟩,⟨Z2816,(R Z7598 u94 94),Z2816,Z2816⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4554,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1234 87),(R (R Z5470 u86 86) u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2225 43),(R Z7140 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3143 109),Z7805,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4790 u72 72),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1467,Z5755,Z1467,Z1467⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7328 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3496⟩,⟨⟨(R u78 Z816 78),(R Z4960 u86 86),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1661,(R Z6284 u16 16),Z1661,Z1661⟩,⟨Z2648,(R Z7458 u94 94),Z2648,Z2648⟩,Z3825⟩,⟨⟨(R Z1036 u92 92),Z5273,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 (R u70 Z1982 70) 102),(R Z6708 u64 64),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨Z2841,Z7628,Z2841,Z2841⟩,Z4208⟩⟩,⟨⟨⟨Z161,(R Z4610 u124 124),Z161,Z161⟩,⟨(R u26 Z1312 26),(R Z5499 u86 86),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2244 43),Z7198,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z554 107),(R Z4839 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1516 u94 94),Z5785,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3551⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5011,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R Z1756 u38 38),(R Z6348 u64 64),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2678 u124 124),Z7483,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3882⟩,⟨⟨Z1104,(R (R Z5324 u86 86) u124 124),Z1104,Z1104⟩,⟨Z2043,Z6781,Z2043,Z2043⟩,⟨Z2872,Z7668,Z2872,Z2872⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4718,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1360,Z5676,Z1360,Z1360⟩,⟨(R u45 Z2300 45),(R Z7247 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 Z3304 126)⟩,⟨⟨Z618,(R Z4867 u72 72),Z618,Z618⟩,⟨Z1588,(R Z5870 u124 124),Z1588,Z1588⟩,⟨(R u49 Z2528 49),Z7399,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3683⟩,⟨⟨Z986,Z5046,Z986,Z986⟩,⟨Z1840,(R Z6458 u94 94),Z1840,Z1840⟩,⟨(R Z2757 u38 38),Z7552,(R Z2757 u38 38),(R Z2757 u38 38)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u87 Z1185 87),Z5385,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z2076 102),Z6825,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2893,(R Z7703 u94 94),Z2893,Z2893⟩,(R Z4354 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4530,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1215,(R Z5454 u86 86),Z1215,Z1215⟩,⟨Z2201,(R (R Z7067 u16 16) u64 64),Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R (R Z7786 u64 64) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z372,(R (R Z4769 u72 72) u86 86),Z372,Z372⟩,⟨(R u28 Z1422 28),(R Z5722 u124 124),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7302 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3399⟩,⟨⟨Z772,Z4941,Z772,Z772⟩,⟨(R u87 Z1615 87),(R Z6246 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2602 113),(R Z7433 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3793⟩,⟨⟨Z1008,(R (R Z5219 u86 86) u124 124),Z1008,Z1008⟩,⟨Z1885,(R (R Z6597 u64 64) u94 94),Z1885,Z1885⟩,⟨Z2821,(R Z7602 u94 94),Z2821,Z2821⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4566,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1255 26),(R Z5476 u86 86),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2229 107),Z7158,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),Z7833,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4796 u72 72) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1487,Z5760,Z1487,Z1487⟩,⟨(R Z2483 u110 110),(R Z7335 u16 16),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4965 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1674 u92 92) u94 94),Z6298,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨Z2653,Z7464,Z2653,Z2653⟩,Z3832⟩,⟨⟨(R Z1040 u92 92),(R Z5282 u124 124),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1996,(R Z6747 u64 64),Z1996,Z1996⟩,⟨Z2847,(R Z7652 u94 94),Z2847,Z2847⟩,Z4216⟩⟩,⟨⟨⟨Z166,Z4652,Z166,Z166⟩,⟨(R u26 Z1316 26),(R Z5505 u86 86),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2248 43),Z7215,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3242⟩,⟨⟨Z559,(R (R Z4846 u72 72) u124 124),Z559,Z559⟩,⟨Z1521,(R Z5808 u124 124),Z1521,Z1521⟩,⟨(R u113 Z2514 113),(R Z7373 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩,⟨⟨(R Z957 u23 23),(R Z5018 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u102 Z1774 102),(R Z6400 u64 64),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2688 49),(R Z7503 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3886⟩,⟨⟨Z1113,(R Z5360 u124 124),Z1113,Z1113⟩,⟨Z2049,Z6788,Z2049,Z2049⟩,⟨Z2879,Z7675,Z2879,Z2879⟩,(R Z4324 u86 86)⟩⟩,⟨⟨⟨Z305,(R Z4727 u124 124),Z305,Z305⟩,⟨Z1397,Z5694,Z1397,Z1397⟩,⟨(R u45 Z2308 45),(R Z7260 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4873 u72 72) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1599,Z5984,Z1599,Z1599⟩,⟨(R u113 Z2549 113),(R Z7410 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3708⟩,⟨⟨Z992,(R Z5055 u124 124),Z992,Z992⟩,⟨Z1851,Z6470,Z1851,Z1851⟩,⟨(R u102 Z2763 102),Z7567,(R u102 Z2763 102),(R u102 Z2763 102)⟩,(R (R Z4038 u72 72) u124 124)⟩,⟨⟨(R u87 Z1189 87),Z5398,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2083,(R Z6850 u94 94),Z2083,Z2083⟩,⟨(R u113 Z2937 113),(R Z7732 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4366 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4538,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1219,(R Z5460 u86 86),Z1219,Z1219⟩,⟨(R Z2206 u110 110),Z7078,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,(R (R Z7790 u64 64) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z378 u16 16),(R Z4777 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R Z5735 u124 124),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7306 u16 16) u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3463⟩,⟨⟨Z776,Z4948,Z776,Z776⟩,⟨Z1621,(R Z6262 u16 16),Z1621,Z1621⟩,⟨(R u113 Z2612 113),Z7441,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3800⟩,⟨⟨Z1019,Z5254,Z1019,Z1019⟩,⟨Z1889,Z6656,Z1889,Z1889⟩,⟨(R u87 Z2828 87),Z7612,(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4110 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1301 u90 90),(R Z5488 u86 86),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2234 107),(R Z7169 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3195 126),(R Z7842 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4804 u72 72) u86 86),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1503,(R Z5771 u124 124),Z1503,Z1503⟩,⟨(R u49 Z2490 49),(R Z7351 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3519⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4996,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6314 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2664,(R Z7473 u64 64),Z2664,Z2664⟩,Z3860⟩,⟨⟨(R Z1068 u23 23),(R Z5307 u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2020,(R Z6766 u16 16),Z2020,Z2020⟩,⟨Z2856,(R Z7656 u94 94),Z2856,Z2856⟩,Z4236⟩⟩,⟨⟨⟨Z177,(R Z4682 u124 124),Z177,Z177⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5660 u124 124),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2269 107),Z7225,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3260⟩,⟨⟨Z596,(R (R Z4856 u72 72) u124 124),Z596,Z596⟩,⟨Z1573,(R Z5840 u124 124),Z1573,Z1573⟩,⟨(R u113 Z2518 113),(R Z7383 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩,⟨⟨(R u87 Z967 87),(R Z5026 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1815 107),(R Z6414 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),(R Z7531 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R (R Z3990 u72 72) u86 86)⟩,⟨⟨(R u87 Z1177 87),Z5373,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2057,Z6802,Z2057,Z2057⟩,⟨Z2884,(R Z7681 u64 64),Z2884,Z2884⟩,(R Z4331 u86 86)⟩⟩,⟨⟨⟨(R Z323 u23 23),(R (R Z4736 u72 72) u86 86),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1407 u92 92),Z5704,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),(R (R Z7264 u64 64) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3322⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4889 u72 72),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u87 Z1603 87),(R Z6028 u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2553 113),Z7415,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3735⟩,⟨⟨Z996,Z5199,Z996,Z996⟩,⟨Z1858,Z6478,Z1858,Z1858⟩,⟨(R u126 (R u102 Z2774 102) 126),Z7573,(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩,Z4060⟩,⟨⟨(R u87 Z1193 87),Z5408,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2092,(R Z6854 u94 94),Z2092,Z2092⟩,⟨(R u126 Z2978 126),(R Z7774 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4543 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1223 u23 23),(R Z5466 u86 86),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2221 43),(R Z7109 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7795 u64 64) u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z455,(R (R Z4781 u72 72) u124 124),Z455,Z455⟩,⟨(R u28 Z1431 28),(R Z5747 u124 124),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R Z2456 u64 64),(R Z7316 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3488⟩,⟨⟨Z809,(R Z4955 u86 86),Z809,Z809⟩,⟨(R u28 Z1636 28),(R Z6274 u16 16),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨Z2628,(R Z7454 u94 94),Z2628,Z2628⟩,Z3816⟩,⟨⟨Z1027,(R Z5265 u124 124),Z1027,Z1027⟩,⟨(R u109 Z1930 109),Z6668,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u87 Z2832 87),(R Z7622 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z4192⟩⟩,⟨⟨⟨Z148,Z4586,Z148,Z148⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z5494 u86 86),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u107 Z2239 107),(R Z7186 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7847 u64 64),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4809 u72 72) u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1510,Z5778,Z1510,Z1510⟩,⟨(R u113 Z2506 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3545⟩,⟨⟨(R u26 Z894 26),Z5003,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1731,Z6332,Z1731,Z1731⟩,⟨Z2673,Z7477,Z2673,Z2673⟩,Z3868⟩,⟨⟨Z1097,(R Z5316 u86 86),Z1097,Z1097⟩,⟨Z2029,(R Z6775 u16 16),Z2029,Z2029⟩,⟨(R Z2866 u64 64),Z7661,(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z4698 u124 124),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u26 Z1324 26),Z5666,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2275 107),Z7236,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z614 u92 92),(R Z4862 u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1579,(R Z5857 u124 124),Z1579,Z1579⟩,⟨(R u49 Z2523 49),(R Z7388 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩,⟨⟨Z971,Z5041,Z971,Z971⟩,⟨(R u107 Z1828 107),Z6434,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2731,(R Z7535 u94 94),Z2731,Z2731⟩,(R Z4010 u72 72)⟩,⟨⟨(R u87 Z1181 87),Z5378,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2067,Z6814,Z2067,Z2067⟩,⟨Z2888,(R Z7697 u94 94),Z2888,Z2888⟩,(R Z4346 u86 86)⟩⟩,⟨⟨⟨(R u87 Z343 87),(R Z4742 u72 72),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1411 u92 92),Z5711,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2323 109),Z7288,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨Z724,(R (R Z4895 u72 72) u124 124),Z724,Z724⟩,⟨(R u87 Z1607 87),Z6174,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2557 113),Z7420,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3760⟩,⟨⟨(R u28 Z1000 28),(R Z5210 u86 86),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1867,(R Z6490 u64 64),Z1867,Z1867⟩,⟨(R Z2809 u23 23),(R Z7579 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z4076⟩,⟨⟨(R u87 Z1197 87),(R Z5444 u86 86),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6872,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3005 43),(R Z7778 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z4498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4516,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1212,(R Z5450 u86 86),Z1212,Z1212⟩,⟨Z2176,(R (R Z7059 u16 16) u94 94),Z2176,Z2176⟩,⟨(R u107 Z3041 107),(R Z7783 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z359,(R (R Z4748 u72 72) u124 124),Z359,Z359⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5718,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7298 u16 16) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3385⟩,⟨⟨Z750,Z4928,Z750,Z750⟩,⟨(R u87 Z1612 87),(R Z6200 u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2588 49),Z7428,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3765⟩,⟨⟨Z1005,(R Z5216 u86 86),Z1005,Z1005⟩,⟨Z1882,(R Z6580 u94 94),Z1882,Z1882⟩,⟨(R u87 Z2817 87),(R Z7599 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4556,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1236 87),(R Z5472 u86 86),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2226 107),(R Z7141 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3145 109),(R Z7811 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4792 u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1468,Z5756,Z1468,Z1468⟩,⟨Z2480,(R Z7330 u16 16),Z2480,Z2480⟩,Z3498⟩,⟨⟨(R u78 Z819 78),(R Z4961 u86 86),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1671,(R (R Z6290 u16 16) u64 64),Z1671,Z1671⟩,⟨Z2650,(R Z7459 u94 94),Z2650,Z2650⟩,Z3826⟩,⟨⟨(R Z1037 u92 92),(R Z5274 u124 124),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u102 (R u70 Z1985 70) 102),Z6735,(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨Z2843,(R Z7629 u64 64),Z2843,Z2843⟩,Z4210⟩⟩,⟨⟨⟨Z162,(R Z4612 u124 124),Z162,Z162⟩,⟨(R u26 Z1313 26),(R (R Z5500 u86 86) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2245 43),Z7200,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z556 107),(R Z4843 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1517 u94 94),(R Z5787 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2511 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z5012,(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨(R u102 Z1768 102),Z6350,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R Z2679 u124 124),(R Z7485 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3883⟩,⟨⟨Z1106,(R Z5326 u86 86),Z1106,Z1106⟩,⟨Z2044,(R Z6784 u94 94),Z2044,Z2044⟩,⟨Z2873,Z7669,Z2873,Z2873⟩,Z4296⟩⟩,⟨⟨⟨Z300,Z4720,Z300,Z300⟩,⟨(R u28 Z1365 28),(R Z5677 u124 124),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u45 Z2301 45),(R Z7257 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u45 Z634 45),(R Z4870 u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1591,Z5972,Z1591,Z1591⟩,⟨(R u49 Z2529 49),(R Z7402 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3684⟩,⟨⟨Z989,Z5047,Z989,Z989⟩,⟨Z1841,(R Z6460 u94 94),Z1841,Z1841⟩,⟨(R (R Z2759 u38 38) u62 62),Z7553,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u87 Z1186 87),Z5386,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z2077 102),(R Z6830 u94 94),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u49 Z2902 49),(R (R Z7704 u64 64) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4356 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4532,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1216,(R Z5455 u86 86),Z1216,Z1216⟩,⟨(R Z2202 u110 110),Z7069,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3047 u124 124),(R Z7787 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R Z4773 u72 72),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u28 Z1423 28),Z5724,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3434⟩,⟨⟨Z773,Z4942,Z773,Z773⟩,⟨(R u87 Z1616 87),(R Z6248 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2603 113),(R Z7435 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3794⟩,⟨⟨(R u28 Z1009 28),(R Z5221 u86 86),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1886,(R (R Z6598 u64 64) u94 94),Z1886,Z1886⟩,⟨(R u87 Z2822 87),(R Z7603 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4568,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1292,(R Z5477 u86 86),Z1292,Z1292⟩,⟨(R u107 Z2230 107),Z7159,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3185 126),Z7834,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4801 u72 72) u86 86),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1488,Z5768,Z1488,Z1488⟩,⟨(R Z2484 u110 110),(R Z7339 u16 16),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4991,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1675 u94 94),Z6300,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2654,Z7468,Z2654,Z2654⟩,Z3854⟩,⟨⟨(R Z1041 u92 92),Z5294,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2006,(R Z6755 u94 94),Z2006,Z2006⟩,⟨Z2850,(R Z7653 u94 94),Z2850,Z2850⟩,Z4220⟩⟩,⟨⟨⟨Z167,Z4656,Z167,Z167⟩,⟨(R u26 Z1317 26),(R (R Z5507 u86 86) u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2249 43),Z7216,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3246⟩,⟨⟨Z565,(R Z4849 u72 72),Z565,Z565⟩,⟨(R u26 Z1524 26),(R Z5811 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2515 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩,⟨⟨(R Z958 u23 23),Z5022,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1781 u66 66),Z6402,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u49 Z2694 49),Z7507,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z3974 u72 72)⟩,⟨⟨(R Z1116 u6 6),Z5363,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z2054,Z6789,Z2054,Z2054⟩,⟨Z2880,Z7678,Z2880,Z2880⟩,(R Z4325 u86 86)⟩⟩,⟨⟨⟨Z307,(R Z4728 u124 124),Z307,Z307⟩,⟨Z1398,(R Z5695 u124 124),Z1398,Z1398⟩,⟨(R u45 Z2309 45),(R Z7261 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3317⟩,⟨⟨(R u109 Z657 109),(R Z4875 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1600 87),(R Z5994 u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2550 113),Z7411,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩,⟨⟨Z993,(R Z5193 u86 86),Z993,Z993⟩,⟨Z1852,Z6472,Z1852,Z1852⟩,⟨(R u126 (R u102 Z2768 102) 126),(R Z7569 u94 94),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩,(R (R Z4040 u72 72) u124 124)⟩,⟨⟨(R u87 Z1190 87),Z5399,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u102 Z2086 102),(R Z6851 u94 94),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2942,(R Z7769 u94 94),Z2942,Z2942⟩,(R Z4368 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1220,(R (R Z5461 u86 86) u124 124),Z1220,Z1220⟩,⟨(R u43 Z2212 43),(R Z7086 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3117 45),(R Z7791 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4778 u72 72),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5737,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7311 u16 16) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3464⟩,⟨⟨(R u78 Z804 78),(R Z4949 u124 124),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1625,(R Z6266 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2616 113),Z7442,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3810⟩,⟨⟨Z1021,Z5257,Z1021,Z1021⟩,⟨Z1890,Z6658,Z1890,Z1890⟩,⟨(R u87 Z2829 87),Z7614,(R u87 Z2829 87),(R u87 Z2829 87)⟩,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4576,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1302 u90 90),(R Z5489 u86 86),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2235 107),(R Z7173 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7843,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4806 u72 72) u86 86),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1506,Z5773,Z1506,Z1506⟩,⟨(R u49 Z2491 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3521⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4998,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6316 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2666,Z7474,Z2666,Z2666⟩,Z3861⟩,⟨⟨(R u87 Z1083 87),Z5309,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2021,(R (R Z6770 u16 16) u94 94),Z2021,Z2021⟩,⟨Z2859,(R Z7657 u94 94),Z2859,Z2859⟩,Z4238⟩⟩,⟨⟨⟨Z187,(R Z4684 u124 124),Z187,Z187⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5662,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2270 107),Z7227,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3261⟩,⟨⟨Z609,(R Z4858 u72 72),Z609,Z609⟩,⟨Z1575,(R Z5847 u124 124),Z1575,Z1575⟩,⟨(R u113 Z2519 113),(R Z7384 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3633⟩,⟨⟨(R u87 Z968 87),Z5028,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1818 107),(R Z6416 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),(R Z7532 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u87 Z1178 87),Z5375,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2058,Z6806,Z2058,Z2058⟩,⟨Z2885,Z7682,Z2885,Z2885⟩,(R Z4332 u86 86)⟩⟩,⟨⟨⟨(R Z324 u23 23),(R Z4739 u72 72),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1408 u92 92),(R Z5706 u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2319 109),Z7266,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4890 u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1604,(R Z6108 u16 16),Z1604,Z1604⟩,⟨(R u113 Z2554 113),Z7417,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3756⟩,⟨⟨(R u28 Z997 28),Z5204,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1859,Z6480,Z1859,Z1859⟩,⟨(R u126 (R u102 Z2777 102) 126),Z7574,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩,(R Z4062 u86 86)⟩,⟨⟨(R u87 Z1194 87),(R Z5409 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2100 u72 72),(R (R Z6855 u64 64) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u126 Z2989 126),(R (R Z7775 u64 64) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4544 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1224 u23 23),(R Z5467 u86 86),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2222 43),Z7110,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7796 u64 64) u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z459,(R Z4783 u72 72),Z459,Z459⟩,⟨(R u28 Z1432 28),Z5749,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R Z2457 u16 16),(R Z7320 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3489⟩,⟨⟨Z810,(R Z4956 u86 86),Z810,Z810⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6278 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2645,(R Z7455 u94 94),Z2645,Z2645⟩,Z3817⟩,⟨⟨Z1028,Z5267,Z1028,Z1028⟩,⟨(R u102 (R u70 Z1973 70) 102),(R Z6670 u64 64),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨(R u87 Z2833 87),Z7623,(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z4194 u86 86)⟩⟩,⟨⟨⟨Z158,Z4588,Z158,Z158⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5495 u86 86),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u107 Z2240 107),Z7190,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3211⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4810 u72 72) u86 86) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1513 u94 94),Z5779,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2507 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3546⟩,⟨⟨Z906,Z5006,Z906,Z906⟩,⟨Z1746,Z6334,Z1746,Z1746⟩,⟨(R Z2675 u124 124),(R Z7478 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3875⟩,⟨⟨Z1099,(R Z5317 u86 86),Z1099,Z1099⟩,⟨Z2032,(R Z6776 u16 16),Z2032,Z2032⟩,⟨Z2867,Z7663,Z2867,Z2867⟩,Z4250⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4700 u124 124),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u26 Z1325 26),Z5668,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2277 107),(R Z7239 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z615 u92 92),(R Z4863 u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1582,(R Z5861 u124 124),Z1582,Z1582⟩,⟨(R u49 Z2524 49),(R Z7389 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3652⟩,⟨⟨(R u87 Z979 87),Z5042,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1830 107),Z6442,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2734,(R Z7536 u94 94),Z2734,Z2734⟩,(R Z4012 u72 72)⟩,⟨⟨(R u87 Z1182 87),(R Z5379 u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2068,(R Z6820 u94 94),Z2068,Z2068⟩,⟨Z2889,(R Z7698 u94 94),Z2889,Z2889⟩,(R Z4348 u86 86)⟩⟩,⟨⟨⟨Z344,(R Z4744 u72 72),Z344,Z344⟩,⟨Z1412,Z5712,Z1412,Z1412⟩,⟨(R u109 Z2324 109),(R Z7293 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3353⟩,⟨⟨(R Z746 u16 16),(R Z4897 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1608,Z6176,Z1608,Z1608⟩,⟨(R u113 Z2558 113),(R Z7422 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3761⟩,⟨⟨Z1001,(R Z5211 u86 86),Z1001,Z1001⟩,⟨Z1870,(R Z6492 u64 64),Z1870,Z1870⟩,⟨(R Z2810 u23 23),Z7584,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z4078⟩,⟨⟨(R u87 Z1198 87),(R Z5445 u86 86),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7779 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26286 ok26286)
