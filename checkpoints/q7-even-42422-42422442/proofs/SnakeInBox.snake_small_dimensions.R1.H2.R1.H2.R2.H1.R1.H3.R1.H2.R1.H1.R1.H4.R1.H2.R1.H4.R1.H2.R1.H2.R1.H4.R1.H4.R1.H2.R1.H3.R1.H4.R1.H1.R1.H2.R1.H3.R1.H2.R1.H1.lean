import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 9003074050948594499626) (lf 57349)) (node (lf 90068884532266470469812234) (lf 139648580960286) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115943859833552900) (lf 7822347324439237607470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 936823494652952584) (lf 15638241445) (lf 15638241445))) (node (node (lf 109962438189188) (lf 3473749) (lf 1062950674377441336) (lf 109962438189188)) (node (lf 131403384971431) (lf 116560715481146) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285802504260) (lf 9371954898024021098554) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 130307833233612) (lf 1098956382189092878) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1237015) (lf 11275624488) (lf 1153052355081388094) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 7600842271570151194654) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 1044957720103157796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867093) (lf 792723698531827748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 127005338443943) (lf 1008906383028650038) (lf 127005338443943) (lf 127005338443943)) (node (lf 68723570860077) (lf 6863008542915004121128) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321749) (lf 1099009165123027054) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985975) (lf 8707691956389057855526) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1335431) (lf 3424565) (lf 1044931877553012784) (lf 1335431)) (node (lf 33538393350187) (lf 11543150636) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893165191) (lf 954865381221548084) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 8707800026287440527368) (lf 15638257863) (lf 15638257863))) (node (node (lf 1417349) (lf 3514795) (lf 9445777902016500924472) (lf 1417349)) (node (lf 401453) (lf 13422755912) (lf 401453) (lf 401453)) (node (lf 100948774286038799349235726) (lf 1144019866925072448) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773485231) (lf 9003074035555431710734) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12550627475) (lf 14228676692) (lf 9003074071839315427408) (lf 12550627475)) (node (lf 101717107859607) (lf 7084369466302363254814) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 122606955495466) (lf 974919) (lf 974919)) (node (lf 8523800691) (lf 8560118002699601379364) (lf 8523800691) (lf 8523800691))) (node (node (lf 57727112241189) (lf 1008913531800387648) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956087) (lf 9371846801737359360040) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 6789140484234552836104) (lf 1843423) (lf 1843423)) (node (lf 70927023808577) (lf 9445669805729839185958) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10000343173) (lf 3244349) (lf 9002947953457562779696) (lf 10000343173)) (node (lf 130304007577765) (lf 112161863598126) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 113258019799092) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 738668408241160206) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927828394254614662) (lf 3457393) (lf 1071964470836232252) (lf 927828394254614662)) (node (lf 92484965266054652776169490) (lf 139652204838996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5436465229) (lf 112158508515404) (lf 5436465229) (lf 5436465229)) (node (lf 8657952849) (lf 801722101693562900) (lf 8657952849) (lf 8657952849))) (node (node (lf 158336117375006) (lf 918841536971112478) (lf 158336117375006) (lf 158336117375006)) (node (lf 66524816023593) (lf 864777997927317534) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 1062965522348212272) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445950943288) (lf 7674728330355460833316) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 57728185999369) (lf 1008918479804039244) (lf 57728185999369) (lf 57728185999369)) (node (lf 96114251527134608588390430) (lf 94566053478444) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 942183) (lf 8707610875103090622472) (lf 942183) (lf 942183)) (node (lf 141304291655872) (lf 828755793951522858) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13355786375) (lf 3408201) (lf 1062947375842558002) (lf 13355786375)) (node (lf 34637770743823) (lf 1015860) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443753096) (lf 927841587118587958) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 7674638246268285353998) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 3219847) (lf 1153052355081388092) (lf 3422724115)) (node (lf 33538661834789) (lf 756691606870229022) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858317001) (lf 1062965519663857672) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577380158383141290032) (lf 747687702123823140) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 88255274414894044026257412) (lf 918841537910636588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576115755) (lf 9371954882630858309662) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 140746079068220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558125) (lf 6789167522324991524902) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 128104447385737) (lf 139651063988344) (lf 128104447385737) (lf 128104447385737)) (node (lf 96718788228421268288241712) (lf 95665833541678) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990819) (lf 8707655911099364409352) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 882798990016888874) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 801737494722134064) (lf 155655)) (node (lf 129204361732267) (lf 100066832859176) (lf 129204361732267) (lf 129204361732267)) (node (lf 117111478853765) (lf 9371900848231422787630) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 1098953083654209544) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885902347) (lf 3424599) (lf 1044936275599540280) (lf 2885902347)) (node (lf 1071953480082866342) (lf 139650460008506) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 15906480331) (lf 900825486644019264) (lf 15906480331) (lf 15906480331)) (node (lf 1067481769849749676) (lf 1152999578522861582) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546503) (lf 13087653934) (lf 9445669822222513602628) (lf 10671546503)) (node (lf 34638441930803) (lf 783713204902936606) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771093) (lf 1153044111160246308) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434676557187077582389300) (lf 8707655926492527198244) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 127005875364007) (lf 900827140340645946) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723570810925) (lf 7822257249148155150376) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369941) (lf 639585917903945736) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106334) (lf 936839987327369254) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597579) (lf 3424567) (lf 1153018270220517424) (lf 1597579)) (node (lf 59927477723179) (lf 109962706092076) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259986953) (lf 927847081589604404) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 8707908112678497615880) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3309923) (lf 9445804923614265196600) (lf 1171471)) (node (lf 97318524526761) (lf 116561923440716) (lf 97318524526761) (lf 97318524526761)) (node (lf 131405666967755) (lf 918844283200045128) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712696983758) (lf 6789140490831622602772) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14765211796) (lf 1335416) (lf 8781713156148537688168) (lf 14765211796)) (node (lf 828762948696850582) (lf 819742001921966110) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827033) (lf 1044951123436044330) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 9445561718239270469668) (lf 17114783987) (lf 17114783987))) (node (node (lf 31338833174537) (lf 1144019866924638272) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576148527) (lf 927833890268758056) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 8560027915313891016712) (lf 1843297) (lf 1843297)) (node (lf 70926889590881) (lf 6789194546121779052586) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1351813) (lf 3244351) (lf 9445777897618454413360) (lf 1351813)) (node (lf 1433647) (lf 11677925422) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 1144037459110920244) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542568) (lf 8781388847497343172622) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 122889) (lf 3178869) (lf 1062963868517138492) (lf 122889)) (node (lf 102816619585683) (lf 1015928) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223439) (lf 1008922873085821012) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 81368021696532) (lf 7315726417) (lf 7315726417))) (node (node (lf 417827) (lf 107212987924510) (lf 417827) (lf 417827)) (node (lf 11511308769138242404392) (lf 9371846796239801221150) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120901717) (lf 1153044111965552688) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 9002947946860493013028) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 128104447402149) (lf 1008919577168183374) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592317) (lf 819749698234925100) (lf 4362592317) (lf 4362592317)) (node (lf 1925349) (lf 765686707604766728) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8560118005998136262698) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 1071954575231533106) (lf 11208417415)) (node (lf 61027123585063) (lf 109963377180726) (lf 61027123585063) (lf 61027123585063)) (node (lf 5167996939) (lf 1008906380411404342) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 9445525677347623534606) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 3441021) (lf 1062957271447273534) (lf 12013756563)) (node (lf 64324987412517) (lf 774706000816341022) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912791199944) (lf 122605076447246) (lf 114912791199944) (lf 114912791199944)) (node (lf 16577896691) (lf 8707610890496253411364) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412490009117514285188) (lf 878307492130979886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138001260109995) (lf 774711498374479912) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 130856044576830) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672658419804) (lf 8707628905994274553894) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 128105521160329) (lf 95668115193886) (lf 128105521160329) (lf 128105521160329)) (node (lf 17181450424) (lf 8264961095818015064110) (lf 17181450424) (lf 17181450424)) (node (lf 7315726437) (lf 7674647250169005228040) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 7674728333653995716650) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 7674674293757002055728) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 112161460944936) (lf 129205167055019) (lf 129205167055019)) (node (lf 7822338331541218279556) (lf 95665834098734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1044909887320473608) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3440987) (lf 9445615772429915291704) (lf 1400971)) (node (lf 1071952929991475342) (lf 116561118134336) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906513101) (lf 9371873836529263165504) (lf 15906513101) (lf 15906513101)) (node (lf 7449960495) (lf 8781587005880947834894) (lf 7449960495) (lf 7449960495))) (node (node (lf 3959676955) (lf 12483584058) (lf 9003074065242245660740) (lf 3959676955)) (node (lf 65424767508519) (lf 864777994169122846) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 950373881725190182) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706416615636) (lf 6789203550022498926628) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8486322024707362447522) (lf 102265521111098) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11658900734477227950124) (lf 7822284270745919422504) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1843421) (lf 9002650693891923230728) (lf 1843421) (lf 1843421)) (node (lf 1148555360443678942) (lf 1098969576328626214) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1089541) (lf 3211577) (lf 1098975073886781488) (lf 1089541)) (node (lf 59927477723173) (lf 123156845821996) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874249) (lf 1144019866924613684) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032807) (lf 9003074032256896827400) (lf 8121032807) (lf 8121032807))) (node (node (lf 96217938911371) (lf 3309929) (lf 127550328651836) (lf 96217938911371)) (node (lf 864788446912544936) (lf 139651667968076) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 131405532717199) (lf 9371873840927309676616) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712428351662) (lf 9445471637450629873684) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 122056462254230) (lf 1597564) (lf 9445804950002544263272) (lf 122056462254230)) (node (lf 1107986125593821334) (lf 7822257243650597011486) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728711) (lf 1153037514493132842) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 1044925280483246116) (lf 16577781943) (lf 16577781943))) (node (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705583) (lf 9371954888128416448552) (lf 69823216705583) (lf 69823216705583)) (node (lf 9445746397716005191888) (lf 9445471630853560107016) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70926889394241) (lf 7674638261661448142890) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 9445804919216218685488) (lf 13221798021)) (node (lf 61026184060971) (lf 12482723892) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311039013001) (lf 7084387493895012302902) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108407095464) (lf 6494019603950962294798) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 663567) (lf 3252619) (lf 1062977062656868412) (lf 663567)) (node (lf 1089973376620322978) (lf 6715371534432717832222) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436448841) (lf 1004392885984198664) (lf 5436448841) (lf 5436448841)) (node (lf 7315529777) (lf 1098959680723976212) (lf 7315529777) (lf 7315529777))) (node (node (lf 1466531) (lf 900827139132686376) (lf 1466531) (lf 1466531)) (node (lf 105565532897448) (lf 927828392710619166) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272277) (lf 116012436029500) (lf 15101272277) (lf 15101272277)) (node (lf 8389615675) (lf 9003056033251550101540) (lf 8389615675) (lf 8389615675))) (node (node (lf 101716168335497) (lf 116561319788628) (lf 101716168335497) (lf 101716168335497)) (node (lf 70922862583857) (lf 927836089292013612) (lf 70922862583857) (lf 70922862583857)) (node (lf 1925351) (lf 8707628889501600137224) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 93462649602090) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899282953) (lf 3359055) (lf 9445669812326908952626) (lf 4899282953)) (node (lf 91277957943850287122137102) (lf 123157516910646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893197963) (lf 7527136375461634375738) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 8560117990604973473806) (lf 1941613) (lf 1941613))) (node (node (lf 46732801122309) (lf 3383707) (lf 1153035862406725694) (lf 46732801122309)) (node (lf 64325524332597) (lf 774706005379743774) (lf 64325524332597) (lf 64325524332597)) (node (lf 696403) (lf 950352990869733412) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 765702100767555620) (lf 16846315699) (lf 16846315699))) (node (node (lf 30239724216359) (lf 113260637044788) (lf 30239724216359) (lf 30239724216359)) (node (lf 137451504222362) (lf 7600842277067709333544) (lf 137451504222362) (lf 137451504222362)) (node (lf 1826971) (lf 1044957723055947856) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 8560081975002093977638) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8560118005452542083208) (lf 105563719991326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 565315) (lf 9371783754641110941742) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 828737102388068360) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 8560226092389193351210) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 9445561724836340236336) (lf 1335429)) (node (lf 8633913990596238000266) (lf 11275272232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 954863182198259764) (lf 5302198343) (lf 5302198343)) (node (lf 7986798631) (lf 8560172030501967134728) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476885643) (lf 3408225) (lf 9445669815625443835960) (lf 11476885643)) (node (lf 4362477615) (lf 139650862661696) (lf 4362477615) (lf 4362477615)) (node (lf 15906611405) (lf 1008911877701107776) (lf 15906611405) (lf 15906611405)) (node (lf 8523735087) (lf 8781695092272004923406) (lf 8523735087) (lf 8523735087))) (node (node (lf 1532059) (lf 13423370312) (lf 8781695128555888640080) (lf 1532059)) (node (lf 93696104730989123407855638) (lf 86869472083998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 1004399485335765034) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 9002812838871671652388) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1384489) (lf 900827140743299136) (lf 1384489) (lf 1384489)) (node (lf 35738356244511) (lf 7527172394363048755240) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 6125057697579801018376) (lf 794719) (lf 794719)) (node (lf 70927023841377) (lf 7674728331454972461094) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 8707746005082144538672) (lf 2483200005)) (node (lf 11611234469) (lf 11677368366) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614661) (lf 112158239719476) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032777) (lf 9002677718788222386190) (lf 8121032777) (lf 8121032777))) (node (node (lf 113810124955783) (lf 3285391) (lf 140746078797884) (lf 113810124955783)) (node (lf 105564995944616) (lf 139651802185806) (lf 105564995944616) (lf 105564995944616)) (node (lf 8781650092566125265038) (lf 8265069198701746569292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976881) (lf 7674638249566820237332) (lf 7449976881) (lf 7449976881))) (node (node (lf 532511) (lf 107212987334686) (lf 9445831973799331790956) (lf 532511)) (node (lf 66524816023607) (lf 7379562407478526738462) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023647) (lf 950373882396278832) (lf 2023647) (lf 2023647)) (node (lf 70926621122617) (lf 1153011673150750756) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 57727112224777) (lf 927853686511222860) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216672799) (lf 819749693805723692) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 747672308961034248) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 9002803834970951778346) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 9002839868166017318962) (lf 4765048839)) (node (lf 34637904994319) (lf 13825065012) (lf 34637904994319) (lf 34637904994319)) (node (lf 7969930299079227113608) (lf 8265006136212335362102) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 8560054940210190172174) (lf 7315742763) (lf 7315742763))) (node (node (lf 5436219401) (lf 3449251) (lf 1071986461069115452) (lf 5436219401)) (node (lf 33538930286643) (lf 7527028273677414498334) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510223433) (lf 122604673794056) (lf 6510223433) (lf 6510223433)) (node (lf 8657707057) (lf 9445831925420820168724) (lf 8657707057) (lf 8657707057))) (node (node (lf 88253503491431971867082756) (lf 107213658980392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1531963) (lf 954849990743326750) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 130856044576828) (lf 761931) (lf 761931)) (node (lf 17114816699) (lf 9445795905419894161444) (lf 17114816699) (lf 17114816699))) (node (node (lf 97318121808009) (lf 123156242071648) (lf 97318121808009) (lf 97318121808009)) (node (lf 70922862567481) (lf 1144008871808827436) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990891) (lf 792708305234821128) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 1062942977796046890) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92368171745412) (lf 3539279) (lf 101159230996536) (lf 92368171745412)) (node (lf 97318524477583) (lf 105565599039546) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162629) (lf 900822188377571386) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 936826793187835918) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1243039680132456452) (lf 3506559) (lf 1153049056546455614) (lf 1243039680132456452)) (node (lf 33538661720085) (lf 6715398556030482104350) (lf 33538661720085) (lf 33538661720085)) (node (lf 1990867) (lf 116009483075620) (lf 1990867) (lf 1990867)) (node (lf 66528306159701) (lf 8781415881189735350308) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88859811120682653817520134) (lf 10939727924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738222026797) (lf 954855485616848936) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056395) (lf 1071986467847127148) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634747998) (lf 801731997298212902) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 58827831877675) (lf 116558836432926) (lf 58827831877675) (lf 58827831877675)) (node (lf 1613893) (lf 864786794020339758) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 9002839845076273135624) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 8781695107665167712298) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 9445795908718429044778) (lf 90117)) (node (lf 90068884532267569981440010) (lf 94569274638376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117111747322053) (lf 927837188803641390) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1044909887320457224) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3490133) (lf 1071957873766400056) (lf 1138699)) (node (lf 131403384971407) (lf 123157785346106) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432139) (lf 102262903865402) (lf 14027432139) (lf 14027432139)) (node (lf 130307833233580) (lf 1152999578522845198) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3691241495) (lf 13087604776) (lf 1153055653616320574) (lf 3691241495)) (node (lf 93091568025198314593337364) (lf 7822203200455068467230) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 1062965521542905892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867061) (lf 7231916400593078714404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100616656707719) (lf 100066497855542) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738221977645) (lf 8264961092519480180776) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321741) (lf 1153052361456877678) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985967) (lf 9002839861568947552294) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597575) (lf 3522869) (lf 1062946276330930224) (lf 1597575)) (node (lf 59926672416811) (lf 100067101294636) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503777927) (lf 1008908577555300404) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 8781587002582412951560) (lf 15638257831) (lf 15638257831))) (node (node (lf 1679493) (lf 3162467) (lf 8781713129760258621496) (lf 1679493)) (node (lf 4362477609) (lf 13422788680) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 1144019866925105216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 9445795893325266255886) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627467) (lf 15033720928) (lf 9445795929609149972560) (lf 12550627467)) (node (lf 135802102669479) (lf 7822239229252087496734) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 116009885745194) (lf 974871) (lf 974871)) (node (lf 7986896951) (lf 8707691955289546227748) (lf 7986896951) (lf 7986896951))) (node (node (lf 31339370061863) (lf 107215269593152) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356146207) (lf 7600977385056530694184) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827023) (lf 738665109706276872) (lf 1827023) (lf 1827023)) (node (lf 8658083937) (lf 8707908129171172032550) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 11074084997) (lf 3277117) (lf 9445669811227397324848) (lf 11074084997)) (node (lf 15906250925) (lf 113261375242286) (lf 15906250925) (lf 15906250925)) (node (lf 128106595147913) (lf 1008922871206674484) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 7674584203072756809742) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927837190347636870) (lf 3482023) (lf 1098986069003108412) (lf 927837190347636870)) (node (lf 92487031319406406334308386) (lf 15033368672) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436465229) (lf 1144026463994871884) (lf 5436465229) (lf 5436465229)) (node (lf 8657952817) (lf 9002812830075578630164) (lf 8657952817) (lf 8657952817))) (node (node (lf 303139) (lf 954870333990141982) (lf 303139) (lf 303139)) (node (lf 11511056563710617616424) (lf 864777998195752990) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1777753) (lf 1062972119417978928) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 9445615761434799013924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97318121824421) (lf 112163273244748) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 94566321913900) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 6494019600652427411464) (lf 942187) (lf 942187)) (node (lf 141304291655872) (lf 828755794085740586) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 1098976173398392882) (lf 10134610055)) (node (lf 61027123585067) (lf 17046683700) (lf 61027123585067) (lf 61027123585067)) (node (lf 1663051) (lf 8265096208204882935862) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8560081961807954444302) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 3375485) (lf 1153055653616320572) (lf 10134659219)) (node (lf 33538661834773) (lf 756691607138664478) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573325) (lf 950349690858405902) (lf 123709085573325) (lf 123709085573325)) (node (lf 1990771) (lf 747687702258040868) (lf 1990771) (lf 1990771))) (node (node (lf 125905692598437) (lf 927848737165393964) (lf 125905692598437) (lf 125905692598437)) (node (lf 67624193450027) (lf 86869741076510) (lf 67624193450027) (lf 67624193450027)) (node (lf 1827037) (lf 140752454680636) (lf 1827037) (lf 1827037)) (node (lf 70926889558077) (lf 765703200144965670) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 101716705222793) (lf 139651063988348) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197695665) (lf 6863008546213539004462) (lf 141300197695665) (lf 141300197695665)) (node (lf 1597603) (lf 9445525674049088651272) (lf 1597603) (lf 1597603)) (node (lf 3178773) (lf 936842186350641194) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3244331) (lf 8707664940288851722288) (lf 548871)) (node (lf 102815948431499) (lf 102265856147496) (lf 102815948431499) (lf 102815948431499)) (node (lf 125907571875973) (lf 1008901982096457774) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 1152996279987961864) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 3490135) (lf 1062950674377457720) (lf 5033517067)) (node (lf 8781442908838841073806) (lf 109964048269376) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 8265060184905422045248) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307430383788) (lf 7674728318260832927758) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12282224791) (lf 1335348) (lf 8707908145663846449220) (lf 12282224791)) (node (lf 31339772796967) (lf 9371729702649489375262) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206549) (lf 950352991003951142) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434528969722038816768052) (lf 8781442902787499622436) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 127005338427527) (lf 918841538850160698) (lf 127005338427527) (lf 127005338427527)) (node (lf 11658630518499585720364) (lf 8264979106917989695528) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8389369933) (lf 7674485120582419595272) (lf 8389369933) (lf 8389369933)) (node (lf 1153061709118619870) (lf 1044926379994873894) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1335443) (lf 3506487) (lf 1044931877553029168) (lf 1335443)) (node (lf 33538393350181) (lf 112161729380396) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874309) (lf 954868679756480564) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 9003056017858387312648) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154370575) (lf 3342691) (lf 9445831945212029468728) (lf 3154370575)) (node (lf 106114751783085) (lf 123158993305676) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858300559) (lf 918844283468480584) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696983726) (lf 738671706776043540) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1302559) (lf 983107) (lf 9003074085033454960744) (lf 1302559)) (node (lf 1107986675685277862) (lf 9371765731446508404766) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1777863) (lf 1062965521945559082) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 90164114718756) (lf 16577880247) (lf 16577880247))) (node (node (lf 57728185999399) (lf 918844288233209928) (lf 57728185999399) (lf 57728185999399)) (node (lf 34638576148511) (lf 9371873823335123632168) (lf 34638576148511) (lf 34638576148511)) (node (lf 106390194929471084095537232) (lf 8707601867903835865096) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70926889590849) (lf 792726996932493354) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1613957) (lf 3277119) (lf 8781713125362212110384) (lf 1613957)) (node (lf 26941189349415) (lf 11677958190) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906181) (lf 8322482228) (lf 128107668906181) (lf 128107668906181)) (node (lf 1049465172316979368) (lf 9002749776382260445198) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288457225) (lf 3195253) (lf 1071971067906097212) (lf 3288457225)) (node (lf 133603213631667) (lf 17046683768) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223439) (lf 123153624793184) (lf 6510223439) (lf 6510223439)) (node (lf 7315726385) (lf 936830091722719252) (lf 7315726385) (lf 7315726385))) (node (node (lf 1351843) (lf 1144021518340046878) (lf 1351843) (lf 1351843)) (node (lf 11511308769138242388008) (lf 7822338308443889827870) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510288969) (lf 1044951124375568440) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 9445669804630327558180) (lf 2056315) (lf 2056315))) (node (node (lf 101716705222823) (lf 113262784872526) (lf 101716705222823) (lf 101716705222823)) (node (lf 35738356228145) (lf 819749698503360556) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 7231889363602151653384) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 8707691958588081111082) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3440973) (lf 1098976173398409266) (lf 13356032135)) (node (lf 61026049777679) (lf 112162400469046) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 9371954895824997842998) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 801718803024461838) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 1044949469739221054) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 7527046288075924013086) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159329751244) (lf 1062965520066510862) (lf 123159329751244) (lf 123159329751244)) (node (lf 16846332147) (lf 6494019616045590200356) (lf 16846332147) (lf 16846332147))) (node (node (lf 1026913085091496068) (lf 95668451344430) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102816283967642) (lf 783718697629237288) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810587) (lf 950373883738456132) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672658419772) (lf 9002776811174164250662) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6789194545579406164104) (lf 10603626526) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 17181450416) (lf 7084387489496965791790) (lf 17181450416) (lf 17181450416)) (node (lf 7852597349) (lf 8560090965708674318344) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 8560172049193664806954) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 8560118009296671146032) (lf 1106053)) (node (lf 6862972516324592599178) (lf 113260972589096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8412634141899923931268) (lf 1144009971320422446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1062924286098391048) (lf 7449944167) (lf 7449944167))) (node (node (lf 1663115) (lf 3490139) (lf 8560226100085774745656) (lf 1663115)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 8265096213702441074752) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735143) (lf 9002947934765865107470) (lf 8523735143) (lf 8523735143))) (node (node (lf 1302683) (lf 13087752250) (lf 9445795923012080205892) (lf 1302683)) (node (lf 34638307680295) (lf 927828389891833886) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 1004417077253636134) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443654372) (lf 801730897652367396) (lf 16443654372) (lf 16443654372))) (node (node (lf 8486285992611741450374) (lf 107214866939962) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11658900736126696718380) (lf 8265006128515753967656) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 14832804045) (lf 9445372551661757775880) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 1153012772662378534) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 1153018270220533808) (lf 1409359877)) (node (lf 97318390292645) (lf 11543707692) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877828) (lf 109959216431156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274569) (lf 9445795890026731372552) (lf 7047274569) (lf 7047274569))) (node (node (lf 113810124955787) (lf 3342697) (lf 129749620342844) (lf 113810124955787)) (node (lf 97318457409704) (lf 116562057658446) (lf 97318457409704) (lf 97318457409704)) (node (lf 8781650092566125297862) (lf 8265096218100487585864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976937) (lf 765693304540315668) (lf 7449976937) (lf 7449976937))) (node (node (lf 122056462254222) (lf 17046986878) (lf 9445831971600308535400) (lf 122056462254222)) (node (lf 1515577) (lf 8264979101420431556638) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 116010288382000) (lf 2023635) (lf 2023635)) (node (lf 1144050111280365750) (lf 1062939679261163556) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 57727649128485) (lf 109964249989192) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216705567) (lf 92367299215400) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764496) (lf 6272640657369000624136) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8658034785) (lf 8560081977201117233194) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3547567) (lf 9445831940813982957616) (lf 1105927)) (node (lf 34637904994343) (lf 12885426228) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035209) (lf 8264979114614571089974) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 6789167509130851991566) (lf 1925227) (lf 1925227))) (node (node (lf 5436219407) (lf 3375481) (lf 1071984262045827132) (lf 5436219407)) (node (lf 1089971177395601554) (lf 6862945487022662680606) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223437) (lf 950352988990685192) (lf 6510223437) (lf 6510223437)) (node (lf 8657903697) (lf 1153002877057728532) (lf 8657903697) (lf 8657903697))) (node (node (lf 1351717) (lf 918841537642201128) (lf 1351717) (lf 1351717)) (node (lf 12886417590) (lf 927828392979054622) (lf 12886417590) (lf 12886417590)) (node (lf 14564368585) (lf 122609505796156) (lf 14564368585) (lf 14564368585)) (node (lf 8523833403) (lf 9445777891021384646692) (lf 8523833403) (lf 8523833403))) (node (node (lf 128105521160359) (lf 1144030866671910996) (lf 128105521160359) (lf 128105521160359)) (node (lf 8657575999) (lf 927836089560449068) (lf 8657575999) (lf 8657575999)) (node (lf 1990887) (lf 8781415865796572561416) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 882798990016872490) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205152082650513412) (lf 3440975) (lf 9003074055346641010738) (lf 9740205152082650513412)) (node (lf 97318524510375) (lf 12214796342) (lf 97318524510375) (lf 97318524510375)) (node (lf 8634004080183119200394) (lf 864793391358541882) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389501005) (lf 8707691943194918322190) (lf 8389501005) (lf 8389501005))) (node (node (lf 1243022085866012676) (lf 3408255) (lf 1062977062656868414) (lf 1243022085866012676)) (node (lf 31339638464533) (lf 774706005648179230) (lf 31339638464533) (lf 31339638464533)) (node (lf 942163) (lf 1004396186398179364) (lf 942163) (lf 942163)) (node (lf 9224480056519836713138) (lf 7674611236765148987428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88858040197222780681601030) (lf 113262784528436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1126002723126591642) (lf 9371729708147047514152) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728715) (lf 1153044114113036368) (lf 1728715) (lf 1728715)) (node (lf 114852675792886373586534460) (lf 8707655927592038826022) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8560118009301034123400) (lf 109961766567966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1614019) (lf 7527136368864564609070) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 7674674271766769500168) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 8707800044979138199594) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 96761184485424) (lf 1597573)) (node (lf 8633913991695749628042) (lf 11275305000) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893181639) (lf 100063880069172) (lf 13893181639) (lf 13893181639)) (node (lf 6912794663) (lf 8707745983091911983112) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3440993) (lf 8707908139066776682552) (lf 13624500363)) (node (lf 401455) (lf 112163608428616) (lf 401455) (lf 401455)) (node (lf 8707854109071898132676) (lf 1008911877969543232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 9003056021156922195982) (lf 7449731119) (lf 7449731119))) (node (node (lf 10671579283) (lf 13691543628) (lf 9003056057440805912656) (lf 10671579283)) (node (lf 101717107957927) (lf 86869740519454) (lf 101717107957927) (lf 101717107957927)) (node (lf 974937) (lf 950357389318963242) (lf 974937) (lf 974937)) (node (lf 16443539668) (lf 9445534696641506197540) (lf 16443539668) (lf 16443539668))) (node (node (lf 26940786663461) (lf 918841539252813888) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956091) (lf 8265042157312772997160) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 6272631650169745866760) (lf 778319) (lf 778319)) (node (lf 70927023841345) (lf 8707745999584586399782) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 8560226095687728234544) (lf 4630683653)) (node (lf 130303739125925) (lf 102266258800686) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 112158508154932) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032745) (lf 6125057700878335901710) (lf 8121032745) (lf 8121032745))) (node (node (lf 113811198697607) (lf 3375473) (lf 936856480001851452) (lf 113811198697607)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 927853681746493516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8657952873) (lf 8707655917696434176020) (lf 8657952873) (lf 8657952873))) (node (node (lf 794655) (lf 864777994168983582) (lf 9445831974898843418734) (lf 794655)) (node (lf 66524279136297) (lf 7527136360068471586846) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023623) (lf 1004417077924724784) (lf 2023623) (lf 2023623)) (node (lf 66528306077753) (lf 1044925280483262500) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31339370061833) (lf 954875282128011340) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216607263) (lf 837764092583641132) (lf 69823216607263) (lf 69823216607263)) (node (lf 876645) (lf 747672309095251976) (lf 876645) (lf 876645)) (node (lf 141304358772929) (lf 9445525692740786323498) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 97860696113202) (lf 9597689991)) (node (lf 34637770743847) (lf 14227767348) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560226109437932765320) (lf 864791192335286326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 8707628892800135020558) (lf 7449960491) (lf 7449960491))) (node (node (lf 663601) (lf 3473785) (lf 1099008059235991612) (lf 663601)) (node (lf 31339638579237) (lf 7600815249972386922526) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223433) (lf 950373879711924232) (lf 6510223433) (lf 6510223433)) (node (lf 13577380159482921549904) (lf 6272640672762163413028) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 88255274414894044227608610) (lf 107213659013160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638710399027) (lf 9371900839435329765406) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007709) (lf 130856849883196) (lf 1007709) (lf 1007709)) (node (lf 16846315707) (lf 9445804912619148918820) (lf 16846315707) (lf 16846315707))) (node (node (lf 128104984289445) (lf 123158389555296) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362575921) (lf 819750793317351470) (lf 4362575921) (lf 4362575921)) (node (lf 1925315) (lf 7231916385199915925512) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 1071950177185005610) (lf 3178761) (lf 3178761)))) (node (node (node (lf 109960357789828) (lf 3375445) (lf 882806686598266936) (lf 109960357789828)) (node (lf 131403519221927) (lf 109963645616186) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 8265096210403906191418) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824868412175078228012) (lf 1044913185855340558) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14295408787) (lf 3539327) (lf 1071986461069115454) (lf 14295408787)) (node (lf 64325524299813) (lf 6862972508620426952734) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728659) (lf 122606552842276) (lf 1728659) (lf 1728659)) (node (lf 66528306159669) (lf 9445498667844487168036) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88859811120685952352403462) (lf 13087211572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723839311931) (lf 92367030222888) (lf 68723839311931) (lf 68723839311931)) (node (lf 1663131) (lf 1099008065611399276) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634616894) (lf 828753594928267302) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 90067113590792198824411146) (lf 123155906297886) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734412161093) (lf 864786794288775214) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 9445561702846107680776) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 9003056036550084984874) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 9445831937515448074282) (lf 155653)) (node (lf 102816082665643) (lf 95668786282536) (lf 102816082665643) (lf 102816082665643)) (node (lf 125907840344261) (lf 927837189072076846) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 1062924286098374664) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 3539285) (lf 1098979471933276216) (lf 2885804043)) (node (lf 131403384938639) (lf 12483231802) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 1144016568390221882) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1071934784022233102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546515) (lf 11544059948) (lf 8707800059272789360708) (lf 10671546515)) (node (lf 93091568025198314593222676) (lf 8264925058224903012382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 1062972118612672548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305913909) (lf 7674638258362913259556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 127004935774343) (lf 878307492936286266) (lf 127004935774343) (lf 127004935774343)) (node (lf 68723839311925) (lf 819747499480105000) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389402717) (lf 6051171642093026263048) (lf 8389402717) (lf 8389402717)) (node (lf 141304358953199) (lf 91263626346534) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1071953475719888944) (lf 1204363)) (node (lf 33538124898341) (lf 102266124582956) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 102262903357492) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 9002947931467330224136) (lf 16577847527) (lf 16577847527))) (node (node (lf 1679533) (lf 3195235) (lf 9003074058645175894072) (lf 1679533)) (node (lf 401449) (lf 139651399532616) (lf 401449) (lf 401449)) (node (lf 100949364644900102929432590) (lf 7600977402648716738632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452463) (lf 9003083042754686468110) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269909) (lf 15033983072) (lf 9445804936808404729936) (lf 1269909)) (node (lf 100617327796375) (lf 8264961087021922041886) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038938879508502) (lf 950367284923760682) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 8781478931584518651940) (lf 8523800631) (lf 8523800631))) (node (node (lf 26940786663433) (lf 107215269625920) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956079) (lf 8265060171711282511912) (lf 69823350956079) (lf 69823350956079)) (node (lf 2089183) (lf 738665109840494600) (lf 2089183) (lf 2089183)) (node (lf 8658083905) (lf 9003074048749571244070) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13221568645) (lf 3162431) (lf 8707908134668730171440) (lf 13221568645)) (node (lf 15906218149) (lf 116559910174766) (lf 15906218149) (lf 15906218149)) (node (lf 119311039013061) (lf 123153356161076) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474212521) (lf 8560027918612425900046) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837191354310794) (lf 3506545) (lf 1153029265336860732) (lf 927837191354310794)) (node (lf 92487031301390908245950482) (lf 15033401440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436465225) (lf 9371900865823608832078) (lf 5436465225) (lf 5436465225)) (node (lf 7449747505) (lf 828743699323617300) (lf 7449747505) (lf 7449747505))) (node (node (lf 319523) (lf 1008895937332641822) (lf 319523) (lf 319523)) (node (lf 94300641436780481776877608) (lf 9371810767442782191646) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6510288981) (lf 1071972721602969648) (lf 6510288981) (lf 6510288981)) (node (lf 113643491687329514818043960) (lf 8560226089090658467876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101716168335525) (lf 112163273277516) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356260921) (lf 1144008871808237612) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 6789167505832317108232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291655872) (lf 7231952432688632627242) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 1153019369732145202) (lf 11208351879)) (node (lf 61026049810447) (lf 102266795671606) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302231115) (lf 954863184882860086) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 8707655914397899292686) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3391869) (lf 936856480001851454) (lf 12013707411)) (node (lf 64325524299827) (lf 9371702681051725103134) (lf 64325524299827) (lf 64325524299827)) (node (lf 123709085573321) (lf 950352989393338382) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 7674593222366639472676) (lf 7852679219) (lf 7852679219))) (node (node (lf 774711505958748292) (lf 94568939749420) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 94905178124558541550665754) (lf 1144001175227400222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810643) (lf 127557509644350) (lf 1810643) (lf 1810643)) (node (lf 70926889492541) (lf 7231889380094826070054) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 128105521225897) (lf 92369580261406) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953518256) (lf 7084369475098456277038) (lf 12953518256) (lf 12953518256)) (node (lf 8929278100447367282850) (lf 6789203534629336137736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 1044928579018145834) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3260715) (lf 9002812845468741419056) (lf 155659)) (node (lf 129205167038635) (lf 105564391079976) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377247941) (lf 1008901982364893230) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 882780298319216648) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171595) (lf 3359067) (lf 1071957873766416440) (lf 1171595)) (node (lf 1071953480082866318) (lf 112163071557696) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14027432133) (lf 918839885421969472) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 8560226076996030562318) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 1597492) (lf 9003056050843736145988) (lf 12282159239)) (node (lf 34638441930791) (lf 819741997224329246) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 1004399485067329574) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 9002803831672416895012) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 127005875298439) (lf 954870335869190202) (lf 127005875298439) (lf 127005875298439)) (node (lf 95509714830349899919687724) (lf 837761897989619752) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15101305045) (lf 8707502788712033533960) (lf 15101305045) (lf 15101305045)) (node (lf 1153061709118554334) (lf 1062940778772791334) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1062946276330946608) (lf 1597587)) (node (lf 59926672416805) (lf 113261241024556) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 105561169854516) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 9445777875628221857800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301854223) (lf 3211625) (lf 107756703432764) (lf 5301854223)) (node (lf 106114751783081) (lf 13691191372) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912858267791) (lf 927851482454802504) (lf 114912858267791) (lf 114912858267791)) (node (lf 1076488969238724782) (lf 738671706910261268) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 4228112399) (lf 1597560) (lf 9445795942803289505896) (lf 4228112399)) (node (lf 1107986675685277846) (lf 7084387480700872769566) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2023641) (lf 1071972721200316458) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 882795691481989156) (lf 17114783975) (lf 17114783975))) (node (node (lf 57727112241161) (lf 927851487487967304) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705591) (lf 1008898683561574440) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345474257) (lf 8781388844198808289288) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658067553) (lf 792726997066711082) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 9003074054247129382960) (lf 11074183301)) (node (lf 34637904994347) (lf 139649654702126) (lf 34637904994347) (lf 34637904994347)) (node (lf 128106595131529) (lf 139646433427508) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 747675607495917582) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435940873) (lf 3277173) (lf 1098992666072973372) (lf 5435940873)) (node (lf 133602945163411) (lf 17046683772) (lf 133602945163411) (lf 133602945163411)) (node (lf 663631) (lf 1144037459111116896) (lf 663631) (lf 663631)) (node (lf 8657936465) (lf 1044916484390223892) (lf 8657936465) (lf 8657936465))) (node (node (lf 1368227) (lf 92362466721827) (lf 1368227) (lf 1368227)) (node (lf 106115288719529) (lf 918821193455861790) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120967257) (lf 1062965522885083192) (lf 8120967257) (lf 8120967257)) (node (lf 8523849851) (lf 8707908128071660404772) (lf 8523849851) (lf 8523849851))) (node (node (lf 97318121824393) (lf 1008922877850550356) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362592313) (lf 837764097012875308) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 7674611221371986198536) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 8781478934883053535274) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7674728338052042227762) (lf 7305658333200028598407)) (node (lf 61027123585039) (lf 113261912113206) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772262603) (lf 100063880609846) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 828740400788733966) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 3506557) (lf 1062963868517138494) (lf 1220629)) (node (lf 33538930286629) (lf 7600833264370896437278) (lf 33538930286629) (lf 33538930286629)) (node (lf 123159329751240) (lf 950352989795991572) (lf 123159329751240) (lf 123159329751240)) (node (lf 16443662515) (lf 6789167521225479897124) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026915284114751620) (lf 102265520603188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 137451504287914) (lf 6862972514117985091624) (lf 137451504287914) (lf 137451504287914)) (node (lf 1827019) (lf 1004417079266902084) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672658288700) (lf 792724797909237798) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8560118009301034123428) (lf 100066161770526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140750441873584) (lf 8264979110216524578862) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047258181) (lf 9002812823478508863496) (lf 7047258181) (lf 7047258181)) (node (lf 3178785) (lf 8707746001783609655338) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 8707691961886615994416) (lf 1138821)) (node (lf 8633913991695816810658) (lf 116559507521576) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8412670170696942895236) (lf 1144009971320455214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 1098953083654225928) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3318163) (lf 8707800052675719594040) (lf 11476787339)) (node (lf 3288719405) (lf 12885884992) (lf 3288719405) (lf 3288719405)) (node (lf 14832738501) (lf 954868682172563520) (lf 14832738501) (lf 14832738501)) (node (lf 7449927727) (lf 9445669792535699652622) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269907) (lf 12886237248) (lf 9445831951809099235396) (lf 1269907)) (node (lf 34638307581975) (lf 954849988058710046) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 1044957720237375526) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443654356) (lf 801730897786585124) (lf 16443654356) (lf 16443654356))) (node (node (lf 8486322021408760414342) (lf 102265521143866) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356244535) (lf 864783495485456424) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 666607515668217864) (lf 1810645) (lf 1810645)) (node (lf 70927023841401) (lf 1044926379994890278) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483101701) (lf 3309881) (lf 7674728336952530599984) (lf 2483101701)) (node (lf 11879686315) (lf 11543740460) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485877768) (lf 109959484866612) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032805) (lf 9445831918823750402056) (lf 8121032805) (lf 8121032805))) (node (node (lf 113811198697611) (lf 3244397) (lf 130849266188348) (lf 113811198697611)) (node (lf 105564995961004) (lf 13825409102) (lf 105564995961004) (lf 105564995961004)) (node (lf 8191291231262545068174) (lf 109959485259848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8657952877) (lf 7231889370199221420052) (lf 8657952877) (lf 8657952877))) (node (node (lf 122056462221454) (lf 17047249022) (lf 9003083094431732973676) (lf 122056462221454)) (node (lf 35737953558581) (lf 837756400431480862) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728663) (lf 122607358148656) (lf 1728663) (lf 1728663)) (node (lf 66528440295481) (lf 1071946878650122276) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 31338833158153) (lf 109964250021960) (lf 31338833158153) (lf 31338833158153)) (node (lf 34638307647519) (lf 783720896652492844) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564942040) (lf 6494001586253917896712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034753) (lf 8707655929791062081578) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 828760191998033970) (lf 2617319431)) (node (lf 26941189316623) (lf 13422362676) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 9371783759039157452854) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 765690006005432334) (lf 7449976939) (lf 7449976939))) (node (node (lf 401417) (lf 3408249) (lf 1099005860212703292) (lf 401417)) (node (lf 1089973376418857106) (lf 7084306415907579953182) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510223437) (lf 1004399483054063624) (lf 6510223437) (lf 6510223437)) (node (lf 8657903665) (lf 9003074038853966594068) (lf 8657903665) (lf 8657903665))) (node (node (lf 29140078370853) (lf 927833887449874467) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416630952) (lf 8265096195010743402526) (lf 12416630952) (lf 12416630952)) (node (lf 15101272265) (lf 129756532932668) (lf 15101272265) (lf 15101272265)) (node (lf 17114816755) (lf 8781713118765142343716) (lf 17114816755) (lf 17114816755))) (node (node (lf 128104447402121) (lf 123156242038880) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738222010417) (lf 94566322470956) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892547) (lf 9002776794681489833992) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 936842186350624810) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111943) (lf 3457359) (lf 9445795913116475555890) (lf 110512261111943)) (node (lf 97318524510351) (lf 12214829110) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 9371810782835944980538) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 78069486813198) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182981059645083369476) (lf 3441023) (lf 1071984262045827134) (lf 10182981059645083369476)) (node (lf 64325255864357) (lf 9371720695450234617886) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745107) (lf 950356289404665892) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 8560054952304818077732) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120685952419553314) (lf 116561319460916) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1126002723126591642) (lf 900812289283096616) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 1062977069569114216) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 9445525690541763067942) (lf 2089087) (lf 2089087))) (node (node (lf 8560118009301034107016) (lf 112160789856286) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630403) (lf 7600923345159537033262) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 8560117987306438590472) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 9445669807928862441514) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 882802288551755824) (lf 1138823)) (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 1144014369366392884) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 8781532959386884407304) (lf 16040927463) (lf 16040927463))) (node (node (lf 1417355) (lf 3473761) (lf 8781695115361749106744) (lf 1417355)) (node (lf 3288703017) (lf 116561655005256) (lf 3288703017) (lf 3288703017)) (node (lf 61028331806735) (lf 9371954901322555981888) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 9445777878926756741134) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671579275) (lf 13691805772) (lf 9445777915210640457808) (lf 10671579275)) (node (lf 101717107957911) (lf 1144001175226843166) (lf 101717107957911) (lf 101717107957911)) (node (lf 729111) (lf 950360687853895722) (lf 729111) (lf 729111)) (node (lf 8523817079) (lf 828752495416639524) (lf 8523817079) (lf 8523817079))) (node (node (lf 31338833174565) (lf 954870336271843392) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356211759) (lf 900812292504485928) (lf 35738356211759) (lf 35738356211759)) (node (lf 1040479) (lf 6493992579054663139336) (lf 1040479) (lf 1040479)) (node (lf 8658083961) (lf 8560226090190170095654) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 8707800048277673082928) (lf 4630814725)) (node (lf 15906218155) (lf 105564793733166) (lf 15906218155) (lf 15906218155)) (node (lf 110514274869385) (lf 1144026463994478644) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 6272631653468280750094) (lf 7047028777) (lf 7047028777))) (node (node (lf 113811198828687) (lf 3408241) (lf 1044942872669356092) (lf 113811198828687)) (node (lf 32439284441139) (lf 14228062292) (lf 32439284441139) (lf 32439284441139)) (node (lf 1712209) (lf 954875279242330188) (lf 1712209) (lf 1712209)) (node (lf 7449944145) (lf 6789203541226405904404) (lf 7449944145) (lf 7449944145))) (node (node (lf 6510092319) (lf 864777994370547742) (lf 6510092319) (lf 6510092319)) (node (lf 66524816023605) (lf 7600923336363444011038) (lf 66524816023605) (lf 66524816023605)) (node (lf 1630359) (lf 1044951123838697520) (lf 1630359) (lf 1630359)) (node (lf 70926621024313) (lf 1062939679261179940) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 57728186064937) (lf 954875284275494988) (lf 57728186064937) (lf 57728186064937)) (node (lf 96111964126363120197550110) (lf 864785690750517292) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 942181) (lf 7674593206973476683784) (lf 942181) (lf 942181)) (node (lf 17249059040) (lf 801734196187250730) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 882803388063383602) (lf 10134560903)) (node (lf 25841409253391) (lf 15033172020) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 9371810780636921724982) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7181262891) (lf 8781415869095107444750) (lf 7181262891) (lf 7181262891))) (node (node (lf 1225023082331226120) (lf 3506553) (lf 1153051255569743932) (lf 1225023082331226120)) (node (lf 31339638579221) (lf 7822176178857304195102) (lf 31339638579221) (lf 31339638579221)) (node (lf 663625) (lf 1004417075240370184) (lf 663625) (lf 663625)) (node (lf 13577380159482921353264) (lf 6494001601647080685604) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 88255274378863047984037892) (lf 1144021519011135528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638710399019) (lf 1008893186003435550) (lf 34638710399019) (lf 34638710399019)) (node (lf 761883) (lf 140746078969916) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 9445831934216913190948) (lf 16846250171) (lf 16846250171))) (node (node (lf 101716168319113) (lf 1144037461594194016) (lf 101716168319113) (lf 101716168319113)) (node (lf 4362543153) (lf 927837185984856110) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 7674638242969750470664) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 1098971775351881770) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900812293645844612) (lf 3391829) (lf 936849882932019256) (lf 900812293645844612)) (node (lf 131403519221903) (lf 112162668904506) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124497688531386436) (lf 1008908579166224442) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307900154029) (lf 1062927584633257998) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295408773) (lf 10940039198) (lf 1099008059235991614) (lf 14295408773)) (node (lf 64325524299797) (lf 7084333437505344225310) (lf 64325524299797) (lf 64325524299797)) (node (lf 1744981) (lf 950373881590972452) (lf 1744981) (lf 1744981)) (node (lf 64329148440629) (lf 6789194542823244169252) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 100617059377319) (lf 10939760692) (lf 100617059377319) (lf 100617059377319)) (node (lf 33539064504365) (lf 92367298658344) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056347) (lf 1153051261139943532) (lf 2056347) (lf 2056347)) (node (lf 115457138711704186097745982) (lf 828753595062485030) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 90068884532267570048622626) (lf 10604183582) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681079912863791333380) (lf 9371810776238875213870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 74770951929864) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 9445777894319919530026) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 6789203556619568693296) (lf 90119)) (node (lf 96218878664843) (lf 11274715176) (lf 96218878664843) (lf 96218878664843)) (node (lf 125908377215173) (lf 954858786836348974) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 1071931485487333384) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033287691) (lf 3359063) (lf 1153022668267028536) (lf 5033287691)) (node (lf 792729753094504590) (lf 12483264570) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 13758980293) (lf 8265042170506912530496) (lf 13758980293) (lf 13758980293)) (node (lf 130307833036972) (lf 1098956382189109262) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12282159251) (lf 13087637548) (lf 9002947964452679057476) (lf 12282159251)) (node (lf 1499191) (lf 783713204634501150) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 1153037514090479652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329169461) (lf 8560081973902582349860) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100617059360903) (lf 900822190994817082) (lf 100617059360903) (lf 100617059360903)) (node (lf 68723839311917) (lf 9371765736944066543656) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241820749) (lf 6272532570977943535624) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889967) (lf 882796790993616934) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1098975073886765104) (lf 1335435)) (node (lf 59926403964965) (lf 105564659515436) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 918839882200645684) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 9445669789237164769288) (lf 16040911015) (lf 16040911015))) (node (node (lf 112161729888388) (lf 3228003) (lf 9445795916415010439224) (lf 112161729888388)) (node (lf 532529) (lf 113263388508236) (lf 532529) (lf 532529)) (node (lf 114912858300615) (lf 8265060189303468556360) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773255855) (lf 6567779561946705330196) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1810581) (lf 983075) (lf 9445831958406169002064) (lf 1810581)) (node (lf 135801968418983) (lf 819742001653530654) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777875) (lf 950373881993625642) (lf 1777875) (lf 1777875)) (node (lf 7986798647) (lf 9002839860469435924516) (lf 7986798647) (lf 7986798647))) (node (node (lf 57727649128487) (lf 1144019866924613667) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823350956063) (lf 918826691282436136) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 7674584199774221926408) (lf 1826975) (lf 1826975)) (node (lf 8658067577) (lf 9445795906519405789222) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1220741) (lf 3211583) (lf 8781695110963702595632) (lf 1220741)) (node (lf 1062946280693907620) (lf 123156980039726) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035269) (lf 123153624596532) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 8707601871202370748430) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 927837191354310790) (lf 3359091) (lf 1044949469739221052) (lf 927837191354310790)) (node (lf 92487031319405306755432466) (lf 139653010145376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465225) (lf 1144027563506499662) (lf 5436465225) (lf 5436465225)) (node (lf 8657936489) (lf 9002839851673342902292) (lf 8657936489) (lf 8657936489))) (node (node (lf 352291) (lf 1008913529518686238) (lf 352291) (lf 352291)) (node (lf 11511308765289750364200) (lf 900806794946347038) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 5973385289) (lf 1153037514895786032) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 8707800041680603316260) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 92919941079177) (lf 1144026468625399884) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356260913) (lf 6863008545114027376684) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892581) (lf 765686707470549000) (lf 1892581) (lf 1892581)) (node (lf 17248813248) (lf 7674674290458467172394) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 1062947375842574386) (lf 13355835527)) (node (lf 34637770711055) (lf 105565330604086) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181279307) (lf 1008906380142968886) (lf 7181279307) (lf 7181279307)) (node (lf 16846282987) (lf 9002803819577788989454) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013723795) (lf 3416479) (lf 1044942872669356094) (lf 12013723795)) (node (lf 29140480991253) (lf 6420241643651337650206) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 116008006680590) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395719213236274) (lf 8560036937906308562980) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1026915284316102818) (lf 107213927448620) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 102816351084699) (lf 1144001175227432990) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 129756532932670) (lf 1810635) (lf 1810635)) (node (lf 68727329366077) (lf 8560054953404329705510) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104984289417) (lf 94568603549726) (lf 128104984289417) (lf 128104984289417)) (node (lf 140750441873584) (lf 7822239238048180518958) (lf 140750441873584) (lf 140750441873584)) (node (lf 1876069) (lf 801715504489578504) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 1062942977796063274) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3326251) (lf 828759092486406192) (lf 548883)) (node (lf 102816082649227) (lf 109962437656616) (lf 102816082649227) (lf 102816082649227)) (node (lf 8412670172896167502018) (lf 9371954891426951331886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 936823494652968968) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1269899) (lf 3391835) (lf 8707746009480191049784) (lf 1269899)) (node (lf 1071953480082833550) (lf 113262583201856) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832771277) (lf 927847084676726848) (lf 14832771277) (lf 14832771277)) (node (lf 8523735147) (lf 8707800029585975410702) (lf 8523735147) (lf 8523735147))) (node (node (lf 819742003734659206) (lf 13087719478) (lf 9445777908613570691140) (lf 819742003734659206)) (node (lf 31339772698647) (lf 837756396002246686) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 122606687060006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676557187076642734132) (lf 9445525689442251440164) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 6715398561535624495238) (lf 1008908582051905594) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11658900736126696767532) (lf 9371783751342576058408) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15101305037) (lf 8781289765007005958152) (lf 15101305037) (lf 15101305037)) (node (lf 1153061708850118878) (lf 1071947978161750054) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 1071953475719905328) (lf 7158066364012550996100)) (node (lf 59927477755949) (lf 116559775957036) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259970569) (lf 105561438289972) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 8781713103371979554824) (lf 1908841) (lf 1908841))) (node (node (lf 5301985295) (lf 3260777) (lf 114354578505788) (lf 5301985295)) (node (lf 106114751766697) (lf 13691224140) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967695) (lf 927851482723237960) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696787118) (lf 9002749779680795328532) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 86441664369572064459407374) (lf 1335420) (lf 9003083092232709718120) (lf 86441664369572064459407374)) (node (lf 1107986675685179542) (lf 7600896314765679738910) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1777815) (lf 1098994318964588586) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 936838887815741476) (lf 17114783927) (lf 17114783927))) (node (node (lf 31339370061861) (lf 954873085252239432) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638576082975) (lf 1008898683830009896) (lf 34638576082975) (lf 34638576082975)) (node (lf 141302345441489) (lf 9002749773083725561864) (lf 141302345441489) (lf 141302345441489)) (node (lf 8658067521) (lf 7231916403891613597738) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 9445795912016963928112) (lf 13221666949)) (node (lf 26941189349391) (lf 12214255668) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668971721) (lf 139646433460276) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541313192) (lf 8707610878401625505806) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 401423) (lf 3309941) (lf 1153035862406725692) (lf 401423)) (node (lf 837769598262853778) (lf 6420223629252828135454) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436448841) (lf 139646433460344) (lf 5436448841) (lf 5436448841)) (node (lf 8657936433) (lf 1062930883168141332) (lf 8657936433) (lf 8657936433))) (node (node (lf 1400995) (lf 900812289282998307) (lf 1400995) (lf 1400995)) (node (lf 105565532897448) (lf 918821193724297246) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901705) (lf 1071972722139840568) (lf 8120901705) (lf 8120901705)) (node (lf 8389615731) (lf 8781695104366632828964) (lf 8389615731) (lf 8389615731))) (node (node (lf 128104984289447) (lf 116561319755860) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362592305) (lf 8265060173910305767468) (lf 4362592305) (lf 4362592305)) (node (lf 1876131) (lf 8560054936911655288840) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 9445561721537805353002) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3490125) (lf 8560226096787239862322) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 116560447045686) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 1144014369366966326) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 828740400922951694) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801122323) (lf 3359103) (lf 1071971067906097214) (lf 46732801122323)) (node (lf 33538930286613) (lf 7822194193255813709854) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159329734856) (lf 1004393987374891044) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880243) (lf 765702100633337892) (lf 16577880243) (lf 16577880243))) (node (node (lf 1368103) (lf 105564055535668) (lf 1368103) (lf 1368103)) (node (lf 137451504287898) (lf 7379481348182792060968) (lf 137451504287898) (lf 137451504287898)) (node (lf 2056415) (lf 1044951125986181200) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672121417788) (lf 7674638259462424887334) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8560081976655523119240) (lf 102265185058846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140750441873584) (lf 837765196524503086) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047258149) (lf 828737102253850632) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 9002893906963499352106) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 8781478938181588418608) (lf 1204357)) (node (lf 8633859947400709554314) (lf 123156577386536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172895966150788) (lf 837769590141796404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 7674728314962298044424) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3375457) (lf 9002947957855609290808) (lf 13624270987)) (node (lf 3288719401) (lf 12885917760) (lf 3288719401) (lf 3288719401)) (node (lf 15906480325) (lf 954868682440998976) (lf 15906480325) (lf 15906480325)) (node (lf 8523735119) (lf 8707908115977032499214) (lf 8523735119) (lf 8523735119))) (node (node (lf 1269899) (lf 13087801408) (lf 8707908152260916215888) (lf 1269899)) (node (lf 93694038668630720082395158) (lf 1008893184392462366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 950356289807319082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615636) (lf 8707664933691781955620) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8486322024707295297670) (lf 107214866972730) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356244527) (lf 864783495753891880) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810637) (lf 7674512142180183867400) (lf 1810637) (lf 1810637)) (node (lf 8658083965) (lf 1071947978161766438) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 8560172052492199690288) (lf 4630585349)) (node (lf 130304007577771) (lf 139649520484396) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485861384) (lf 1008918473160097844) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258185) (lf 666610814203101198) (lf 7047258185) (lf 7047258185))) (node (node (lf 96217938911367) (lf 3342701) (lf 134148203724860) (lf 96217938911367)) (node (lf 105564995961000) (lf 13825441870) (lf 105564995961000) (lf 105564995961000)) (node (lf 8781650092566125297806) (lf 1144024264971583560) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449976913) (lf 792714902304587796) (lf 7449976913) (lf 7449976913))) (node (node (lf 999886538786652302) (lf 89620801290270) (lf 9445804952201567518828) (lf 999886538786652302)) (node (lf 66524279136309) (lf 9371783745845017919518) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827015) (lf 116010288398384) (lf 1827015) (lf 1827015)) (node (lf 70926621122665) (lf 1098968476816998436) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 57728185999397) (lf 1144024269602144328) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216672815) (lf 9371729710346070769708) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564942032) (lf 6789149491433807593480) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926620958785) (lf 8781442906086034505770) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 8707691962986127622194) (lf 2617368583)) (node (lf 61026184060967) (lf 13690830900) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769540) (lf 7600923349557583544374) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742795) (lf 7674611224670521081870) (lf 7315742795) (lf 7315742795))) (node (node (lf 663561) (lf 3424633) (lf 1153049056546455612) (lf 663561)) (node (lf 8929061901273685835922) (lf 7379454321087469649950) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 663629) (lf 116007604027400) (lf 663629) (lf 663629)) (node (lf 7047094321) (lf 9445795896623801139220) (lf 7047094321) (lf 7047094321))) (node (node (lf 55528894308389) (lf 954870334661230632) (lf 55528894308389) (lf 55528894308389)) (node (lf 12886417576) (lf 954849990474891294) (lf 12886417576) (lf 12886417576)) (node (lf 778333) (lf 129757338239036) (lf 778333) (lf 778333)) (node (lf 17114816747) (lf 9003074047650059616292) (lf 17114816747) (lf 17114816747))) (node (node (lf 101716705222821) (lf 123158389522528) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362575929) (lf 1144008871808794668) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 6789194527430081380360) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 1044928579018129450) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111941) (lf 3490127) (lf 9445831941913494585394) (lf 110512261111941)) (node (lf 131403519221931) (lf 139650191573046) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551710789) (lf 8265042167208377647162) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315497005) (lf 882783596854083598) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182981059645083369476) (lf 3473791) (lf 1099005860212703294) (lf 10182981059645083369476)) (node (lf 64325255864341) (lf 783713200071098398) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728707) (lf 1004399484933111844) (lf 1728707) (lf 1728707)) (node (lf 68727597867123) (lf 8707628904894762926116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88859811084653856798556166) (lf 123156241842228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738222026805) (lf 927833887449972776) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728667) (lf 1071984268823871592) (lf 1728667) (lf 1728667)) (node (lf 70927023726655) (lf 801731997163995174) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1400875) (lf 113260301500446) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 8265006131814288850990) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 8707691939896383438856) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 8707908131370195288106) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 936845484885508144) (lf 1204359)) (node (lf 26941055131685) (lf 95669054717996) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512007) (lf 864793387331960884) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 8560226073697495678984) (lf 16577798375) (lf 16577798375))) (node (node (lf 1679499) (lf 3490145) (lf 9003056044246666379320) (lf 1679499)) (node (lf 4362477613) (lf 123158724870216) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465414) (lf 105561438748736) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485263) (lf 8781713106670514438158) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12550660251) (lf 13826023502) (lf 8781713142954398154832) (lf 12550660251)) (node (lf 135802102669491) (lf 6863008537417445982238) (lf 135802102669491) (lf 135802102669491)) (node (lf 680007) (lf 116009885728810) (lf 680007) (lf 680007)) (node (lf 8121147447) (lf 7674674287159932289060) (lf 8121147447) (lf 8121147447))) (node (node (lf 22542605918217) (lf 1008911880586788928) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356211743) (lf 900812292772921384) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 6567779555349635563528) (lf 778271) (lf 778271)) (node (lf 70927023808609) (lf 8707800042780114944038) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1122437) (lf 3178813) (lf 8781587024572645507120) (lf 1122437)) (node (lf 11879686309) (lf 109962840309806) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035271) (lf 954876376337989684) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 6789140487533087719438) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 783713206178758790) (lf 3441009) (lf 1062957271447273532) (lf 783713206178758790)) (node (lf 63225610018867) (lf 14228095060) (lf 63225610018867) (lf 63225610018867)) (node (lf 53331750412365) (lf 1008918475039309900) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944113) (lf 801722101559345172) (lf 7449944113) (lf 7449944113))) (node (node (lf 794689) (lf 900827138461597726) (lf 794689) (lf 794689)) (node (lf 66524279119913) (lf 7822284265248361283614) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023575) (lf 1044957720908464176) (lf 2023575) (lf 2023575)) (node (lf 113643749955258445950943320) (lf 1098968476817014820) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 57727649128457) (lf 1008918477656555596) (lf 57727649128457) (lf 57727649128457)) (node (lf 96114251527134608856891438) (lf 918828887084269612) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 876647) (lf 8560036922513145774088) (lf 876647) (lf 876647)) (node (lf 17249059008) (lf 8707664936990316838954) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 11208302727) (lf 3375433) (lf 1044932977064640562) (lf 11208302727)) (node (lf 61026049810471) (lf 983092) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 8265042165009354391606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 792711603769704462) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3187075) (lf 1099009158747635772) (lf 1204243)) (node (lf 64325255864371) (lf 8264898036627138740254) (lf 64325255864371) (lf 64325255864371)) (node (lf 794705) (lf 1044957718224109576) (lf 794705) (lf 794705)) (node (lf 13577380159482652917808) (lf 6789149506826970382372) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 88255274414891845003001860) (lf 900827139401121836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 33539064487979) (lf 1008893186271871006) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007691) (lf 140751649374268) (lf 1007691) (lf 1007691)) (node (lf 1144052310303654074) (lf 6494019617145101828134) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 128105521160357) (lf 13087244408) (lf 128105521160357) (lf 128105521160357)) (node (lf 70922862534705) (lf 954858784151732270) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990851) (lf 8560081958509419560968) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 1153014971685634090) (lf 3326217) (lf 3326217)))) (node (node (node (lf 109962438189190) (lf 3424597) (lf 1044936275599523896) (lf 109962438189190)) (node (lf 96218744414351) (lf 113262180548666) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285802504266) (lf 1008908579434659898) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 130307497500845) (lf 1071934784022216718) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 116558232961156) (lf 13087522846) (lf 1153051255569743934) (lf 116558232961156)) (node (lf 64324987297813) (lf 7527055295275178770462) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1004417077119418404) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867109) (lf 792723698397610020) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 96218610196615) (lf 13087244340) (lf 96218610196615) (lf 96218610196615)) (node (lf 68723570860085) (lf 1144006672784982056) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956932425629850) (lf 1153051261945249900) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711701987074490430) (lf 8560118003799113007142) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 90068884478223274941366282) (lf 10604216350) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 918829989817319470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 882780298319200264) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 8781713122063677227050) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p33691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x466e024816a8bd31874324400ba33637a48ea91f50472002a15fc17700ae362a005d1f523e2077c70f81c51b7a18548f7919b1bd206646e691d323a20afc40487cb0ffa05dc00591f71c4217a48f951f7848a47d6024919b1bd2052c0b6860b1c4a0b9470047cf8f9e1ffa8f9d1e30cb2203c455c5c50fae22aa8f8c21d23b147be8cd8de901ea47bc70e81c523ab47546f951ef849203d46ee814b23aa37cc0e28dbd04ae09547118d8b0cd602548efc239042d475616c8e00a33703d46ee814b23aa365c02691df02da1804303919b1c3d47b61178e00a3c719640fe51dfa3aa365c072804d033203d40a591df1b9a478c8f68df3038a077c8e98dbd1c3a387c18391d10c2a44fc40485df0eb61f2c3fe817700a600bc0918370a3db47546cb814b23da44fc37691bfa37e38928f6d1e302c60b2c70082f10e2638928f5c68123d31984331857ea3cf1efc71351d1843a47428f2c65f0d55478e8ef91d51b2e03940a591af059e389418391d3237e37ca8e9cdcd043a066407a91d2a3bf47546cb80e501ea37740a5823b1c0238848ef91af059e389417887671be60d3470783c718e5477e11d8e211c02058c07a8ddd06d20d9c102820b041a477c3768e2505e237cc0ef91e18d96387a8efc0f51bba380470783c71c42052c89f84231c4a0bc43b38df3038a0d346de825317f5108e0a5913f1c1e03940268cdb19ba108c0c683f70afe142c38c418d8bca00bc0c685e5005e1cc48eec10d065d108e0a5913f01ca013407a8ddd19b633740e2834d063a0c7c6de80ff04a614244b485410bca108c01751d5a3aa476e41a860b1c4a0bf470051d983be387c07a8ddd233b467441a51d78296182c376816d002e0b4a8eac1631c020bf48d651d3838a077c6de8e1d1c3e18540ba87fd0f9620248e8c1fd0cb246ee1228e20a35b38948d0c6ed0e2503d60a5823f235a37cc8dd8d9701ea0bdc8d051cf8ffa4736470880881eb03d48e4c1c32391472e1398214a39308fc8e3c14b02cb01240b251a19c4a182c3f3517d81c20b02465c25b11963732570c11906dd232e124826904ce4682464c60b106922be0a5816c81eb03d4712860b047e20d60a587e7809205b207acdbd01ea08fc8d68df30fa30c34707470f87e60144306841285630fcc028860d082903d66de91bb1b2e08fc8d68df301ea06640ed8e1f0bd61cec30a82b109fa13fc70b83f300a2183420a84250c8222bc3e8883310690ac66de823f02960ac470b805122f90ac68dd8d9700760fe41f880f503b6387c30a823f235a37cc39d85eb0332051415887c90ff605d441a88310f96215c46583ff0fce1c3a41ac3471be51f9e11f91ad1be61cec3f38e210cea2f023f3c6070d06197c3328ae085630fc42f5885511921004158870e81eb46ec6cb823f235a37cc8d48e1707e217d401d84ff238e387c39d91c90e1e03d43fd87c910aa1004158c4750ce61a1c71040f59be606ac30a814502ea118412480091b2e37cc15883c3068a20d407a87d58faa1f9a8e4c1ab0c2a051446488cb0f921f2c3fd883102ea0d1412483c30561471e11f91c5829618040b351c391be201a8ddc23f029601348dd8e210c0e05b28e0c7fd237b238440b51bb809a08fc8d68df3029605b43058e25237637348de91bf85e238028dece251c021d9c1148bc2a37708fc0a5804d02da180470f91450122085c13b91b98d66388a8dbc01d042d46d6297832ea367154c8d8c5950a2521664688858a35f1bb416a51ad8092075c8d5c14b02c946a60a580510c1a05a28d3c8d10fe54696337809b0431468e3e788a70b8946866c58e23012a467e3358216a33b181c8cdc6cb1c41466616782d1002e172c0b6468b8b1a15442d946878d0e172434547e9828e015c12e8176818f23c43f440c5818a007406351959b4e380417c8d96994b137426b84cd194944d689a9194a32f054408a811905a944d689a912b0d6a44ca8cad135225d464e2678639222d44ee02a861502ed44d689a86c70d6644ea89ad1350d7644e25a3c09b0afd2b5e2fe871090a3235c46c88508ca3194456b863b168d464646d88659186219270ecdbd1bba092c6e64ae195c2097c711842b1c392b866e6842b1b95194631e863915c1193e32885c70c9d463e2d084f50aa215028c6c1a7033636a28b1c5a109c611ac25a444b8b46458a21dc44b087615028c5c66b0d5946263368216a30f461c36b86d12135461e80986c9202946163ae875b0bc9460e08e802e88c318540bc445b88c214ac22d518187e614343048416a2ff052c8bec60d02d945ee12480ab22ed45e633486670afd45de4f480af13ed45d608a8117005d45ce44c917191ce21f28b7c8e7113145b623884baa2d7052c0a681f090ef16942a087810afd1f663ec8876a2d3168c20d846b09c212d28b3c20505520a328b2c5a109ca458e20d84b8a2c3106c2d084e50969457e3ac878ca2bb1684273858f0b611ac6335821a8d5f1ac42e886ae86db084c10b81190cda19bc2bf436b86da15f41b5515b820a046c09b51598d3e1a840615157850a065a8aac5fd0c8d454e08f8130a2a30af418c514f8d7a1adc868514d822604c28a5ca9514e60cd452f51499c46388435c8ddc811f023c049857ea28f00f401b8daaa28b17742e49143809a05b28a0c14704c60d740fe513f81ca0b4a89ec14302b9) (ReplayFast.packedGroup 6 0x369c2e986270c46388c70f85ef244d487e1ac8065243e362a905cddd116e476412c82811c46452435f8e1f23ef17ec0e991f684b30c6c0a882592446063c0cb81d30c4e482c70f522782a2002c6d38143043e094432d81fd101623443f9815d007244fc6cb52238636054400f82d284b30d6418d815119ba174c0cb806900ca362c90f8dcd06ce1f2c707813704b204b457b521f8016369c0a1824f043e02140fd880b11a21fcc90f51d9916e0c6c0a89223244e174c8ec8196a44f054418d82d0a44722dc18d8151244e47649115227916e0c6c0a885d305a1488e6ee88b7063648640a8819503a6489c6e691d19c02002c6d3821f063605448e887ef11be201c91180851b16455c7118e0f2283196c8a052279c3e377445b92258502482a911c00b1b4e1f5c90a521982a2092490c801d004a065c2e982d6a43309240a89223032e007c03282d71b1617641279218a44709242e886270436388c1288dcc916f37746de88b704a6383a45bcddd116e237c3f7921f9c0247460058da7028608ac8f68e250dda474471085f302b605748ca803d1c2e18242868716a3a3054437691d10016369c0a18cdb19ba180c8fa815902ba46542fc85ef227e385c70f831f07e6013c286843b082947d6301800b1b4e00c401e80391c2e365c1f9850d23e947b60a185f705f6056a45bcdbd1bba22dc42288070ff605440058da702860c1c8f681730c2216fc30b8e0f000e015c7118d8b23a607fc6e6866b0506025410d83591c020f1c1df87750d55474e00592211b4d22de6de8ddd02a2002c6d388b7059e0b4c2e585d90dda3894910800b1b4e17dc1ac8143243e373470082fb02b61fcc468884123a6388411e8682a43f201c3fd81fd03f616fc0038176a3a70d647078e01078e1d9c1c648b79bba05440058da70286009400b802d01be03a40728d97007222dc90f82d10b96176437186f10dda38942fb82ff02be1fcc3fa88d1117222d43f288cd244638040058da705fe17dc9128e210ece474c33d52258016369c17f803919b6337407b84fd09fe385c2428416a447002c6d3821d043e08646e6521f8016369c90f92218456380290fc3590016369c6cb80390286383c7009195078e48740ac48b78016369c0728d970072201c3fd8dbd1bba050c2dd85bf02ee001c02b8d8b116e0d647078e01232a08ac1e3815f243b1fcc468921b90820e2a90ac143043e07ea45bc0251bba054490a88b71c4148563298659242a486610d8dcc916f002c6d381430ca6485c6e6821f116e07ea90bc23d0431485632c86551b9a0a0c71151ed8016369c0a18307063636f40cd8174a3b3007c16751d1863a039c16951bb8bfa46828d6c5530a8146760058da70bce17dc8d651818c46002c6d3814302c205642f38c358332192241ac50d0e3520be03581948fcf013c8c047cb829a002c6d38e01232a0b8417d8de91c4a0c6c07ac6ed227d002e07a8ddd186a002c0e48e1f0f961b2c8dd4123811a02fa090c123024200ba3e5c0f51bba30d400581c9233a387a0b6c65f0d05002e61a80f50016077c70f8ddd0d9638841228c3523b2002e0058df30fce03d470e8dbd1b9a051c61a81991c1e0c340ba87fd0f9620240b691d106ba38023e8c60110691f2600381fe801737cc6de87d1186a05b46de80f50fce38746e681470332002c00381730ffa1f2c70088090fae4742005ce0f0fce03d470e8dcd028e30d40cc91ed0b7e07fc40387c9105e37cc0058ddd07960d0a0b6c04901ea30d40a581f30c0205b2909c5250e86221c47888d2a423202c3e787e8a41f196c71152098bb21aaa5dcc27f00ca085c2e881968fcf08e40a58bb90c021f9a5e0c6650d052ee69078239241237cc8f68c35001603d470f81f302fa383c5dc83091bd2475c712873b1781483e11c80f50296024410b86650cd64522906c6ed1c49482661a920903be387c07a8ddd24171afc7115209986a077c70f80f51bba19ac11c86cb1c42481e3038682a3bf19ac0a580950506477a8f6c0f51bba480c30391ed1c4148161248145061a05d40b9861700ae388c1418d8aa407087441a5201819e362a8ffc4fd09fe385c8fec3f323eb125c20b514387e217d427f84008927052c8a14485892612142bf4c35809230d2467c8df10291f561ae838a8e1b1c3407b87d5119d474e386847523e905ae0a5860102d530d670091d31c4a002c0a591d502d618043038e1f08b638843b38b7d186a18fc62551fb829605aa8fcc8070f9220fc1c551f78c4619228fac4fd09fe105c70b51f380ce15028f8c3f3082d47be30e864aa3c322e446651db80ca064a8dfc0950d61466e3118e1e8417182c0b3c14b02cd002e8cd88c92336082c0058e251c021f5c17e8dcd1b2e4514105800b06b2052c0488218a333052c8cc519b8416002c11c8dcd116f38043ebc35d1c1d108e07291ae87ab1f5c45b420d91be1fea105c0f51bba052c0a28147029236f46e68de9233607146f991bf02c6380417782f107aa365c71280e5235e1bb4105820d040a0da41b38422a37f05146de919b038a37cc0a591db1b2e01340b6860b237d466e0a3919b1b9905960a58164a33708e48e34165843a0592005c00b0296466c303816b009a38046cb82fd05c638948d08de8a337002c0a5919b1c4203d46ee860123c147560a580510c1a05aa8e9c14b0c16)) (q (ReplayFast.packedGroup 6 0x454c1f18e27063e0da43c5922d025a362c13a9195176e19ac8ce522d95ce2bd413b919d8eee388a8cac09524592ed670082bf0016369c66d8cdd043a08c41128e211b9a0d9c1b487cb916a1a1a242ce0107220c6c6de8e0f057e0c1c12c81510016369c0a18cdb19ba12146cb9195007248d46e6836706d22ed43e5821d0462232c7108091116a199410b827704ea388c6c586170d0a015c2fd817b1c3e1fec0d088df0fde057a3e5d2351b9a1f2c3f788df0ff6002c6d38143233a387c0d0861502ea08d44654bb58016369c2f78bb48f97002c6d38d9700721f2a91ac00b1b4e365c01c8e010286089492188df0fde1f2a242c2592472090c91c8e01057e002c6d38cdb19ba48f470b84851b9a089466e8cdb04b20afc91c923d1c2e12146e6815107220c6c6de8e0f1196380418383590016369c0a1924311be1fbc91a87cb8f962ed291ac00b1b4e050c00181fb1012125c470884724691216302836706d219942428688a47b48e47008391063636f470782bf05960c1c0058da702860fe42fc803d247e3734112923d0fde237c921c7fb100e476291ece010016369c0a1816102ba1f2c17d81991c3e38942fd923ca483002c6d38225028645040fd8e23010a09f46c5523fa4720afc66d8cdd06ce0da445a8047246d48e691c8e20a47716fc0bd52399c02002c6d3823107220c6c6de8e0f057e0d6412c8143247623444059239046a373412d91e2a47b1c5c324864f0a12188422c523b87220c6c6de82bf059609643ff8e010016369c1188e0f060e0d640a18cdd247208d46e691d9100e237c41f811906e21d641e4838b071e0bec3b28e251c4e1f043458714a473002c6d382311c1e0f2451352378122029a91ac047014e02346c583c9245704b41de4bb5a33a387a1c8c00b1b4e2ed471083910e1708c47004391976a38840058da70e1648cc71285f7057e0d640a18e0124561d9c1c88bb51c42096491a82351b9a196438592331c4a38043b3922b0016369c2fb82bf06b2050c00182011016201c46888df0fe620fc0ad838d03320f0c1a85235976a388438592331c4a38049158767178548c68e187ee976b0afc9188119176948ce0a886ed05a548c6385922f82a21bc41694bb599b6337445a8bb490b7225442d522d84ea085a5dac25904862ed2915c1510016369c17d920d05a548a62fd8680a44f08343f747cb8016369c2f781430f9546fe0a885cb05a50e460b087f311a221041c847cb82c205743e58416976b1c2c0a882d30b961764344470b804a005c074870b1c02087415f800b1b4e336c66e8225046237347108369014e22d624484990afd1c2e072800b232a09640a8835306aa072c15682af1c1e36f44658bb4882f06846de43938c061c4a15fd22704b2002c6d382bf07860f8c7008e27082e387c0f2870b063a0c7c8dd8e2505f60e4a386c5fd0e250e4e0058da70286336c66e85f70ec60e4c42088d10fe6058401e864f0876385a385ce0102a2002c6d382d1059e1b8c37680df01d203947128d97232a17dc3b18039116a1c3220bc259057e0f8c7138e01244e0544005841705a20b3c37680e51c4a365c8ca87370e15105e0058da70bde3804707922702a2050c183831b1b7a18540d084170fde237c3fd8807237e05e48ec80571b9a02546c544178016369c0a1815b082e05728dfc00b1b4e050c3fd880702ea476412482691b9a1ac471142bfa44e05440058da702860d4c183831b1c1e36f415f84172452387c2f78615034205743f788df0ff605e40ba80570492096c1348d8b1b9a46fc711522984b246760f28356882f05440058da70072365c07291af1c020bec71242bf86a60c6c6de8e0f063e0c74183922704b205440058da70286336c66e82bf05aa46bc2e585df0de238942fb841702c2056c018803d0072068470b8d971c3e10ec093812508261186243857e882f17640058da702861fbc46f87fb082e387c30a81a108c205d402b824904b6362c6e680950435105e2e985cb03ca192215fc353063636f4707831f063a0c1c91382590016369c0a18017005a037c07282cd1b2e00e420b8e25057e1c6427e80f70fca22e43fa919d02c10afe0058da7028617242f385fd02c2387c3f786150342237c3fd82be882f002c6d3803902a2050c2fb81610fde1fd446f88b90ff61f9407b84fd09fe385c20b85c90bfe387c30a81a1057f0afc0ba825b1b99105e0058da70286336c66e8417082a10ec70f8615034205d405288caa44f09640a8800b1b4e482c6e69223844a3802905ce010016369c118920aa43f08941188dcd241738840488665119947fe02b817aa3b3096c1ae81fd03f616fc003817a916b00b400b802519b6337427e84ff1c2e476445a8dcca3b308d446691a50b9219b420b84950afd22d627f8e170016369c0a185f7007205843f988d1108222d48ec86051c421d9c3eb8390a3b313fc70b84fd005a005c0058da70bee105c8ff84751c421d9c8e8c6590cf50afe0a8800b1b4e050c15f821b004a025416b8d8b060e015c0bc42bf8016369c0a1824904ea0afa466c23504311c2e37185d90b96002c6d381430bee00e40b087f511722334384870b0ece13fc7108e17092e1a0245bc3f109fe0ffa12ccddd0016369c12c819b1b7a066418d835484b3377445b831b23b20d6412c82492416373490f91d10016) (ReplayFast.packedGroup 6 0x388a385ce0f0492020c6f4800b1b4e050c13b827b04fa37346de8d8b11960c4c02b880b0f9e05ea358c4851c42383c12480831bd2002c6d386b111c21fc44048817119637343858ae986b63802385c00b1b4e1c2c0418de91c1e09cc6de83130016369c5748b6985c23802574c143058200140b048cb82860d8411391e28d631ff4707800b1b4e1ac470f85fd119637cc15f919b1b79232e2fe87cb83ca1f2632487778ba61c4a358c4850d663882242d1f51c1e09240418de90016369c0a18e0106b60b8424282251b9a09d41398d8b1b7a015c189817b0ff61ffc46f88d10fde212410e815f16d2066415c4485810637a40058da705c2383c1ad8249028605843f788df0ff6201c0fe8ae91b9a36f413a831323fe362a12cc5d90e2503d60bd80070405020e70786b104921f2c6de80f5090a45043bb87ef11be201c3fd82591be6002c6d380831bba06bc0a1830d240a05d40b98dcd0b7e1f22358c2591be6002c6d380831bba06bc3e581eb0d62387407a848516d51f2e70782591be6002c6d380831bba06bc07a88cb060e48648a0848502a22ef45b581f50f9648028a0c08323a637725dec08301ea12143bb87ef11be201c8a08dcd2292362c1428bbca293020c0678ddca28303d404181512291232e04180f502a2232c8a08dcd22930a048a491598cca024490b51419196020c6ee80f5090a002c6d3821f0eee1fbc46f8807177a0a149004bbd9bba002c6d3821f1c46450470048cb810637743588dcd04b237cc1e5800b1b4e087c0d780f5090a1ddc41fc7f111c220c41a146b1812203d404181510d62086c332914881eb09646f9800b1b4e020c6ee83591c1e0f2c70082ed0456487407a42bf861a185c15f47cb8c46479a3bbc2591be6002c6d380831bba06bc6cb40f584b237cc0058da7010637740d782ed107d026604c857e81071ddc07a80830016369c66d8cdd119637341b383691c0208c43e58e20919703d400592231b4d03d612c8df30016369c46580f496d30f0c9154ae9849209cc9208dcc81eb1ddc07a8bbd07860d64707808304b237cc0a8800b1b4e337408c8e010716210446887f31b2e06740db8dbd1c3e0c945db8d8b026e04b457440f5977a1ddc5b4819907860d6407a8d970fe6234490d8e0081eb09646f98151001603d46d34b698106456412c8df302a2002c6d380f516d1456612c8df302a2002c6d3819d036e36f470f8623032a007c16985cb0c91365e41f8e0081eb0bcc17a80f51b2d2ef60058da71c1e020c12c8df3079a2ef4465c2ed1c011f56313866b236e065a3bbce0f22b23804242819902a2476441f87f311a2210412c8df3078a002c46581f101061ddc71091f90faa37323bbc485033205448ec883f0fe6234442091b91b9a0d743bb51b984b2002c46581f11c3e020c0a891cb0cd646e28fcc6652395232e0cc81cf1b7a38040a88083119609646f9830d090a002c6d3814323b220fc3f788df0ff6490c0ba8dcd0c2e4814711866b04294566707808302a247e48ac8dcd1c0247641ae8a24a41b176434151f9890a281a8acc08304b237cc0a8800b1b4e06740db8dbd1c3e188c8ac51e780ca065a8ecc00b243e369a8cec5fb2337188c8c0c1cf0c9145661398213003a064a242c2591be6002c6d382f305ea365c712842382a2108a100c65b04ca02140ff4083840236f4041806504f2121411a8dcd043a09646f9800b1b4e3804176883f0fe623444208e0f078a1f525dbc2790c46073c8ed448584b237cc0a8800b1b4e06640db919b0325020e11a8dcd1b16020c1308e0e810708d46e6808504b237cc0058da71c020bb40418484907f002c6d38143176d121610e800b1b4e050c707835d03f6202c46887f302b617cc1218e20810709646f9800b1b4e380417682011b7a020c11a8dcd043a05440a181b71c3e188c70783c506ba07ec405880711a2237c3f9883f090a0e3401e82431c2e38841f985ff0ece48342f24201846a373412c82011be516ee02b825d028616ec0bb85b90b7e056c91887d68b77050c3fd87fd11be23843f7880902b616ec3eb42018016369c0ce821d04012ede0ad91ed02b217cc71291f51c412ed605f80630a8103d607a8e24908722e4421484781ca0b3e0a882ce8faf021412e81fe8107087411a8dcd010636f412c8df30016369c0ce82018286090c71085f31c020bb40ad87ef11be1fec40382011c1d1dde12c8df307ae002c6d382ed0715080618691d8810709646f9800b1b4e380417682431c4217cc32982351b9a08740a1808302c2000c70783c506ba47e410040839c0208743f788df100e1ddc3f988d110821fbc46f880704b237cc0058da71c020bb41218e210ba208740a88083010a362c032827903260abc70783c522820d741c68e230eca45648f347778ca6002c6d381430fae0802242c21d04b237cc0058da7028605840ac85ef033a387c8c08dbc87231634289438f8876191a15fc143033a09a40ba425984b212143bb8bb507220afc1f18e270786380418d8dbd060e0d641c782351b990e3e707800b1b4e050c92188df107e090c7108765071d1dde5da8391057e096424283e31c4e0f0c700831b1b7a383c183835902a2232c5db8dcd143e490440488e1108e0ef41df812d0eee362c13e8e22976f05441c8831b1b7a383c4658bb519ba0afc18e8259090a))) (q (q (ReplayFast.packedGroup 6 0x48928acc14f22b12ede0a68bb6a34b053c8d2515d8aaa45728adc5a722b5491e2c885b58b4215542da524580b601e400a80c0a487044c08581378b4e04da8a6c5a7229949062b48128a47f007c07f523d823e04ce2d38132a47745243a151b18b4a46c291cc03f00f148d62e986488e171cb4385523185ee0bfc78e52258b424892916c8ed10df22844374883910623b2915c6010c9548962c784e70b65487e2a687a9243d488e2c7922189c6126a90fd1d90ed9214642883e090c72364431521d8ea616741d687250ef5486e27d8540a4330cec38f874681d3169c074450389e2140a90bc5a10b69443e1fd910e8fa7004444a87d281eb169407a4db1838236c290ac4dd2075220e450888290e323c4438520f8c3a1aa2905c59d0e3a482a40dc14f1035482e34c86df0efe481640c88ba8a1f13d428743cb89ea0f2a900c63f0a9e01c420c84c70869230646188c09027214c409481191ee230c40851d98e8623968ec88e4a3ff46cc3a151f988d615fa8fac4630afd479e2c4887ca3b3239c46a432b84e60ca6194853f065521f63a6871d09e21524380887ca3a71d4438191cb86fe1db28e0c5690ad60dba8dcc4f10e0214123f9c5a70fe546de25780c490fb141443e888311ce228446a88f311da1cfc3bc86b30ed146ce8b888d4a363042c8a6519f89ea46ca8cdc319104f0d94413883991ce20e28b7c74d1029454e01f80a6904b23c441246a18d4245028a8c08d005d452640c88d2910f23c44438524a2831ca439685e49e3713d48d84e2591ee21d646188749c471c7c19b91509c3b18e433990d09c2f153c31c8746901b46144064df3822620d26f4c54b09b216aa406c36f06e20b2c4064dbd8c46192a6cbc0b1005d362e2d3915299bb14e429f9152872313d41c84cdb85f63c6a414c8d9105130d63399138978316943c5857d02612dae2d2914c96d31d5c3aa85e495d316943ac87908a2713d4289450f8806143a477c5fb0d05229e27a850e913f228444f4081883e150203fc07f0026020243fc5fb0c95218635086a50bc920fe3a8837b0ed920d62d3810b026120be2c88128905b214c41647eb8fd621f240dc665042d206647888ee902f047c2d3915306de041408582d2902b167439283b90ef5203610885e49013062419848078836117a3ffc8e711c90c0e15e8302886f10dc43e88e710c11fee46c887e8fe7042c8a945c38b3a1d343cd85c30ef623943f5c8e711e51c2e30e87888d1745bc472462b91421faa308c89f114223722e1c79b0b7b1d343b644858b421a2a0aec03d02b910ee2a985950a210f2e2c984030a210b1e0488281233d0b1631586290a8107f633586aa81eb1d64074c72f0f15020e0a6862b105d003e2ec85dd01d20b52002c00b1b4e00146ee9221001e00146ee8249010637a40058da70286121421d8dbd01ea387c0d98d970fde237c403881503fa0b1c0069215058907f624280051bba002c6d380f51c3e06cc6cb87ef11be201c21d8dbd001e09240a185c303fa48946e642c59b9a09fc90040f5890a00146ee8e0f010637a40058da701ea37cc18481af079620fc6cb40f5810637a43088e250dca002c6d385f7090a10ec6de81d30c46053400780051bba16f40e98623010637a40058da70286336c66e830706420c8c16180f51036385c45c803d05891846242843b1b7a074c31186b08b7b06540329200890b020c6f4800b16d2369a21dc0051bba002c6d3819b010637a47078313001e09240a18d970fde237c3fd881502e6002416042c58fea058211bc609106907ee31181578bf6192207ac5ff08761932007c0831bd22ba470740059c1e09240418de90016369c0a181571c4a0ba42fb86e5001e0d641b08dcd029e09d413982771b1636f471180570626185c0bd87fb0ffa237c47087ef102e0b14002920b02c1003e0418de902ae3894372800b1b4e17dc1748249028607ec6e680f51b7a09ec13c86111c46362c0428203101623443f98819114e0b1c002800f02c2171411386131c42467470f40f583f637340418de902ae3894372800b1b4e0ba4707824902860c4c161881b1172200440682371b1609f4711865b0c2e03d211bc08500ae48ec10141fb810637a40ab8e250dca002c6d382e91c1e09240a1827504e609dc6c58dbd1c460c4c02b8617058647040bd41578016369c0fd84850bce17cc7108157046e2f020abc1fb090a383c12480831bd2002c6d38dcd06c21c2c6c582791b7a16f4189880b11a2055a2dece0f010637a41b08249248238020abc5bd0b72050c3ff881902ea055c161470b8e16002c6d381fb090a17bc70f85f31c4202a48ce82908e1707ec24285b91c1e09240418de90016369c0a1827704f609f46e68dbd1b160d841898057010a05ec8e7820283f7383c12480831bd2002c6d381430ca616fc3088dbd06262dac711827704fa1c2c6e68d8b1c420d8402b80850c0605ec3fe88e1101207ec5dec21d0d052dae329865b0caa373471082371197180c341461184e609ec9078dcc890b383c0418de9090a18444658313061236f46f9827b0396388c30986b11c3d232e3088e0f0492020c6f4800b1b4e050c4658e2304ee09ec13e8dcd1b7a362c1b0861500ae021470f82030bfa202c46887ff186a05ca465c6110c2e184c6de8e1f039e1ac62fe8648890b1214710870b0d62) (ReplayFast.packedGroup 6 0xee41dd8be6a6230abc1569188a4771c0c3a6923b0ef54c2e2a4930b26124c1a985c54926221c7c98553118a92306c63787050e3a47fa987c89f0b554c363a186110b554c2e8ff93070e0a2982984c71d0e3e29da983c70123fd4c1696880e525e14c0e4fe813b15854c06377913ea5ff1bb489f52fd8f2604641f582af055a011c07f802501ca4bee1b7918906d5399e1c4867921b5364673380d51b214be611e881aa5ef0b8483b52ed840a0dc247dca5f1592211c38a8abd0e0e4bb2416c82d11f54bd62a487010b1247fa979c10525e3011c07f481d8606487440c881c983b2b042a487010b1247fc282871f0ff6307462a88e923a54bbe1d68e2286070dfc18152eda5da297a920c7050e062afa3a2c57d248110a62148744a5d729d45648acd150e1c7c2a4870525d54bb69768a84a3b347648e952ed959629cc1d682bd20d54bae91d921ca5a30464968443b881203f421d52d9a5b2115a974c7010e854b9e42b8830a5cb0a6c34c86dea5c70a6c1db9030914b025445252e18ce611fa96fc5c510a9481e3329206a5bb024410b52db80be48e296cc04523e14b5e1fb857ea5ab1c1c8e5c75123952246448885b07f94b4e39786a325914b463ac836ea59f1d3438e87690e7e1acc3bc52cd84f61ab2965c5970afd4b265b4878aa58f004c0ca52c582c24b0e42e87f88d3f1a8c34f85e48e8b1c7c19b8744823b04740598136a583164490b52bf8a02495424048f990de23e28d9c50123661cfa445c75111154af62fe877722a94aee3758712a5730cdc3a152b7883612ca95ac63b067e1d22943c673250e11ea959c28323154ac60258410a55f182420a52ad816202dc017459b80ca166a955c59722ea04a2379c2cb0de54936392924ca55311ac25d52a78c1a47c2952c56502514a8e2af847ea54314cc2bf529f883613aa94ec05f03d94a6e1fc86f5114d4a6629d84ba886f0fec2c384370a0547fe8ff8504a52f14bc09852958096104a949c6f1227d4a464418768a4d349a447b528f811a029a946c53f02611f4e2c885550b65195e32b87d2a51719cc944c47f250f157c3b45285808a01ea941c72f0f214a0602d807aa4ef1e9c3a6871d24ed49fe3ac878aa4fb018c040527b8922029a93cc74d0ef1148e2918742a4ef1a5c3bc52758936012c20a5273893e49c62af8778a4df083c1b8526d811e029a935c07708121162468c55111a149a643a84a2a4cf1d3438e8778a4cb0da42bf5263823e04da930c04100f5497e01f80a7003a01ea258d179096211ca92ec41b0969496e236857ea4b314f425a48cd821a233292bc86908fd49564368880a4a7209471147d98fb22312928c105005d493e38e924d8e9a1dea918c6730db9487e3048412a41711ac259471b8832129238ac71b0b961c528f3c5910b65478e2f7913ca2e716043d487010b5645cc28251dd820a03aa8c6d1790d591f4e3e98890a2ff1d4c3bd517d8e5e1e2a8abc5ff082544ee0c191dc97731cfc290843291e3119424f48e7809e104a470c699076e1dfa46fc041008a144246cc10d11af01842a048d18b1a16c2466c107005d231e2c2921e91871e74905487d8f3a21f21b6c14f06d922e63ce91e6916701248bf48a985fa48c20aec5f902b922960a78bb89147053c46647d7828a1f5a3eac14f0fa922860d2918c829305248be4895835a44ea429c14723c505ce0a281728b3705348ab42c382920b0a160c149058105de0a2817682f705140bd4175828a05d20ffc14703fd080e0a3820287fb0fc41fe43ff87e20ffa200c3f10801056e0a1815a82c3050c0b044a18b361282282c4f10a09140627885008a0f13c428345ab8b3216aa3bdc59d0ef504be2cf812e8efb16743be47798b3a1de2252c59b0949127e2cd849e8947166c251415f8286057a0acc14302b1208e4298822911b228444647cd91421f32008c8d10021223e470888e90af238442b47f191c21fc2436c8c310d91f8646187e08a4b2364292489391b2235a410c8d910412226473888890d3239c434481f91ce207a373c8f10dcd222e478888a906f23c441b484d909a22ca42ec84d10b91f7644a87dc909722e44254833917220ca3f2c8b90fc9171646f85c4908b237c42246e7918e1b9a2e2c8a30b89224645485c4911f22942e2456191221582446c8930ac1222e44685609113223c2b04525911214923e6c88b0a4900463e68010a49718540bcc14502f137a62cc8de8a4931bb4073831d05a5143e2a985930a1d1dfe2ce877e8e171694385443b89ea10ea8a1c03b228508060a38200a32b053c8ca51db829a476a163c14f058d46be0a891aea313053c8c4515f8b4a457a8b6c5a322d9103e1f9840e882b0fcc20a46f389f21bca075c4fb01d505a60a58168832b05340ca4197829a065a109c14f042516de2d085b68b6716842d945b18b4216c20c9c14d032506460a68190831f05340c7451789ea145a288c4f50a21145627a851488e70fdc239441187e61042209c3f3082512d62d184b48437053c10d4215829e085210cc14f0431085e0a78216896f168c25b44b38b4612ca25cc5a3097112ee2d184ba8f2316943c847898b4a1e223c6c5a50f19369e0058da685ab054416a42d782a20b5a169c15105a50b460a882d0a27f054489f41358b4e04d2098c5a702611e2e2d2878a8f1f16943c752258aaa)) (q (ReplayFast.packedGroup 6 0x1d44339876e860702f4099430188520ccc38d83010e3e0c0c2a48657062e155c3c987bb0e4e234c39187428e4f206490e8a628aaf10a438d830106060c5c2ab87150b2216d423a92b10b2216dc25e85b50a92295453083fb0e02430c88a87651045155e32b85490e3e0ccc2ab87930f7629842c487010ea21d0c46988d510321ffc90e8769187a19d40528bc48aaf22144f585570e471c0453045578206167c2c885b70a9213c438f83330aae298452b84e314b21e9c20c92128aaf16d452a4317869a10a438d830106061c1432b85490e3e22142c8888306661c5439185570b0e1c9c1fd850110f6209418b882193fe1dc60818b16862f0af444183168aaf16442db854909e21c7c44283331042155c3b8871f13fe2abc2cf88368aaf1524278871f0aae16244ff8aaf106f040c1d584e31c462adc41584190f991c8e3c987bb0e46162497548218a9216d455185890ee31e9c8ec4727857a1c1438f85911106161c39185b515460c5e1bf83168e4715243c987bb23b24baa32bc8850b22220c1998a510a9213c438f8705150e27bc2cf81030f4e1d0c46988d51032221c8b8916f15121eec2db85b514f6195c20c84e314fd195e2c4850114f60fec53e43178252418c08a82ce860710a444289f90e3610a42c88883069a2afc0948115059e2a0452d82bd07560dfc82d4301957a10a438d8a5f110a16444418333010d03c616781150251021e2788cdb1256249c54289fd15920af408883ab0b3e1624383875106fe0d9441d883d106e2084414862b111a238c1818301062e0c64097877101e203bc3918727010e015c2f986568e370d34539871b069a29ba442c591022604a238dc4290b22220c1a6871b149d220e08c81289047161c1fd92be8e3710a41a6871514ea0d34532870506fe1c6c41183e30f4e438a411c37f0b220d340949027022a0b3c83180d505ce38240ee8f368e371c14768442988520d3444192f30e3629bc62480ed14e2293c2c087050a0a1fec4748a750b021ea48e98a648e374bcc6248c1d0e2a0d34441884701da0ccc38f871b1046221452d8abf0f5216148ec8a80910b310c6648c7b18c61c0c61048238e3e0ccc59892f50f522974199871f0e021624282888510464bd43d4830315052cc65988c4718fe1c1487f4b3194c2160408187050a0a21ec4128a87162f0eac711471b8e3e312458b871b13fd2c5e5ac8b1516aa2cc447dc7a90b0a476238dc71f0b121c0497a85050f5222145998b1710460c0a214c71b25e64c7460e8715069a220c423842913da1c0c98f89ee88531c6c979931d0e0623ec3dd8591242e150c44180ed069a10a45378a650b1214143fd88e90f4e474a214c59f020648fc2c888fb0f7616d4930871b25e64c7438192170a861c541a68883108e03b421487a71c6910a638f8703263e2a0453d84f10b12141443d9171110e2354214531f86fe0af4831531d8e3630749798715069a220c42389ff150e29d492090ff857a30861d5906a8e37298487f88fb0f76164490b852b1d0e1c6c8b183eb055e011c053471b91063a1c47d87bb0b22485c296878f263a1a342a185b7097a16d460e92f301da0d3419983eb055e011c0538a2109221c6c6108c188e371624380850510f621c438d4c218f4e308238dca5514b228e48bd871aa63b23ec3dd931b855a0faa87fc8fb0f76164490b852d0b6e307491f8e870f1e12bc0604c218e3e4bd46108b15075619d487f53198e3e4bd2631cc7b057a318a979c34d14e6220c54292f3057a297a979cac90e2a0d344418847183a297c55e870720d60eac4fe4c1d91f64bcc5b548fb91060d3447d8c1d0f4e2b343ce8c1d869a220c1998c1d157e4bac5304c1d910603b41a68333183a1c7497a931914de296c381881ca3b31c0c8ec5319866603b438e92f511062a0298bc7030e02310a98ad315158a1e7c56653158f2a1ea456353139f723eec39b8fb2a623087c116822b1fb14c2e11282272045043e071810ea47f004c91f5307809a4c1630588aea5fb4bf41dd83b1163d4bf657c83b317c54b8e97183ad07722bea880c79d0d32440297bc63911854b8e1da83a9076e2cda8ffc63914a93a1e00a802501fd31262a68c4899b7040c4fe4c498a922aea5f3c44f087e1502310c6210c3e15025adc147043e05725a5c22504563eea593cb271696336c8324b4b85ca0ba479c4b279eba4bdc8714b238c0e09144574b038f661e746244883808e03fc0718d8b01ca009498292fd023203b41a6833306de0dac2b7931116060814591450387f6140a2dec8830b792c8e38a8b2315962b245938b5716322bc43838be6964f1c5455e8a5f14e628cc38383b9071242da591cb5b164e2afc5a58b22964f4c2c5934b5b96b61624593cb27162a2bbc3818be785420e248134b2794de2b0452d8a2f07721c0c5934b5b957e27fc5a5cacd14c229d451a870507722c9e150903096071c5402380ff09f6009400f812701da0db405280bf16062c9c5a58b5b0b0e2aba5adcbe716b12d2e2c4858b17ce2d2a593cac90b12162c65e4b038e2a2c0c5648acb157a2d6c5938b19160e1c1c9714b5b94be29cc524870707723a1a581d30b16052c8e591871d0e3e2caa591c549260e47fc3828b1a96072f9c5ac8b1516b62c8c581870325c53a1e14d903097cf2b045f38a5b248229140558e8697cf) (q (ReplayFast.packedGroup 6 0x19ac10a4e4b835a3b72633c1d923552c4e6228c7d057a319a3a3c60702cd166e313859a8b3316342a892168abf187c399450f950a1c0c54340b38e8e157c3de8747162627ac08d8793069a293c52f871f0abe29742a6890d1216021c1998a610b0a143c2cc85690ad6164c44b889b026604c452b8871112602a4297853d0a7e04242698e170f222954346887b14b202cc257926b005d1d1e58989eb0e8e298c2ab855f14ba298452f834d149e1c7c04383330a1f16143d4854d0b32226444d886911261d0c70b86f514aa154c28788a714ae0fe4269867309011d1e52f855f14ba29843d4834d149e1c7c2a68b1313d60ccc3a68e4b112e226c40c8893243a1de43bd874714a21a341db8a39055a49dc70b86bd0d7e1acc52c8a552086413c27080bd22ce1a1a725ca610abe29742c28a5f0f5215342cc4e398e3a45fa711c5830b5538562e785e10e25365e2c184d30b55364605c80b3005d336e02685168a2b15ac94b8514999301340288510987717542ed86ac97bb17243564bc38b2a229a5dfcbc30cea19cc5df4bc3987619dc5e14b138abe04ec52e49738b2a220a4b6c151029e0dac4b6455f810e15442c692170f76298c2af8a5e92e3046c8a6811301fa04248a881328abf2984043848506660d34527855f09c6295c339858b0e9a021c24283330b1a154490b834d149e157c2728793097a25c446a88690ffe2c4c3b449718e4a15442c692170f26385c52a455f8aa2163490b8793090a12f42d0855f14aa48944b8897314b12c4e37a88a707f212024b9ca5708f7162c23d497189ea25fc4be8c41187610ec34b846512e223dc43a84a3015202b44948b1a92e31c9490e87790efe30943a583b702320dc42bf8be1041e0844239455f8e4a385c4698871103225c46208697083249ca24fc55f093d25c6392874d24ee45bc3bd897112e62c4c1db8c6317b9331609a857b0a7a12ea23dc74d0ce615442c692170f26121425e846524ee23cc43487ff08f64a6c3b448f988ca1a5c23f88f90ef131ee376839298c7046c410914d022604cc07e81091b2d312638986090a21311e2b4856b06e1310e3ca874d0e8645243bc4c21858a065a238c471005d0f2e2a983ca983b198c2394c098ba2191a5e0c047009614425aac381188d2c8e1b8929306d524a608d8135026604248c14825a2821e3a410c595229a046c089852f021204cc288808d009600ba40bc04916451f3604680c28d43135c97044d596d2119e3c586a10f19109e23f848108ce4b7c1ff43018226165c0944087810e0c041a6833314be297452d8a4f14c231242c0871f0f521c043e642cf8af2126a073c11f06dd02c6297853d08b9021e05882cf010e0c04624834d0666109c07383e30f261604382871509aa1c7c3e6c74311ba227c2ccc4df0b5513563c98a6514ea0dfc8e5902711da23a444f88930b561b5c3a44429827627ba073c0b1010e1ecc1a680b1010e0c0462482cf084e1c5438280e70e3e24a453240e78b021c141a683330e86234c412842914ea24ac41080e720ed10a619991d909aa0fac1578a24884f109c214834d02320fac44182af055a15a42cb91c106e2024410b80a70bb2005c16944d58f520e24871442781620b3c2c080870e0a0c046248429069a0ccc44185690b2e47040a884270f2616ac44c889b10d21ffc44987430e3e29d49458a6a884f1e4c2c0870509e2135438f874311aa45c4213850089ab135453544278f261d0c46e8427027613544fa442787f212f408c8371012216648a6811b102e14bc080853d0212177c3e6802f084e00fc22c84d515352c5e2ec871692531c5453a87a906fe438a416c1030d13487441692ee859f02c455f8585010e1ea43818301189210a41a6833314de1c7c3a188dd113e16ac16788830b2e134c55442cf8b0a1ea46248a6f15021c7c8ec4087810e2af208dc11b020a04c2043c4290602021c56487070e2a220c2b4859726062ab45648929125a04646c58bc5102e042409985cb0bb2023401780a10d1228ca043c34d15921c54383833314e6021c0898a8514e604c408282cf263d0c66172831881630c040588ac28d131a2473340b1860202c455d4923a5860ff2415c793055e0faa073c2cf01ce046c09848278236477205bc11106fe1d4441340b186021c145aa8a83069a29c4058862b13f60eac05b80ab019e291c1568715206118ae089813281631c541a6870516aa0c045388a83015202dc4fd914d020a0b3c58b8925124618ac1d48a47055a02c480682a1146118ae8a6906b020a0b3a05bc3ab0c5502c605b80b1229a0284928462b82061dc4088882b0c5604ba5aac301069a29c4214811911061c542b4859716aa0abc97680a1013a291c5e08c1d1812016c0318d8b13f60ed481880d51c29302621483010e2a046460480ab026627ea60ec30108521c545e08a47124a248c0178bc513f602fc0558c099b2238e40ee82f91c952f160828d8a9783291c14d902696ab2aac5628a31071219e434390da96631d0c4728772962f29c415e8a82925729d415e8a8691631f7445849278eb233743c5488d895e13aa43dc465094520f62bc878c906f0424928482190422a1a413c2bd0756209c3b8472785c23b02391c5490a9e2a7232bc7bb0cad1c6e662869b1811195e2ab92170a5a14bc5e045578ad615a4946878a862f) (ReplayFast.packedGroup 6 0x50c0ae47d585021f522cec59d117145ce2a89172a35b1a5c24f877c89731c743bd4471897212dc21084709bd337a426c889d11821b82258c4f52359025e27a85950afe025c2584ea587e6177c2e68595270d3a4e74987b10f52268a749c9a50f6e277a6dfc37b062d27467f9903d044243224bfc97f13a20bc417d8f2293a3420486d82f51e6525fe8528f5705da436a4bac9d112ea1c044bf49d18e0a1c0c4e849e1a61e23b24e5c58b25112586339867512c1271e32389b1225526ee1509022937323cc4b1c7ff0ed1257e33988f9898223e243ec5df0b9a1c4c43e93830bb617542c8895f126236fc33985b50f761aa43dd80290256008c06089ad2726272c4f080ad12c526b6750812d21f9257e4988591005204ac011887d0182176c2ea892d2726257c91285b513721eec05689c70d521a5c75249638d2e3a7a4afc5cd0baa191c014812b004621f40609383272626ec052895f015a26b44b186390cea44aa4afcea11d3619d431c895e937700a40958023018213a465289b9015a3a4a43ed3830baa17349ca8647136e26ec4e29397272621f24ddc5cd0baa4e5432383f3271e36fc4ef89b513a218e41fd910d0e0a25fa4dbc3f307ee488a43ec7a707e64e3c00d802d0052008c2cf8591244226ec4d585890a9218e4899910d0f7626dc38e887d0e7e03b446988831032262c1d9924ea4430fcc1fb9220a72f0fcc1fb9223138536fe1f9938f270619cc6df89b3139e0fec888870712f536fe9c98dbea72b155427291e6a7270fcc9c787010e0625d26dfc5cd0baa191c33993831b7e44aa9c8c2af07c94e3e2a8858d114d4e361f985df0b9a15442c69386a7171c0489953898b1e485a9c3c713114d4e163af857ea70717342ed93818d064dfe0528680a5231c04948490d8b0a1eb42a588990ffe474c4865119a22e40ec35c9118a6fb07640b4537b827624928b3c697015a3a627b8c5090a813b9e4968dbf8c7224626dac58322cd22866da8f7111423b9c0d88dbe9eff3dfc7904f719b6a377c783819f1ee14dd60ed91c493a74dd43d685e513a6277a9bcc5950a214dde45782af23f54dd62f289d713a71ecc3d389da936f271c4db83fb13a5228e04888a2a6e74bcc34086610f114c762a285aaa52316249488504a463135c91851738b1a1442286c50d08291dce1508d208ed71dac2ad87729a4319d436e4cfb8a9a45ca67bc0950cd64c72679ccf719f634841158cf299f7088467d4cf79a6a33dc1128d18a6d3004c00e80a69a0b4da4682822b0462350a682ccf7045e34128fec04b0c0a47f25c8cb9517221c045cb5371870210a28a4c5a30b424522609cc130f461e74605536f8c46070c30081690026064a9b6c0af16a534266bf8d630462342297cc09125f14dae0a8814f06e522560a2889499a3489c0af4b3f99a22cfa67dc21f19f54da66ab8d35045a33ea9b3c09104254d963118190a6c718040f0804302d14d760ea935ca6c31f743fb4d3f83ce0ae2680c5a50b421f0a66fc5710ade4bb2668ccd119be06c46804cd18366334266ac45300f9062e2ea818b005d2cfe67b8cd5037234fa145c05f00b60a2a59ccb3f07f62ce25d5c5a50b4e2eac9b0934d26934d245a25361975616942d38b2118ba4d7e1d98c50a6bb188c02f8194a6b719640ff4cd1837e33429acc69718094d5e31381909827304c3d98c0ea6ab01940c74c75877631d29a9c0ad17e9343e67d8d350336343a68ac05f031d3436311819299df34349a98cef036634529a9c1a703363402686ccf71a7e068468652e7a5ce0d2a9a8d22704d51c262fb86e50e112eae2d38bab269f0e9c1d0839b163d2eae2d285a7175631541cc8b2a975716942d38395073e2cda5b8cb710d322eaa9a6c3b9075a2cb29a5c055266d4d261d58c74a68f189c0c953458dca0b0a9a1c30d02e94d0602a8178a67f168c2d3808d265d4cf632d81fe84d7015c1359336a677097c99b533996da2dcc1d98acea66f185c0bb53358cfa1792999c08d01814cc602b861502ed4cbe02d80c0a65b2794995c13b142d4ca631391daa64f0bbc1798f36a64b4c940db81b51c214c9679d81c11b49375e0d981b91bad4c8e04a827f042d4c8601a913ca63f1124387531d8506085a75ed31d1d7a0be4788531d85c60b8475449bd8d3a1df209ec13d152126ee4de89bb005d415e38e879d0ef13c5e82b82f305ba3c5a82bcf2305ce415a979c65f0d01493e3ca924ea5df11342ff80450829208e2a388228a97152c975c5850b554b86048821aa12701142ff844d0825404684a90110d96424a5cdc63b0c722e6a96fc13b13d94afe19f833714114a5e561833714e14a4e15586aaa51b09dc10b528b9efe3c8477381a91b513dfe7bf819d036a36fa7bfcdf5033e3dfa939c4250c8d392e31c8b749b6b36d40d981a7037e36626dace4b037206846da4e4b9c963672935d26b1fae3cc410f9020a4d749ac110822b1de949ae78382251f65494633592dca427009416951dd896a1ab28c1c12d0ca145fe0d0815aa2cf1534269900c9ffb3ff41128f52a2a306840d38efe9363275c31c89b0a293124427550ff8c5e008c00d83f312b201e422e863912a141de83b90ff1e7a08bc79550ff845608b485950779e0240b4118901aa01b1ecc986442988522a0a76ec08706a93b06059835495ef0eac1d48af69ccf))))) (q (q (q (ReplayFast.packedGroup 6 0x3b56375875f0b924aea23bcf17262e506476a808706661644094857d11060d548be847691cb016c03c447788ee167ca1544778ce6162c2cf847711ca1c743a691cb27fe152454048e5958228749f3854911ca4ad276ac6730b22220c23a8ed50f760fbca0994289dab167c76a942b8e0611da76ac47528363b52a0ac74d28293b562cf90a51daa436c1778476a853296c89c517d8f7645f2a13c7bb07d150963a8874d171d2dc647688eb10de230423f86dd08ca2dc2a11d09b1e4606e46fb4e73a11604b4739542184821a1a9ceca5d067e285a94bd29714b9041e194832f020e0b52995c187065d428e80a909b0d7e428a98bc6731e2e162c23a939d010e1c5498b942122724caca0982a520a5508698b8715010e0f8ca10904d054a4caaa10d317010e1a1c11e941d283f0ccca04541d988e220a9cec6731e2e11d49ce871507de504c98b9138a73b11d43de941d11064b4462383e5012208d40539221002e4e72a0ec4751e2e19cca0c941b15762a0c38090db06fe2972a0dd41307c9506678b8714a7d308d491b522d8c12012c8f84f179e2e15442cc8485072245cc4b987bb097a1bd41fc8673235e1d443a68a88a35f162c240922d0ed13c5e2ca88830ce646bc23a858b1e2e4fa486e8333025610a41bf80b32656502431d86f5225a467c32753e98b2a502ca038713233e4fa2a0bc72f0f1d406680c90a90d7e4282a0ac9b9249d504e1218686a82314a42bf4f17a35e19cc4b983ef1e2e08fc1218f591dae429c1798a5ca81304ac214932b0ea218ec9e58768a35f16548d789730f7a19cc2c58475281250448cf851709de4a542ff9193153d5046199812b0dea10a43a8876911d2224c28d863b2656503e1a680b3016e29c28d7d1af0f7950362d291a5012215fc3ab8218a8131654a0586810eae5022a05c6030c0a145aa04d4070e264bcc78d852d0f21501e2e585d90d0146be2ca81290afa25cc2c58a5d150602dc8e98a7111d61cbc46083e50f220a4c34692309e2f16540948117022a19cc23a8687014e01240258517235e2974a038f171d9d501e51883811505296e381870114b5222e2cf888a996715242a78cb2a80b199410a54038c0e22baa00c0b708514ffe9dd8742a397162c8e5476b8cf20e243b553fd8c1647ea9fdd3fb07660eec5f653fb99020ebc607523b8e3a48ea387c595233e1c3a9fcc6030e214fde7ef8fbb04563bea9fac42109754fce2ca857e9893312478d48238e02208a9f8c0bb005d4fbe5438973157d4fb62b3857b02514fae12380a6a7d34a5428b529da53a07d228fc05f00f5128628f84a0a7ab490453051cb8e064f548e553d3a7a6238a23bca5114b6298c0888751076611dc479924ea7cf298c8e58a8898331c043818c18a7cb053c12351b58a5a46d294ed29d00f54ed69da8ff69c730ecc71c53e38e024f329a6c113229a04cc046934ca53f117494f845aa7c314b493f52b98e3e4ae29efc1cd09e3017c03e44778ffe45c42c585490e02140423b84f0a7bb182c38953db86360a229ecc4b70976106c27753d78eb2046427a85a50b2a15fc3378473014e0db45e086a70a5a2ba29eac8e307664f4e40c924ea7a3055479953cf8b4a1d645a3837088ef11dc3b453cd8ffe21a42c5867925110b2e95d871305960dba387c70f0a2d4f2e472851aa69f0cf452a4c55873e0e6462a4b2ba69e2cac59b53c9870a1c0c3b653c78d364a8c3ec86dca78b135c34d92a30fb248c2951c69b10f523160098015017d0a8e2aa84e5100d0a7e151829f14051dee26b8a37154a231455c455b917622f440c88690ef6156c9514207992e1cbc3c88289051e4f1410380bb2786144c288860925754f16397879105120a3c3aa82070182007c08682d506614f0e07d80fd005d4ec638186730ed5231633b916122ca118c346847f118a4ec29e0c4d70cee120437088c590de23128d9c54f0b0e0fec38291b2a77f1c742c5874d0e0619cc9dec73f277723943b452f1a5e204a29dccf0925c63ed29dbd00121b608947ab4c978eb2396a615cc970e061c046154c97985e1c1464b506787020c5a6bccd411aea1afc6bc4e5b82324bb2723ce7d1c8e089472d4fbf9f7e3f9c833835f21653efe9db8fd906b63efa9dbc36106ba41829dacfcb0e7640029d9c2190b9222ba9d8c6770db94ebe13d8790a75b09cc19753aba03a3c0c11890388317062c0ca53a9a03a409c27f8eb687bb4ea41eb83dd20514ea680c83db210d2cae1cc8b2a88bf117c22c85ff23e14e9e02d9071807e01f2444c7c724fd20e67fa907106be433a3a0c8f310720d92278c4f10b0e222228dc7410a361d222e1c71d0b161c0c1c285c2a74b1c7434b93a38efe389443d488b8222222a948c54925214e8605a916ca73f083c10280a6962f172458b539d95d24e6e397872905a54e662aa84e50b65143e2878a50a72f04e44ff53938a5616ca9c3c13913cd140e2c38502a69b0424071802ea64f18ec31c8a0e96570e541cd8b2aa63b04e409f89faa30f0fe49c75011a30e4042621c71d18850c5e2c58316886f151c21b418b829a062a985c3a12699375e0db8dd691c31c94470517f8bde45fa97ec2f7264d4b8e10f930a8dcf4bf43ba92e289e713cc373530f8b024c72286c6090a194a360e692daa44718740ab410f80ba043a910c66b2519319e0218c6682bb) (ReplayFast.packedGroup 6 0x19cc2c586f5271e0fe424284bd090221a445e84750e0602cc45c894f0e761b8414983e4929f02cc339847507ca0abc053808d1ce522e639a8687282609144a781f48b3f11d407e84850dea4e3c39a85990f76165438186730b3e2dc454085990f7622e2540c63b135a4e645404b7188ea16845b7c59509ea446a540cb7f08f62dda4d6c63b1c95167e23a80fd090a1bd49c787350b321eec3818673016650dc2cf873b1171253e39a931f08924a7245cd0f30a1e0ecc5314735888e455a2cfc4750256165407e80b3286e19cc1f282ad1ce603149cc8a55082618e42ff909a894f183424942cb81021c0c52e408188ee19cc2c5847501020b2c4d687151172167c023873522720f8c253473582320ccc0768687047a0dc43a592910ed223a4449851b0c7628522cfc715135a16442cf87bb0b6a193c99391328b3f162c07686730e6a167c54048b98e2a19cc076858b0b3e11d45b791390f76253c0238b71117250541dd812d07ca3a8404680a7055629125b8c591023203b4560929125e21d2c072836e929f19cc2c5859f129d2dbe23a941a929f253c540c8b9282a0ecc54049ad88ea011c0438e8720e9255615683e4929f19cc39a477b8a9246e239aca890ea24a4456042cb810211dc33980ed05961cd43a88a8302321dec89c87bd25a2039409392f08ef711dc07680810ce61cd43a88a8302321d2c23a93d70d0d1cd69488aba89e70464192c75906e10b2e040871485773efc214408188ee19cc07e80810b321eec15d83e324920c9416584a7a09a43f40968ea111ca035471842cb86aa0ccc24284bd0aa23a942d080fb01fa165427a847504b24ff427981190596173c39a809d048e23349cf877b0e960dbc2bf831f08e6129c8c7477b8ce6162c3b488ed11d221bc449847f0a36119431c863b135a287239ac3330ce6162c23a92b50e961da447488930a3618ec501923705424ee2279d3fd04b2168423a8ed5262e0274123814f25c204940178427830e15fc23984ab09520a3a192c2bb249216642ca8485097a1eec2d080fd09ea19cc0958475069a02cc192938f21b643f41fc837f025a3a842138119164646bc9cf874b018a12ac2bf442787f22a243a691ae864b0aec059834d249216642a884850f763a9407d80fd09ea11d43f3825924660c9404e842702320dac1b7814f040a15e43ad92bb005e171c2fe86ab0e664f9c2748421231e018c25d44278ce6162c213941507660ee45324427884e42cc1bf8a88884f2a241d58a76864b11d498b923706d50aee07e86730ef6492415d938f214a47544bf8f5721fa04b475088e51c6206d450342bba49213d42ca85990f76121425e877b0ce6162c1f282931e2e046415d82ab046a0dc43a5876911d6230436e86e10c7218ec5b8939916de1a645d042bb82320a4c07e93fd090a12f427a84fd0ce6162c23a92b5056648dc053874b25760dac591801d011a1da48d785e7057601e473988e311da23ac1f8914710de230423f86dd0dc2119434686130c7218ec39a829109e60c941938427231e253c20d89549e2f0a4c25e86730b163b5478b886910da22f447586e10ed218eca12524989ea16542d08475232747d49c7911b8c0a31dc3408661212f04942bf5075a722029a63bc6050cc61a023bdc5950b321eec24280fd09ea11d425e86730b160f9414982af055a029c95a808d0e961da447688eb10de230423f86e108ca18e43bd89ada82a0eec51f93991485025e531833714ed020623b80fd09fa19cc2c58475212e020404b8355283e04644d691391737504c1f549ad8fce47d49fe82cb222643747ac85fd225a18e431d9432812f03ec1a680b3281e2e6c08c8b23012e44e4343940704760b4c5934097a3ea48cc86e907506de0b8495d860b1eb1020684b833308ee03f42ca84f50ce6162c23a87bd0b4a020463b83550e5e502408c875906e24f3c5748097014e08f44d64c778b4a03f42ca84f5069a02cca078b9b02324b443ac8371279e44fc053823d0dde43f4574812d012e3a825cdc12b18ed020623b87bd0b4a425c19980fb01fa165427a86730b1611d48fa85091d4a464c1aa872f1736502408c92d122364924040519382560d34059923325a2503c63bd40118a52e6e2d286730b1611d45cd864f0a3643cc46a88db025a1ffc4608e970ed21d2c3a887910d1a025c36d8119099e31da890c2af07dd425e84b83e8a2374b449e78151005d425e23b80fd0b2a19cc23a9097273a464c88d8553114e101c1f282af26ee1a1c4bf8a5ca23711d42778a9f0c72133c89094312235464e23b9097273a1ef494b872f01fa165427a867308ea1f9c2848ea523260f9494f8329065e054421186ed232e4f3c466529f839a073c94f519388ea47d42778a9f257a464a9ebc23d06e1425e23b8673212e50d43de859509ea162c23a940902321d641b893cf07ca08d49eb5435884a11d4a1a90a5286f4e443435435833213f423a87e723ea423c84094331e464e449835433807a17e41ff885b0fee05741c4815ea12f11d4277943323ea135c84b543388ea13bc84a84cf153d1f262fe87c8a86317ec323942f8ba21a02a16c04d01fd50ae15583e4a8531d9c89654198156391a9ffca15067629ba9f3c41f00ea117298bced508ea4ad62c885a124d909662e48258a3eb501c1c94f178b22168409291f508fd)) (q (ReplayFast.packedGroup 6 0x19cc26b858b0b22168427a80c714f2046452993bf15321d6464b857f147a118c14d86e124ae22f2063ca97151618e45488a270ce6135c2c58915122e04ac08891b311c623ac06388c10db61b843468293054a0a6c8dc8a0d147a2a641038a6702060eac067812e840f15442c8817d040d2a4633984d70542461c45e86e09047208c548518790d219e49e693e305961bd48c38a90a373472c52951b3a3a6294a8d7c31d0a812f7e381870117bd0e462a88390a327155420d84e508b1455e43487ff2511451e26b829b278d44861fc82caa237117c3a4c04b08b10a8e272841b0aaa4b6415144339126218c3a4929b0865443e04e88cc8ed71c0c3b550a589ae19dc23f5089843e3ce25a3cb4706d91d0e38f83390e853dfe2fd86468edb1c043b64f1782fe07ba780c5950e293af608b857e9d4314bc75247778b8e1dda739c081152604ac98e4b71a10a0be47934a819d7a3c7482a82e71d89296e7528bc122e926ee162819491b717342ea864891733d3484d819d1f4521ee2e3942e90eb177c2ed83f7270913462e685d50c8d10de03884d10c7e10da3f0c5cf0bae19223b8c013014d156604685588ac308fc633455980b602fa06ec32f06521cac16a4081810203742ac859108ea2afc2c387710f7616d4551863907f61f8451a92b1105a193c2b0482d810e44823f0c2a127811dc604085590b2211d4566871d0ee24e6455b84d7015a1a5c9d2887b07760ecc43a8a4b150e23dc08c88830ef21d2c023939f06e11dc604080dd159a1c7455f8aa30c7246cc530475d80a24a9a2b0c639221d086e332821a8a4b14942b046ef8b921744324450f8cee1b8223bc4530c9d109e08a82d682030134a0140dd810211d427a859501ba1bd42ac85a10aa21664242938f1e361eec02784770232253c08083e3084e143c123939f14c22b34525829b0776406c17d8f008a1f475411c834d1645109e08c804f0e6a22cc0539237003a0dac591831d063e0d342a080790872109a080c59508ee046423a85990b4213d437a938f129e121425e87bb07ca0a4c5668a6102020abc1558a1b1172292a080c8b3020228d223bca610dea4e3c2a88f1b08ea1bbc2cc847707c60ccc242804f0e6a1eec75285a10eba02742878acd0e3a0ecc3a984b911ea224c4148e170ee22a8c53a8449069a20b48ea88a114351d762878a3506fa19dc4dd4477890a12f42cc87bb07ca0a4c5b882af0556143c23b8acc8ddf1bd42a88a811e3506362e485cb0ebd043e07282d4820319dc4bf40dd8b2a13d404084750ab216842a88599090a3a940808119110603f40c683e30eba027406e814b04724f0c1b58b23021a0c7c2588541084213a206ec59509ea16842a884850b32046444180fd07c61d7404e810f06aa037432793991d4103761998a1b0c76146c46d87e1090a12f42a88ea50b4216543779399105a22840378ab7054a02b406e482d829a0c8419184b127851bbe27a84e900fe22840a6832106464f0c2108540821f165427a85a10aa212142cc87bb0232220c07e83e30eba0274752812b069a2c8c0a7939f278620b49cc810f083e3a8437781ee905b12f453a8acd1546292c1dc851f8c72147a377c069030a463c399875b0dde0dba3aec0a7246e00741b58b23063e0c7418d834d0a8246ac03c8a1b114210fc327418d8b2a040444180fd023216643dd85511d4a1214095847507ca4fa41b8836b164615e43ad875d02a239cc04e82af055608fc0c693c30b8e4a4c52d8a1b0c7620b49cc80c51d422dda416ca5b09d220b403f84211e2e019425d4f17943618ec7bf4e7388ea04041f28595110603f49f49413014e023473982ad1e2e4c1c459938e9ce7296c7394f17946a3c5c5254e739ce641d633b8a349e2f19dca0c4ea18b4213d439a938f04b217f423992bb0afd043e2a885a109ea043c22484410a824e3c5d0c6e90e26171c3994b6f831e064403482c4905b1cd495e938e884f0dac18d88a114062e7c31c926a820316643dd85511d4a12142d0859509ea04ac23a8ba107c6040407e882d069a3a8404e8427271e47545b78247029e4f0c4668f172732101c21c844909620c8c398872b00da179410480c49e2f13a4209807f084217242a092e1064602ec036442781fa165427a91f51daa09649fe8247029e4b84092842727853a8623a8687235628d423a86771d42392e86d8e4b20993a862ca84f51daa49b2080c5950aa211d41c89173025218245e08117082645cc24284390aa20e4430485990f763a9427e87130bc21ba48c78101119a29849f78a751ce31a245664e4b84563d5a63bc5510722487c8b94ba1890a12f42cc87bb07ca0a4c5b882af05562b345438477943611dc5254b77a11204b47384b7188ea1a1c51a8acd150e298433b83b306fa42ca416ca75159a2a1c4168a60950316842ca84f52325296e530833f143522e631d83bb118515660408ac48963107c258448184563d6223ed0f7025a3a6a0c6c15105920632165c47d0ab21202040c0810596296a2cfc7bb27c2485a28fc29b118511de31d83b311850b2e04087030dea11dc339858b078611d427a859501fa0b2c2d08599090a4e3c3dd84bd07f21cd42cf83590232120443488bd1172475454086e1129e3d34868822b071621048d391ed033606c47d18e290892147a4a7cc770c0a15fc3ae86809173) (ReplayFast.packedGroup 6 0x17ac21784ff07fe22b432054698082078c47254398d2e50e493b48f18d2e13343a6923111761486438881911e214843bc432b87c60caaa33c047269942962c790a492bf162c4af4e238a5a485a345c68b1c451d0615e87412439496e92d85e4a8cb01ac0c948fb8e3e23eaa31d0dd1e72089c7ef54618e9a1e5c3bc540ba62e1d64397837122760482448c3f1112149f613e888d095e16bc3e686af09d21e1493e5211a4221f5a289d40b0a2e144c24b85532529517e13f862323b54d4623c842d07f92f9e5f3864ea0c714bc19090628f331e643da87b30f3a3272831c083032a01a42a04e939d2626844ed87ab13ad3c6678c906318161eac5fb50638f621ea45fc4f19982230343db8bfa9d874d440af4bb98f522ee2175c2eb20c6517c17d82e11d850baea308f191e6e0bac7894f1985c60bf478c54619d4e3aac1728eaea8bf418c75f82e91da1418e17f82f905ce418aa2ec01d002a01e2a2dc45500fd5166227864ea8af17bc0af5455833a057aa29c177000e07faa28c5550b6126f63cb92308eff38944de44a3903221c434b84a3025a1dfa433c86708fd513e02d87cca3a3089c8e8544d81c203ca98ed31d13e204ec549544b9c1610bc86254498052006c05353a5804e00640534c3b807a1fc442b815d0cee0ff25b4c2850b36189c0628c3b0d5e1ab407485c916d11e9635f86cb226d1e663cc87a50f7233323ccc79919312dfe3ac87bc898313049d24b7d96fa2dec5bf859d16f14c363d3930ca8871ecca21544795c619cc56c54458f5a2d8aa21c7ad17652cfe5b781910c462cfaa20d1d523f6180422e530d8e064c326dac7031b6950fe476889f261d49860a5926123f550f6021816aa87750ec82486bd208550ee36286bf223950e671284a4a86f17b444a943587fa4d0e42b87fc89431d642d284a08347068c9a1542f8cda086282cd42f1e32418c1769058a85f50bc79b82db210950be16c82e11e4d50962d3811325ad128e43888190945507e3dd8598a83716444b8541980ae09540bb4a9187862a448a542158cda0852938c4f509f21c62760cec106a525c60898bc5110625c497844a3894a128c2909270a81f1d643c44ec78bfa1ddc3264ec5885e0ff2754cec51d8e0bec754466f8cde085a47dc54d11f54a8e08c809f014a4bea8f6cb6923d94a760108027017d3b762c287ad253936fe76e835298ab13049514b2b98aa2caa659c7af1b7d1bce39586f2921b153465945038a8e140a26cc4d912194b3e3ca92cea1ff0fd487f500d8a9a4032964c72f259136fe2c58dbea5334a643c74c03815a02ac60150efa1de43b435990eaa813073c15b54018c02124a206d305081a22ba9f8c76905e21dba9f7c74d0edd46b627d84f905a51dfe3bf852123591df63a6877c99431eb464f479999421e6464f47a38f461eb462753b1a2d209f49d84ccf8f5a1e8c66753e788d64fd29f1c02300520fd405f84b494cf294c19b8a66a7c31894399488b8092222a9ebc52f06614f3e1d78c50a78f1d6408c85a506e22d1c928853315d1474e2c291d297c31c145f052d789ee4b5a9e0d0db1fba088c8134c7386fa31ca25bc46b096d306e345876e983330646328705183546ce23591b309754a763a88675253947e62d191f89f9f421c85382291f9d09be14d80ab07761a6413753bfa19e1d9c8914181830207b29dec491091212ca05ac0b527e122b642b88ac8a1f0a84287473f8e021cfa9d8c46b09c24ada70fce1f1e8a067c7ce539f8c7237a2461c297118549be090926f005d486631d9218a6d704649b5539d941a0cfc5295395806a17cc0af5393867229c2286c04f0a194e460c1806ca4af0e7c92b5385809a46aa1a0c33d0682281a62ac3a718a94dde0408a9aa6bf06949a5531782a2053c1b5530d8a4623543ff93b0a5d3181430188a6a5731c0c95c47d98d361f6296cc74d0e3a4ef295ac3af17f94a9e2e88682a49f23d4449873e8c7f0cfc31f47eba49e1fac3bd529f8bba1a0a94ec3810edd4a6e02d802ea52f152497445018e021402943c58b250d4a4e1328202a52300d40af5289891a4ac2602c0ad180949a6380883ea4c31734017525787462f8a206c40d0a2d272e43487ff139549262fc8160a43f019405f51ed90c24a0a8e5c72f065d1dee2c4877a8c7f18fc28d51b9a47e49828d9c5310afd461e201845a90a3214428d4b998c7618e45cc51478b1e138c9c9920aa14b138c2d94e73881a4e3a70bc7150af215a495d840d0c06126a5dcc5851663153498647d98dbe1f642524a9983ca193a097c51d025d10ce31c854f112610cc2908e168a03133c2804a9186720cf45274523867e148a521c3b926bd14062c383fb0c721402475c38527611286250857e911708e491b4881843a49b2436c72f15d114062a7850090cb1c7c59840c7815602b452140818102031c739482382fa07ba3b9c55509ca16c2280c501110245c443288d51771031e09c80c68ed7224c291c63b0a3512863ac93cf08c70dc4103c66f08e504be4498522818f031c54b867309ae162c0978a27040e2a3c23280ad228e28f42318a79192e2a6493b869724d1118e8d988e310e212844454207a72a031a097c4d70b16461c45e87730d1a04bc852886d11d61dac529412f88c6119454784e5256d031e54b867309ae2a2c4118a97151618e45488a270a9e))) (q (q (ReplayFast.packedGroup 6 0x169ca5685db0d520d6408984f70f7a21d475285970b9a176c34085df0e2220fa1f6d4ad1d4a13643de80870052008c31583ed10a30ab4061483f96ae44d226cd43f124a13642c885b50f26489448b892d027223fc498891d271a37cc1bd858b0ce62484432890e8a97154c5e144d990a2245c48f85db0bbe178c2ea85cd09b2274c2a589d713be273c2648bcb12f5152e2ef85e30b9a21442ed85d5122e1f1c26c89d30e2213442a589b113b64e2c4e6454b8bbe178c2e688510bb6175448b87c709b2274c38884d10a9626d431c8b572265152e48f891710a21364264890d0bbe178c2e685db0baa274c2c285ab11321ffc5ab883e89b3247c1f983f70bb6177c2f185d50b9a274c26c89d71366277c264854b0ea20dec2c288990ffe32cc3b789c30ce2164c276849a89b3249448c84d912613a6e089887490a3245c74d8df3271a453429792c10f2624c44968921121e0dec1538ee70e020ce41ca88509d37008c48f802901824e342ef85cd0e221344498892d11fe24840568ee70e023a6aa1fc13f122d50f67ef9029044643729fec5531d494dae380899ca64745cc983938ea11b0a140614f979f2e0c2c8464f11a0b24c8c788946ca6474164178946ca5ab0fcc1fb8597093549de3ac926f8b42164408c92d6a4770784a1e4c918aea15bc2a04c078cca4c8a5eccc0f072e32025ebcc910d362ff25d8c7b317611f1639787c497ab47a44774bd385ea301a5e8c1dd27f92f2e2c2943f25a92f26120937495eb1e9c280473f8a8e18e439f4af39bb22bbe0678d888ee302343b887cc94531e5491d48ab828a185c45541a59b4606947704967a5f6085c2ec82d291bf0ce451948d991b2237c03c449f8832131434b849f20ad25969b5926e92bf15fc241926c90cf15ec24d483b84fa0ad2290c74d0b1619cc26b84650d2e1484433447b945211ec41d486586721524380886490772414483922514561554513949b0b224e642d98a2d097a0a9c3438a350ce623c451b8a33270e46c451183390e3e20ec5178353202a318c15a48f984fa18aa260d227264111ee5149225145611ec32b949b0b2237cc9cc88f917b225944b38bd517a6506c5e584c1015218aa47cc58b1be6195ca4d867312be2f5c5e48bd10e9a1c9447c495f8cae28dca4d8a2d0e3a1d344af4aeb8b1623e223dc555244a526ca588af315d61644960858b27322bc433987bb15da2bd423d92770e9a2bbc479870112c552c691285a9293628ac0408a32a95f164490b94ad8a5e4532a55c793242d526ea4d8a32a95314b43c44cc999924c12468c8d1271e17fc223864aa94f114c27754a58ba61cc416a832ca94704ec4f34ec5806e3b12a50c79307d13de67548db882e305c47bc549f89f613d42bb92f0979b010407f4bcb97960eb45e64133826a04cc29f857d0f1552760c89355031e175400989289ef30ea47bc549b8f4e28d2a4cc047025138661fd8e18a92f16442db54958b32021aa49c48d0e694a562ff9294a68f09ec9a34347860e0d1a4ddc541064626ea230c04b08c249b2a48c35905ad22de21780370cee50da01dc03b116d523e02e8078a91b112403d4dbd839e36f2a45c85d0fbf1f7c039519f8096104c8cf91f0a913078c1ab537d80864df2458c641116201caa43c42500f5521637882d4a90709e490f54818bf20ffc961d2c302b9336e0288cdaa8ff20d42be9282898f20dc2a044a58832131c252547d8d721b2c6bb547b80b648e294cc7930b3149961b39264907b20f494c44738cd211caa3cd41f0f7636fc1f64821a8ce2082a3bc4af0d5d51cea3983af07622b92a39cad307762e3a5b9cb7307620eec1db8ad31be62e025b9cb7317622e3c09d83a915ca37cc5c34ec58bda3b12192c11f064917062e08178a8a7185c32d825f28a516fe10691c30fd216fc3eb53c99fae3e2c12e8e7aa4af495c77281ad1c3d495e0a981b91c3d37367f4842f1b99494e2c98403093548068708fdf04be3e4a8d9c5a30b2e46ca8ecc0bd0f2215e42be84bb0a7a04da8cdd1ad227e1bc42bf519182364ab2650c7b31941455e8d2866501320862013c021004e030a817d02f16360dec587502f86ee0e1459a4b15963e2c52471c4f905a920ee2c38673252e1c048ab88d48fb34644900455d815e1f621b2c29b17f104be3a88703070a0cf415e871f025e15749e491d911c61474929412f8e3e0d948cd812f10750a7e14f82a1144d30fe3808c3e997b03246f04be18e0e32f258acb1516352d5e4ba8be0963f2c7c5b1870716ad2c7e381870516b12be6a3b8650873b495c1ce8b1f072e2be21cec395073a2bea815c5a50f06023ca39857e995340ac81786b320592c563808b14992b32541fd8c8897332e6450c863d195151de0408b98a4af0e6492b52a78b8e4a9a948cb17119530ae6158c9f192a1c1c6164c078bee4a425f0c9cf12f61c1c4ef4bdf97be2f84603547597d62bf41d58be497c70d8412d831317c551ce8bc84a908e5399e07a82151cce1e22a38d471229f453c86386b3219151c686590d30d924362971d47126224b8c7d554719dfe3ccc1118eeea49f1c749278e38a85350a48994ea9836a06a47704b719f12067479748a99d5222a45b84f1185f63c42a37c2e520b151b6a3682df05ea3c4aa36cf1d05d24152606c7a7181951ae2d2872f0a8215d43c548ad8066) (ReplayFast.packedGroup 6 0x4d5ca3586ae96d3197c3564b2f9a62347c695876517f6323c0578b6919c90c260008d0b15da34b44a88cd3036a00d4313849d1a3e473c2bb857509f213ec35786ad0cbe348c1b890ff078a05643fa8833165e0c2416b8b53860e0d0a597c5770aea15cc27a85650f76244c58b932d260634bc0e7873b1a512bb6576812b0002342c691812d165e3392576caed0d1a15dc2ba85730a6615943c8891314012bb6691868d093a15dc2ba853506e204c457683b116a61a5c5804b538002342c2b9853109762cbe046948295db1a6457d449d8002342c2bb85750ae614c4299853504f64ebc13c84bb19ca348c09b8371093a04b45979207166d12760008d0b04f2348c672812d0002342c27c85770aea0dc427d8d1f1a460d6c68d82d7030e3144155853504f204dc298857304f612ec24e8aed07022d4a24ecc51055a14d40008d0b04f215dc09b8ce504f634b42998575275e1274693920715ca06dc0da8d2919a641c62299070a40f0004685827b0d2e34b2628cd1f0002342c69183c50aee15d429a8279026e3394298857304f612ec6968533275e04b4196cb3d0d2e2d12184cd23078a0ccc29985351a360cb41ad830918a14766212842f086234949448d26a3a7000468586bf019634b41428ce4a3a3032467251cf85da347a2e0c5fd24e116e606a8cd28587036469342c18bce17dc9388d2e800313d400085f90be634940b7d1fd1a55000600087fd0fe214cc199853502de0cbc161819d09ea51540ad803d1a4a47f487f8d1e800314cc199853502de0cbc1618d23061a067427a82c1119e1fbc000924b02f234a42dc9455007a00d469292ef19a500060ce84f500020154a2a945719a617e469492ef1a490b0e16d91ad1a350b0668f8d23061a14cc199853502de0cbc0ce85770aea13e427d82ed06e20b5c68d835b05820b0c00485c0a26b00fc27b84fb011a4a6a897d0ff1a0608a467850ff84620894695508d8a4e504282cc5c70b921aaa768c4f527e53abe0118029017d329e26b84df194d22a64548eaf25fa3aac17a8ed09e233c44a369058a0c7418c62587af185941be00f8025017d418e3da87a7185d3e763da8c2a9e2351bc7884eaf91524bf417682f11d5d3c9e32d825f2696473c0ff4951839a254277ccef9208e1b1c8254ef98d6a1aec8224c0581563012710c42f1c4125a6153829b12d10e3621783fe868b0d141c6830729213b9e04684af00ca4232478c79711e13a6e29f90629d0b0e74a3a412f8f5604ba733c037286d30ee2fc8c3a96d305345b44a438536290a4bac03d12e9389601e94809b2f1cbc7334cfb8be24d42384c2e90e1131163d491d291f70cdc47d4be18be647423d2c6d50f4926be2fc89ae847708ec9034bd3836a2f4a5e8c65f11dd17d60f4945a807717d401d4bcb8f2a499a5d8c6e90e1927361fb89cc963b010c5e84b03847e4dd2103c2450e8d026e04d82068cdf026c33749b7936e02c2521c0af2789164e9699416881b164c206450f89ae143a4f1c7b3273d23ae3d388ea831f1e54a0a418b8316063a4e6d3e301612026398880886830d049ce49b1874e290a4d7c03d080112963bc8e250949265e0408b1c8313062419746f38eb61bca4bdc5970b2a47c24bac5f9124605724a8c05f268d0a161429328929717cc89e49499e523c8439b8f26928f3c840d68ede925b097c1348fc28f471e8c5818c44923f13a49c484ec923b247448f8f05034e3d1248fc1a1033640ea48ecf9d1ede06cc77249138b4e15fc29a8130921f137c26b8aaa802b053c00a8029012a24a2486c70317c1240e2f9932081bb042c06e4875822601340a5811b0b4e04c429780ff269a16542e683f325ae4aec45348738b9648d23cfc6a723b105c6124819102e1136626c89da8997447489186b3224902c6058937b121a251a180c63b053a1b7a058c0b112260c04492892d099614bc2c8926f1d4a1d6444180ed126224d42ce89208997362c47f44bf90e623d424f430191fe50fc05889131b1614bc752923d0fe60c0401480230186006c03d85a9125a247c2ea85cd097e0ab413c82ab0c9a240c43a84ed099605a470f44bf9b7e0f92180c92d06024ff44ba4301a7fa251c3cf892d123e006c6f989311242243c2c2871f0602247425f8cfb166203b4199888307ca4fa4623430192620c0407684cb19f5251e0588912928714bc6c5485190a226ba493ccdd15d11e7e49687a90162265c496879f0f52278c3c9892692830eec74245218f2e148249fc1bd036e367249cc7590b4a0fdc27b81192595245e27f8ece921b4e3408c8591005a4bc2058c0b1125921f644f8d9689b31c044e640b189b24dec05844d9816221f426c48758c7218ec4a848518e0226d2264cfdb1f6e08ac77c43ed9faa3ec41158ef2816313641ac84f7016216842c883ed0cae3a6a1f6c4d901624e3448f85db0bbe17542e6894312921c443d3870107da24fc268863922661eec354894b0d2e44ba1f6c9490f4e16442da92250f762504290894a8163247c058894709921ecc2a689490b0a16ac44c87ff23a624e2058c4d90052008ca568ea50c5602c4043885107c902c62e685d50c920fb49c18b6b295a0d6401685df1be60b5c1f9801b004601e405884ed25aa329443a90eb20de0d6c86348758c7643fa432c0a50d0520fe3ce8bb087db17541f685cd0c92)) (q (ReplayFast.packedGroup 6 0xb061608db88617306c2d542c185823e2a183c55118910b060dc8ee0856313ec471425789c611ac93a4251a44a1ef20a4c257029107d60fa8d748417237c51141f59af61cec6a641a3906620020bcc253034505be32f88ca8293185c0ba40f784a24cf2004c1df02d500060048d170b72002468b800119e2205c695923b0d9634a2019c4f509f650b2004c00119e208fc0008cf101ee082c0048cd3000233c407b930719da00cc0cc81c303ae076c6858d1d1a52015430a81491a4a10bc03987db041a05e4183830b23ae346a0a4c001116633c207bc009000233c469780f7029206640e181d703b6342c68e8d290bd61cec2538d290c2a334c02a8d25006e10bc45841598fba01ca0a4c001270a33c207bc00119e203dc68e81d702924714694414999da000467880f71a3a075c8d48d2509fe14c429380090c5e11746698d25085e13d454e40f78012334c6768033000233c427a80f70332070c0ed8d0b1a52015430a85eb0e7622b469282b1084a22c207bc00919a6000467885750ae613d429885332352349427f8a15035207046858d2926de2edc13d93af1a5a12ec5608697156500260008cf118ce000411f8cf0800313d427d81f500022f34676400181ee339400080cf1a2d00062bb853501ee04dc67280091a5e07d40ac80011a3a15d42b984fb0a6214cc0b78d0b12a234b425d82c105564ebc691812d029248cc1ba8b2b065905266918039078e34a42f78159043a000468e83070636346c17381610fde233c0a4835b1a3d0b0602f81e309f213d41ec819282df03dc6728039078e34a40d0861500ae0b043f7820d02dd0f662e3871681ef002469781f509f213d41ec871681c30be4079400982b2087401c83c71a5217bc17f81610fde08340fa80011a3a002469280e11a1610540f180f6882b0f1c6948615034207d402287ef041a13d468b941919ca0f6420a84490dae349a1ecc5cf226903de1e38d290c2a068407b8ce500ae05be0bb82671a4503de0fa8045078e34a427a805b00fa112469386c902dd038627b84fb03ea01140a6805f005e02740ac400982b2087401c83c71a5217bc17f81610fee216c3fa87e50fde08340fa80011a3a13e427d84ff0076109403f819903a2342c07b800901c2492c68d830705a50f1e0fa8159043a000468e84f503d24bbc692803d0bf20f1c67685c11a5e0bfc0b087f710b60b0c01d43c7878e07d21a2c57725490b0e212807e83eb0b0c68b80011a3a07d40f2849d19a600d42bb85750a660f645db8d0b1a46067c16087ef041a0d1415b83e30f160dc45b98a0487b333940648cd283eb334c69483d91a520b0c68b81591086349c4038d2d0d6607d2421c2c31a2e210c0ac480799a647446948cd303721274576888c8587334c1618cd3100e032c6724807900e2cbc212849d095e13b2597ccd3100e0f646948425006a06c416087ef041a000468e8d2d0e12342c0e9862310fe1ae4695480799a606c401a82c1019633943f7820d093a000468e88071a522bb44468d2d0e121ae468591f71a552bb60ac821d15d9201e0d880350582032c67287ef041a1afc6968ee71a160a6c44a449d893a201c6694aed88ea12344ba8d24900f035468b470984ae4d7a24eccd302b2000468e8709093a07941548d29100e349c421c6c903e9201e0ac82431a5615dc2ba85730aca1acc0648d2d19ca12bc48980c48e13159429383e3242d127666982b7093a06e40cf8d291a162edc8e8449d806a0b043f7820d068a4742160c159043a0b0489e4345849209f413c8d2d2696342a0fac2431a5505660fa8199068a0ae40ac41f583ea00d401c8cd3078e33b20fac34503ea05640008d1d093a34a415c82b503c6072c1248cd31a1622543fe87f128ae0bec68f449d83ca0ae21ecc4f523b10f1e27a84fb17990d2e2178e66868b07d40ac80011a3a15dc2ba85730a6615941f18d230f160dc44898d311a3e1d8c17d8b1b189e0ecc61241f59a5e13d438a41599a2e056469481b31a3e08ac27a80011a3a280c04383db144d056668f822b0002347427a81591a16066c5018087144e0f1c69141599a3e08ac0008d1d0aee15d40e98a030362334c9ae831b1a460dc468d82e106b62eea000c0011a1605640fa8d17029a0d1467280d5226a334a1a2c0cb01a6334c6938309807e017c0ea8cd483eb056468b80011a1605340fa8cd3226a033c67241f59a52056468b833302a601bc0fa91d282b3473c0008d0b029a13e427b8aed1a5a189c4a88cd3006a06d459783c302b2197c2f285e70bf6180c0af8d291a5e1fd439d88330695056659783c30002342c5768d2d12a2334c0da8035093a347c8e790ff02b21fd44198309039e2d4c9b243098002342c5768d2d12a2334c01a81b5165e347c87f91cf02b21fd48f08843106634ac1e1830909f213ec69483d91a4a201c697873b0ece1c241a28d1a900f13d4293922d0096123440392ae87b300046858aed1a5a25446698035239e06d468f90ff02b21fdc42d8d2b19f60f62597cd1f07ae00046858aed1a5a25446698627029a13e427b85310a4e2cbc32f85e50bf6180c3028d291a5e349422e873b085e3222597c0011a162bb4696895119a6127469594091a521b241eccd271dce4742184c0011a162bb46968627093a347c1848d3107b22da487f949b165e14c429a8527055e) (q (ReplayFast.packedGroup 6 0x314e2e5920c967319b43af4ad396722cea398cad323490626398818897eb0edc92648c38cea19dc55748639e660b6c83047d98cea19dc646469d8f7a0fa231fc3bb1185130e34c869717e912fe1d883b718a512963ec863e893f1a7426180af2745106631c854f09ba1c7425284bf0832127c43180cb0869331618180bd19893bae1f1901a8eff1dfc62a4183830607ba74dcfd72162096c7c54e89806a01cc9b088b09d0b1cec8104257a0b2095a733c3a507362bea262c4c5093f18e424f4871a562442236fc5f902bd127e34b86df117621c440c849e9c4704e44f54df980e228721b2c2a706c936de9c6941a88e32e2c238438d8bda0e32697c5891a5d15962b2949e9af714d474d48b1806a22c267dc03719f535d602594929a6309f48db4d1f813a1a1a5eccd1f17b11cfe3d3873e9a5f1eac9344c85829a527260ac06f24ad0e560a79190825f0e540974bef97de30541cb8c8498df22cc991475398062c1c0578b508b830fd41fb875288cf1704233439f873e31ba46cc4f511b134b68c2925a97df0e945f74d2b89ea4ba48f54d29a5c21d5a669c67319a5349e0a6814f050d34968f486829a47431c79781a11f11347e1d2839b17d9007600e819684af163c12b4d1b89c6482a162c541058a51925f7c39b17dd192e08f92ec8b7b17fc32545058b7a141233fc67f2669330633b867519811cb693f915f0e5a462a5c3c53f1a351e7e3cf811b01622e1a3cfc79f017a14fc09a4d1d8c3a2f742f44d1b8f8e1e3a68bd27f0a7e498a685c483091e15fa678cbdf048d0cd652e833514e133562e98cd490c31a9c058886099db1a7c0624ce59f161b1c7c64cd58bb21ab25afc7b90f5e2d7a669c4d30db9047608e80b9005d33262b48e22998f083444a455d88321572658c19b1e5d230e31d88c29803156c9184aeb8e3a19cc3a6879715d51c6e38d86970d323002644c5d70bba1ab2628d3d909d52b4e2bc857b06dd255635e9020894b1a5c252455d8536157228fc4dd0a3d0c2e2c2875106fe0c2a3a9c4bb01611d06043895482230ecc088875306fe1d02414cad3176520560e081b71b551dbe0d08db686331d3439281030772205447988f50ffe20a43b4876f27e20c62627cc4f198e1a6c60a4c4f8d324d62621c5cf1c2a0e424b8d31712e1306e96189ae97bf01240b54bdb82a2052c1754bbb83423dea5dcce0b1e7206e486b4b8f87124f425c6cdf9035a3e0a1a0c34122950fb61f68b8f044a2e325c7cb8f1e5d1cce3748732974f08947d7462d8a5614b43164b8f87da08847824b8d9faa087c80f4b4ba7ee2d2c844902896972d2c1108f0e97170fd41fb84b301612e269718b89171608841178ef697173c241148eea97134b8c988823127712d860ef91c49667024410c48498f9e2122582cb3327f62c141d88b6096674fec5994b87a55a24a2267c4cf07f60b2a5c1c54d0b552e0666488a68c9b18843264b73839247125b6c02d14052bdea548b6e865f1cbc085832f28fe0a1409a4adf89be1b82569c639173d2b3e92384e89373286c2ce8a14907f166407f40e9907e286206ec5d3241100b61578a0701ba03a401682ab055e02945088ad3265a162c3c985a9284e28640408703159e511c572874d0d3226e482b4ad38f262e9c571813b1413020450c40dd81ba046c08f87f3046a164e1b5922f06e103761578a07047e03721d7c13b1705037615782ab005a03a457b8a1915a60ebc06e8a05075228221d7c7930b261eec50283af15c62b7c2c2854d165f31144f0c4df13c12b4e5b68b2f01ba164c56987bb02762e2a597cb81165e0cdc38f87bb171a2e2c38184df17712bde01682af15ee2b7683c8f2b15ba0bd417990b708463b2257bca1b06fe282a56ed0791e560b6c82d40e9805a0fa206ec11b021604d406e94a523b500b61f180e90b322bdc19982ab055e36fc0168a05143a0ec41dd8b8716e62b743f98b8896e72dcc380870716f52dce50c854916e52e1e57187f317192dce34c8c428b2751cc99c402d8b320abc8be87150ad215f42da85b725e2029432792b109d200ac016823f0486183c2c94b2f965e0ec41d48b86965f2e041db8b8e81d32bdc1f182ab055e28141aa932d0fe620d45b9857d01d12bde1578b5315ee37cc9964af7855e0aac1f18b531be6166450c8b2f282e45f450d87150ad21e9c88185b50b6e2f7c8db8af6965f286450e879d165d2d265a4944317592d4e15783549693510c3d38bae965f2d245978a0496934cb4923864f0ca243e2597d32d015628747449101236e525a57bc64f21f23a240558650904b171c2e8882483772bdc0da81bb1e0d2bde80981b11e412bb63df85b691cf518490286da91c7138c46fc58f0b6d0dd63ac8374873b0e7474288df07520ed459648dfa79e2c821c8d38f11ce0e42061c28300b612bc04a80c2815b32c40568b48919f12bc27448b18bde06e489e48ad8b4a168c357438f8bfe0e3a421c04b12f5201e30081db0c911f6e3ed87b50f4e2fea3edcbf90f5e304226ac0b10d5a1354354432d8f5a0cb23b0caab261a285a3abc24725c6526a345c8fb146517063aa875710c220921eccaf707b22c322dcc8cb0d06181c78844f78e064c0a253c61524211276454810f1e2110567048e0b0ec238121e3d0b9078e41921ecc3ab075e2f6a1e3c3611fbd0cb6269868b062d) (ReplayFast.packedGroup 6 0x1fbc2c0930f041a470c44c80cb10d23a0c23f888d08d2438407b87091fbe3e4c13f92f882b302bc0ac84790ac23ce40b585a91e720644a5390d703424a347c949bb864615020b5d0dd007e4fa47ef82270b5226ec867816b0d92435a4ddc03f27d23f7c11394a721ae13bc22490c517f232022afd48f00fa110422889ba88f343748148159015e11e42af883da0521f4606d90ce8abf114c26dc6cb21ad11e641e819189be433a0b5d093218a11e426d897482b306440248159047e05ac0cc91aa82d7382c86e8b0321ae08fc02493e9014e3f7c04686591d0605ac8e48f9304ba22dc45990c4894f070c8d5416b9406070c2538f9282b306440248e0b015e40a40ac8199037e05ac86b443f843a1f420acc159066b437486b86cb205105668148e0b01b240a470583350b52382c277844f087e10946ba90c5006e012444690e102b23e4c0e4944082b3015438481591005064670580af0322291a19ac0cb1d05036606c90ce83233ce470590dd1abe358c19a821d044e3f7c048855f03322ee40cf81b51f26421c311827326ce0db40c8831b2381157e86e8f39066a089c7ef8091043a4884870855f1876321e35990d698774fa402590c5084a024491090e118760acc15a81e507d130ee13a82731d063e4c1358c3b0ff9157e2d4855f09de433a2afc0912442157a439c04b27d1157e87086b721b90cd679c8e0b0b52137c867855f066a35d4643483d8b5213ba2afcf391c16357c6b181991772067c0da8f93210e13ac2778bb70c4651646bd841b0a820c8c4398b6f0abe09ec41e4c87990e435a19ad0c5219e16a470584ef084a0cd486b90cf0b52321e0648e83111a320635990e0866b05743fb87dd006a32047c98bb70669320602a807298d708744594c598c0e09049be4c0f843a319a5fcc88d12a23a0c7c98bf7834216fc5f7c7ef02b92e6e10e940296a710ac1fe46858c3a07849154557843a1a1a15cc6850cca2d2a085ce0b1e722ee40cf85fb1b7a3e4a05cc30d249502be08580b9015e0ae219ac0c91d050ae619a868721ba3e9415c829f20510cd62ab8335040a09241ac82431fbe087486e88531016469c923821d00fe382c11f8f391206193c5dc4335866a0acc81483eb053d0cd619a8557a052491c8804335856e491c5cd802c815f042c05c80af2636155c19a8bee815f042c0578b5317db52541f74b53815e40a405c810b066a2fb45a9829b15f92d4e14d8bf8815f02e408583350b222d4c5f680af17da02e40858b53066a1664958910321892fb605c85570215062e0ec81db03152d4e157868720c24372057c773018a02bc74149438eb21e3493f84a90a5a16c22abc3350aad186e8be89f28aaf491c64a433592864b02085cb8701721fcc05c8b8720ea155c0858119017a08148ad85928217186c085833521f9042e30d8c8b18b22fdc085829b219e2d4c64e869911c223dc460923119352d4e8af888d1a2d186e83a8df307d22d4c1f540598c3601640bb4be9895e4aca5eccc8b19260fec6434b99854e0a945c94b87973227ea523c0d52051140610e80a6897f087415c418ba896435a05cc501295e155c28080b917d1042e26b8c8a817302e405e862a81732e1c05c81130316042c09b8a47111a438434c8ac6831742e45ec818b097e2fda5c3cb8717d3243c8674b87817218ac8a6888d170d02e605c855789d6433c26b9072817302e408983031be62fa485c84bf0aad2fa60c590b88aaf2fb41d68be88317320463583a9181d02e66f981130aae04cc83a809d025202e41f583e9023600b41578047047e51a40c58f391c16067c7c9517da6ee2a82057c0af01564d4a057cb3d015e2bf2881d0ff15a532562cc92b1218a04e464a5101819e035474193a71c152fe65f9808117f143fe5468081152943f61a99086a1f329040408a48a113003c2bf4b05852643e2504c70721c514065828501211228244fd50f98dc218ec01650898a022c145048b98a0eb1a1c5e790dc97332aac04093029413166492392c10a5a3e9486e868728624dcc5cc882d0c0e28225ccc687286220b45cc507389d632e426690ce992b27d44fc83fb13e531c638093ca8a034c742cc8c710272491c4fa89ff13fa27e428089f298e34c745f7c59918e2491c9588bee98e32a342cc9247256243140408c9497df2b4c8624b9f8b164fba5cecb3b0ce62d0a582cb05173a40a42c892470b6e2fbca1890d70d7e2e7a5f7c591248e16dc86e90290d722e7e87088cf019e3a0a5cecb05173a2e7ca0990dc9413435c03f8651177228225cfc591242e14bc2968599248e4ac486285b720c231c411f8673173e0aa485c8bef15a6020464f4b9f9abe358c03f8be71c162ee486b842f173d31c65589073055242e46388b3b074a2bfa638c3a7076631c2839cd5f1ac62f9c5cccb9921ad2e765828fa521ba41cc81486870b3220b492392b1286201fc86b8e0b0ca22e64a2581bf01022e72839c6870b3220b4a10802d248e50c403f8bb89f4b16649239061105a3e9403f9065a05203547055061a0c2230c51a50618ce619d45154fa5805a16644169247173701fc327823f17712c1698e8b9b263a43745e78fa520520aac5824fa581b6033c35c90cf1f073a0c44690e0979f2f3c83a8cbe979f19d43398bce960b2c1485c4be3a00241cc87e8be31f493bde9c7848b0909)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf445c8468583fa0fac5cc867b8f7232821efc6a7159e525a0fec6190c3a07f430081df0c8e491c1f786cf21020f7c6508c990cbb1e9c64d41fd8c3a1d5c0a7866b07d607f41b286a709aa1914274949686cb16443ab866b0c3a462c69481190eb216944a192a124fd07f636786d9219213ac14d86a70fb5042e045800703fa042c1b285bd8c320e4630085e886cb1d5c335828106ca164430c861d0c9e1dcc35443658d9e2d24799819b1f19042e08581638542526a085c1fd06ca091c0b1810b0c321874923864682171b3c36c8619219248ec446810b1c090d9614186cf03fd07f6357905901ba07f402491fb0b7a4f742c8877317da0e441b286cf1f3a436a0fec75703fa187430cc6cf0daa43422dec29b1825131e2d384c68ac320dc09a455f8472494209bc837026d151e6cb87d48a4b4b042a8871487cf0f9c5c983e7172e1ea45ca44db809202948d54479818211e48f944c18a6615d43c440f3a47e01e204ac09501e511fe923807e88f3018c0604469809200221f3c3e7175a1ec45d94435a386514a209c0d515dd0f9e3d587b7175d0f5611690d0866b017c01f855e862b0c546d181bf1e610c560d981b11c0506960d281b1033636e2188c42509d10c3e06d90c884ab07441f3424f884a4a020ffc0cf1cf906462cb836c8317109420940f384fe487a06fc0df01e505a60a79185285d042e0658e7c81df032472f408b800e022c81180af8d6a4092045c0070d9e1b0c86c401182ba42fa003c00701de00440458c590482181c705937521ae02bc0cc81ad02d23e4c0099346815f001c008808b015e31647058475092e2c0c10390c521ae070c0c580371d8a3e4c42e80550fbd022e0778007002202bc79c808b0332042c70589511f26068491190d682173ce432f806f033e2ee40858f930c3a2edc8b492cc811700440778007015e022c70581911fbe25447c98f390486093c7418bd121ae18540ff93430fd1093e121827d10760acc0f183e88117022c06b90ce83230044077800704ee4be2045c08b002303bc00380af21ba004486b81911e7208fc1278c671c15093e0c88f39047e09547c9824f03aa3f7c23a848d218a0d2c12e8e83057309f42578d3128ee1f340848b6a84ab09ec0e182b2832307547ef82270322382c4a88f93034225447c9861503aa3f7c113865924223a0c13e805b0f9a12bc127c6c9219d064623a88b10fee216c76290c50d921234867401181de001c05781911f26187486e847516063ce40ea8fdf0cb2089c1278199033e382ca3d8e8300ae02143eb880b002209548624011807a0042127cb031e7207547ef82270c3a093c74185bf0fde240c0ae8e0b218a079c12ac44d0b79093e13e824f219e035c70581e716da0ada127c27d16063ce430e8475091a12bc86286ad12ea172493941d584ee19ac125419181de001c057827b039e029415940ef815e43840c881d5000e06445e480ee83ab075486b41ff8bde11d42488497219e431401e8b5281df438407790d7032202bc0eac4910d7a433a077cf3903aa06448708007015e11d48ce8f9301de48042488497219e43140b08e0b03ce05620b0c5f9007a067c02a842d286a4cda0acc2b328f60a42077c19103aa0562008c859234e050c1f885f9135e00440b084fd01be03bc5e68ed283ab0644121800683234384003819121ba07546434191a1c2437400381911606321a0c8ce0b21c2437479c824f1f26321c8708617033e43740c882271fbe00d42f9821d015e09547418ec304d61ff415c90c5091a07fa15cc85721ba17cc0a1865508ea0fc44d7888f09fa1bf43718ad721c50956003827504aa0794159425584ea0fa415a424fa1ba3ce48708c870322087486e82271fbe02440038273042e17442e491808323438486e8191190d092e11a92dc8323064458180068323437487080070322382c0eac1d503ff1adc86741d583ce11da0c8cf390be6438400380af03223f7c0ea8f93240201540cf8617098205da0eac0350be611d45db81cf1d060804405880f234e21641ea81610d6e2f84867848d218a26bc1fe8707084a3b1c87141918be6001c11a81911f26067c9908a030fde07941069087057e42e20c8c091000e08d405781cf04e6280c1099365036a421c18d92a2800f001c41e416b843a2f420acc66511dd001e045800681ef0754a2f4007800e0cd206cc04300be071c03c4089843a46aa003c0072476419202cc4530d09001e81487d121ba40a483280af08ea123486284db1e7200f486e9029045a35746b0862f06123e4c0cd894b12ea306c3f78547041a470c35c90e101b23f7c123824b14064d6c02c81e9000e022484340d9897a01bc6ae8d6101863a0c12a8057283201640b98619086a217c44383152171022e24880ae811319642f887ef0fee1fe410691c310b60f540b9935b10a6100433d8311061e022404585890ea21492057c0af02b205ac06c803f01ed05ae40b80d903223ce481486870b52529c86b81b3097a19c410e823d1fbe05ac870888d09de3a0c2128449049e02148628b5b1c4a25d43f78581261e470c44c81ff10d2197423f416ba94e1afc86b40f78486347c05340d9a826205c705902901b2382c81485a901ee435c06586bf1f0503de79c90290bf603dc10e82b881ef35d486285f90b5213bc21284bd036219c49908e2512ea) (ReplayFast.packedGroup 6 0x724229804309e103be579841301dd16f621284ee8ae7035c86444a78c3a12bc8c5436580ba235a191c5f5291e1882162c56b10cd06ce0d281b31dfd064e8bc86250f0e1aa200ec629003a084a074c623100d022e0ea82c480d7022c074806b014a064c15981d7000e0fa432e41938116001c03580e90cba0ab426d40e980d60294003808b01d2064c13981d50566073c19141938116001c03580a501d2526c04f819312a204cc5b64193800e01ac052949b011603a41918943176e0c245b64133a90637cc2cd40e980d6027c0528597000e022c074813303aa4d9c8c4819302322d1c6aa86b51ab104ce045806b014a03a400384a72936042c1598b9506ca079c38486cd0d8e0ae4099436586ca526a253c00701d2098e1318b9488774c546678ccd0f2e332a1e8c6ed232e04a21b2cb6d05722d7a191c44f0645064e6ab86b51ab503a633d808b055a001c074819303aa2d2467285ff0647434435a90d28327022c003867b01d22d4c15686cd0bd22d22074c67b01160ab4003819303aa03a2162d15f06c9064e33d808b055a001c03580a52936064c13e8b490d0a17a45b74193855a03a64a1847712962d22035c08b00d608fc02484a7011601ac074823f00922c0c44580a7011a001c6728b9527921b1c099cfd904ba39f2074c06b0092022c11f800723560376156865c80d7001c04581330cf601ac33382c5111a075431380dd055e073c0e5949b26d21c242a58685032e1cf46f98b95015651145ae40dd8cce04cc162808b00d613ac2d184ef08360acc0508627032601a40119357011625440a6800707a2189c0c98069003e4d5c06e905901d219243ea831b064612c438b87a301fe0baa162c08b00d613bc33d8133000e0b1415781cf0876526c384844f8d761b1c86c42c58cce022c03584eb0b4613bc0998007056602745b88c510ae615e4227928d058a2e52227d41715ed0b1607485bd0c4634349b2844f0d6201a41628323064e3c443d143d18e5e4b24a3584b1088a113c1e84667811601ac27584ef083619ec09982ab04f609e462893a10d5901ae33d8133000e022c41e89430d9a2edc0e786690c4e0a149ab81930e5e01ac3c585790cce47725b8d3551be6520a41ec2ab04e609e441e4b5b96e241f2334c61d0d5e1aac82c866924ba47ba3ebc04727d9152e7e09081044e3c72099c67b000e022c09984ef0a962e543eb82af29362d6c15c81d50d0a042c5b6825d08a63f643638fd696b713bc131843ba7d210ec04383e88faf2d6c15994a7046a2e4444687d69723252c016454b89de13ac20d82ad16920aac2a582b903aa17a6155949b055a042c34285e908ee1c242ffc6c703423cca2f4c0c90fbd152e9d09153129504ce33d80070116250c36681d502660abc0f38b5f293504ce00389431722022c0ea82b3014204cc47280070d9a193c4a185e90bfe1874358854b1a3a106c82c845f172614bc2b4857d16d641bc9784b95972a302c3d68c108267001c36689430bd2416409987d7000e4c0c5cac7b318192e4e22f852d0f152e4600389430116075433d82ab04fa20f641e949a96df03440cd4b6d8fbe03243424b5b856608d45ad4b5f8336035c3ef4b5b856602845a487d711ca0b025a9c2ad28f60b045a4467b800e197633d865d19321ebc665465d8f6a1972584c4c717692bbe17a90cc95af13746534a47948e3de47bd4a47948e067c7548f1c948f368c0ce8dee9297252c35a8f331f1a067c702494b9f1e3cd40cf8e068d9b1b3486486c7218d1b3636686d321a1250e4a190cb0d6a43224a1c6c10d9a436241ec83d0335240e7c48fd504b642ba3dbc2631e310e461c887b720fe067479848d19e3a067c7bd48879e6a089c7ed485f8b8e064a2dec5bd21a639ec13690b090b301943e6480f901e42f42188dfe901f10ac2168e028faf203c3eb48539cf60684720483d81a21a12384c70921a120968638f2f03723802407c80f1c9a096c72a480f84ce09847b147df9b4638141138dc685bb1f6c78982dd1d551f6e16d82f31d7d1f5e73a8f8504ba3f423dbc7b70721066e0cd90c88fab1f547988da303823c723eac7d5036a06dc70147d5a0fe06e46f74265a1a63f5c1328e7a8fa3032406880048f733f44795822721651ede0d581a11e3916f62de81b91c0e36241368dfc8b7b3cd4720826d1e550b062de82c08f631e24a0782148eaf505c41281948217042c7c647099e62089c7eb45bd8b7a06840d68da28db3301458446ad8ace15eca4c80a68d0b39f430cce41044e39522decf311c06067c7c542638b7a098c7c7825b1fb516f67e890b504be3e122afc4c10b4a505c3c7852d16dd0f4638a860e87233e2c77081b71ef5098e13482631ec50d96a17878c83373f541138f2e82173b841138f628117042c003819b011506ce0cf8dd883370fac81181b30f321b1c8108e9303360e4430081c908ce3db478c855f03fb3eac12d901a8337408c36390210c3a1e6474986cd203e06cc3ab8eff17d2397c0cd86a70502119c7b684ed08a619146ec819f07cd066e3ab879903363c649288d17014a02ac5af8b9c8367052c0a7875683371d5c3358d2882c7058c0cd81a71e61058e77081b31f15042e003810b014a058a085c10b0116001c0fe85bd03fa1a143ab83eb0d9e1b6430c90c90c3a0d9435884770502234486d81a52166)) (q (ReplayFast.packedGroup 6 0x16a450c88d71421207e2c88119014204a41f1823506d6146e072883e886f148c2c88119025203b4052851b0b521e1c5578ac90f26491c2cc8aa3086e2afa28dc81f0a4616442cf80a5023216842d481f706660fac3c986ad124e146c4fe8aad14922af433983bb0aa234ac816451b8d8218ec381851b11a620645e5869913d2020452048d78f2a020243ec71d0f2a4bd240fc4fd0a46164408c812901da167c05285a9167e0fac91f92f10f26048c164836b047a1ab42ce89fd155a2924339881e8d5b1ab4565452390fa148a415c82b114233bca4788d700f1148e2918b3f158a27ec5618b470f261e5407a8ac691bb0814143808d188e337c01792610b9a47ac12345238a4621f66f98b3e8a472d2409d89fd13d61ea438189fd0a9a27ac0fb89e50a46029446e887d13e92d2609d89fe967f07dc1aa46118a9a306431d85ab0c22146a4b1c71d0e9a1e5438093bb252d23864f683b713d120ae68a8b3e8d4b04ec538426f9e560b9c82d41f79056021c94c8087105615447529317055e02cc1a68119283651e44b980a5164608f40fb820504de2b2c539831916c62c1c5a683b705361a9218ccac906322ab2137c5a904de20464f6808114d509be40885a90d561c0c3a6826f11c227d447986730b16258a137c08122de09bc52048118b521ab2137c81104dd20ae4158b488dff4e6c07d86fe96932d240438b538b2a362c7508970863319cc18c4b49969227f45a489fb069a02cc1998b2b814a27fc4f68b2b13e92d26981813b168f02040528aaa96571c7c6da4b29935a2dec31e8c329643197c35448e191c2280257bc33b252d23864f688e113d11ece3d98b6295e718ec19d90a091cf19cc47347ad8f661eb46414adf8f5a1ecc6364a918d6640fa4b3c7ad0f66312a37fc52d0e5231221d4c3b707522a2237bc699076e3e5c834469392ce164a347cbcb259e1a4c34786ff0dee468a4d8d099061a43c2493c29b1361189e493862706490cd69c98a9283a3074419a4045808a523233dca910cf50a163ca8284811708d404544a78506129a3edc2ed0fb5299e0869390898b1e74262485984f221620b8c19902e1239e3cb88e68b1b027c68f455d89ba1572183c58d060d281605e80b12559278614d8ade93770a6c52549b1854a28124a5c7ad19a5007600e902892871e4c00e43b187360ec227fcebb207213fc826490d9efa3b8c0da8dba907b19d46f4446788ce20f405849038b2e47e48c648678f5a16144f08edc8117024404548538e0e490455e43e795521c041f3483d8d4e505a412c13913e9207e055829b1cc9203e3d38080900f0fec54545498f2e15223d0c7a115291ede3da87a70f3a328a3d1c7a315921e5c56547b18f4e2a5a3d0c7a115961eac56647a18f421e6c5644625965618923d1c7a70f3a2b3220cc79d08311e1e3558ac88edb1c5c03d4757874e399a38bc05d00c2463a366c92302bd1b1e31c924e8d8327ac0408a568d5b28040408ab08d5727fc0408aae8d4b19cc816468594c20cdc53a467b94ce452a0cbcc71032d19a641b914c876732f473243b187660ec457e46678b923022261c4c317ad0c662c583188c4b18949a48c5c87732d0c1dc8c5a8c4b26c431246218c4227f2314d00701aa3792313ccf7247918969858b208c432b2c1d98a848bff139c8c345e98e022aa22afc13913dd0c1640f830489471a5c25188bb1a4115263398b9e8a8f0e841d38b288a0b32ec9128cae89ab298c3828ac088270ee419b8a2887cf243461c42858a921c042c4850484cb43fc4f842558b22453429785b2832f16243b641338272279206ec13913f903360388aa0800f0074003406b83460d0a00ec65d01ba0074066827900d60a149aa9417087501ae06e801d019a09e4032806b055e10ec9538197282e023409941b3901e17fa066c3eb0cb9007600e80dd251a095200ec1b301ba0074066855f0875033600e81b300d6033412182b2819b488c3108b48803b033406e80ef039e06cc0358b9508761974157941722be1a1c00e826509221352066c0dd01de073c0d9806b0cbe189c5b486ab172a197415786870a8e45a42f480cd0da63f5473c8261215d033673d8e03019a431a0d9c65d01ba095413d85c1029a0ab40d9805f0eae10ea0d9c255055a0aac06e827b082601ac343820709222d240d9882484ab104c06e806b04aa0fac10383e725b60c52190c3211375095632e80dd04aa03ba310c2070629104e209806b03f60372209c65d01ba073c20945e9892213ba26ac1b30d76432a1c6c0370719037632e806b01ba13541f581d50486504c5e88491172a3a6c369890289e33f4c75984ff1fb9135621d806b01ba1a9c35284d507d60ab413e82ab17a218845a484f10bd1188603583eb0556124434344d58cbe052c30384d48bff431c700842f2175037603580dd0876457c8ac45f58122454a131c245011a49ea06ec06b102e03741f587b70512037606e826283671b4c36090d282b3006401580fe81bb03745a48159034a00fc035948f02c6069468787e108ee17d40d9913519ce034c69945f582ae193c22a862081e70104079415980d6090c0ac88ef0ba2055a0acc159058106ce80f8cb11f11058e0b18f6d22a240820d2c1b3034a3db22f4c8531c9913c60688d22803b00743d84315862a3bfc6ec81b92041104e0e983ee8393) (ReplayFast.packedGroup 6 0xaac534818f14ea29ac57a8a6e8557195c2c8939914da29d45358aeb14ed04760558a75015604743d38a72823b02ac5398171015616a40528810815705c405580a5086e047432b8ac90f46195c38f82ab125e24c45258acd15462abc4dd941b09ae0ea497b42ab8b224e645258acd156e0c64557411d815605c432b87a30239063e9c68485188603ec25284e8823b05c405584370cae029408e818f154229245658aad09ba19cc1db829b0d321c94600418f8b224e6455a8a4914862ab208ec1710b2202ac089812901da028421b8657014a0274155811d066e117c2c5859d0ce6135c1f783ad243a063c47986f510d2188454e851f1489117e5208a9b076e147a19bc591022604a405b855b07c904765528ab1126624d42098af5106e158408e80fb15810aae2c88113025203b421b8657014a15549cc83370b6612f420983ef0556295c5758a5888272ac45268a4315710cde2c8939901624c5ca0d40ab816e05c405594270f450c661db849e815702ac0b885a9014a1e1a0fbc997187902ae0b880a503ee1e8c0b880a503ee16a435680ab13fa0c6452f40ab814a05c42d481f70156186c2a784dd0b521ab439280b728561b04209845e815702940b881f70b2215549cc85b3097a02aa155c703066e2072055c5a90d5a1c9405b942b0d82117c040841314822a9c28c80ab287107de05b941f0f76491c155882d08fe4ac4327869d0f4e07da34ecaf303ef03340fb46218aa2121445384bd2241175e14d869912950fbe3928a3b14fa0ea41f7455b846a2c8a22fc9f513d223841f7c29b0ce6156c34c89bc875f23044de42ab816e00b41f7417185560ebc22f8b530d3a16540898129108e028404e84370b4e13d405b8b6b0c560f94297853d0a7e00b47528b090bae26444b5897913060af40b8445fa6060ebe155845f0d3a02845a9809d086e169c27a80b716d618ac1f2852f0a7a14fc08482af005a08fc1218ea51612321403c84330fc238543109423075e1aac3b3897c8d3b02dc34e445f8ed6117c3d38ac48ed7117c0528b8688bf4b7c09d89eb066e2caa21bc0b728550aae05b82ab0d3910ce95f833b149d0ebe5c6909e855702dc1f48765046a08fc05080a5005a0abc15585a50aca1c5405b879309e61aac1d781130c562dac08d8c8525e22394297853d0a7e15a43c8927d08be193c594890f1c3d0ebe0528b870e2a08fc35580a50ed610cc1d787ad15be259c19b8436875f1ecc19f813b075e2cd2219c54d08661c543d387c909be16ac44d889324321ea23e4c23f0d551ece09d8b1a8f5304ec5864765816e0f923b0c6c920411aae788884711511a969e98c448c4323446f745839ea642840da8e2c8b031a64972920528c1147634c84d711cd04863ac812106e112966c885608867160c2c08aa883ef2ab455e8aa10c7a38620cbcde3019e364a088ca5d027627aa05bc111005a02dc6f98dbf0b2a02840898129013a159405285a7229a21d4297853d0a7e3a9469593e5098d04460cc80b71be60d5205bc1111592044405b834d1432065c2c88111016e0d340fb84a50f26166490b85b7248e11fc38a9459019a2a1452f8853086512965428a5f054a0dfc252941f0b32188477544a594be0dfc38a8abd10a614743444197a606044605b8111032e16441a68a1b13fe18ec25287930f46166490b85b7282e1c549ea945907d634c423e44a594360a9431d85a90d564894551807f0c9e01c43d944339c5638241bf8b28832f1e9c08880b7069a07dc199843313de27ac4f2875106fe1a9431d83e3032e16644fc4433822216a405b834d03ee020421985510b320f8c25287610d4a029450846a58c760a9435247618b521d82352c70306fe1d92252ca0b14a229f43819225214a29ec2528a7e886704442d48081016e07dc38a84330ea216a4040834d06661a9450a8a0714220dfc9129327032d1a962d482a50d4a1d8605286c08d4b49041bf90e30a3b0f8c8134433814a29f2088c103016e0d340fb811114ba2a0c1bf80a50ec104460fb854d0f521614214813b165e27aa081cb49158902de05b8a73016e36fc0fb81030b321e4ca0f8ac9150a27f456581111d81040e98180b79b7e07dc19980b70206507c24284bd0b321e4c2a885a90b2a29944f68a77010238e453588f5244a10cc5344103816e040c96f8b2482071a9405bc7c91b7e16643c9941f03ee0ccc05b89ef13fe280428e8ec0816f36fc2cc8793283e16a40fb810301020d5405980b71ce22a1a05bc0b714fa2a2491284130a9e29ea3e4c1f706aa02cc3e4813b13de23ec4ff47c98f922a0a3d9ce2d07c6377a291cb5111e22d92078c84701e110de1d787a902761eca1d7c82b18320ebc26f8b8518ca160421b43af8a460ebc568482b91f61c7c09d8b1516b2137c2c0900c903f04ec59a47c9958a27ec53880b715851dae09d8b188d130dfc504451d875a1a2428e8a288ecb409c3e490208c231d947184523988a1c0c3b588e8886f2cc438f861083ef10dc102836b188e0aac98b852303ee046409480a51cb60394050857516460c7418f831b11ba4bc41438067231d10de29181f7066610dc3f9811f0cae4c5c66e8d8b0a5e14d4a0d8db70b22207c05281290b9a175400d88750c9220ac4ad895912ba254c4ab858b0ce6258a21bc52303ee029440f8437143616442cf8a1d13ca))) (q (q (ReplayFast.packedGroup 6 0x27409741f79cb604ba0f9c5c717b907ae64b812e816f15a416740b19ffa435a03dc943217100a60fb8c4c804707cca0081ea8037008c00d938d1249008e2d4847b00363a9429785950bb6177c5a98b6b0ebe509200dc0b700361ebc00d80b70f6a277a00dcb5701620abc014801b004616443b9807b0b9a175432385df0e220fcc8998e35222a10bc48c402980520a0c2e685db26fd00a615780b1136e0a5426884e5005209544e64295816e0f0c3df82af136e177c2e6871101620a8c14a82d9136626d4339885124ee436c1bd898885b30abc4db80b707861efc14a9277126202dc1f982d906f619cc70e90bf07f6273a16cc99315ea263214ac5cd055e02c415180b70bbe1c444e284d9138626ac31c90d506f649dc4c54283852a512205bc0b7134a00b41418295855e176c2e68683136d0a0e05b868b134902de05b82af005a176c2e68683136e512205bc0b726d6268a05bc283016e0a54345899a852b0abc05885db0b9a163c4db84e30d0600b457640b7855e177c2e687110162176c1fa82d9016e26dc8b180bd0cae1a0c97c829504860c9481390311f720d744c242d985b20a0c15785df0b9a1c442ed899b0d0200b43dd896122710b66141879305b21e9c4e142d98c7e0aba141c47508da00a434582d8805317342ed8681055e02c41f9801b07ee00a48c984e522c20a8c5c5827d0506236c0f093ea88db173423a85db0d020abc2ef871101620fcc34582d90ce6464c151896911b6079c82642d99346267457a8998855f0abc23689a51346267438082d90a3a266a26cc5e9138511b609f846c85b3176c2e6886516ae0abc3e38e930bbe1734388913900361734052812f0542414c15a82d9200a089c4578f5c88db0abc74985df0b9a1c444eb89db09b216143e385ab014a11b489c45ab855e3a4c4d082a713ae13642ef85cd0e221f1c82985db04861a0a2c2c9c113ae13644ed82af0a3b3a4c2ef85cd0e22176c34087c718690abe157851d13ae136401685df0b9a1c4405885db0baa1a2c34192d509c2271a28ec9db005a11b633a812e855f00b428e85e3025e0abc3de85db0b9a1a0c2ef87110cea1a72157c02d0bb61734341851d0bc604bc058868b25aa24e425e84e10cea0abc4e7846d13250abe2c2854d0b5622643ff8edd055e2622352c73b20991a765ab91388a3b178c01685db0b9a1a0c4ef812f01620a8434592d509c226d431c851c8d1700b4a2445e38bbe17342ed85e30baa274a05bc0b10bbe178c1fa85cd1a36458c43080b68c7f238c05846219bc210bc81c459d885638422a2c2311e1d147649089191262162441e447ba6f623fa236c54510cd0e9628e943d1f7608a48274295921225a40168295025d0e8e23691e909350e661cc8afb17e20e9c5f5439987320e8c63a4399966e0e94596420b87320e5c585412f841628dc23d8df3144204bc51a859d14461a2c512459d8c4e11ea2a7c35303e5103602488c9081a1c3a1dbc113060602c4631420b84162414483854f145e165409789e7022620d46318a23143e28844b883b7144a28d43528a328a9f153c513813f025d153e105854f1be6279a2a7c54f112e2064511949b0b3a18842a7889b1126225c40c8a230e4a13f4a4d8a3517ea2b9c3a08a0315ee2bc2310ca350a9e225c40c8a230e4a526c5fa92790d1a287c6628697145916768b78a348a9f526c097930f09be04ba23dd4a3025d082e09d812f946228d4519812f08f603b42ce820b146d11ee1058a3714621644094811313ce28c42c88883146228d4519812f0e02153c23d949b0d8e28922a7ca3108f6153c51945c1870a421a2cfc11b140a18aa105ca310b3e289c9c385910c4e044c8d88129041603b45198a35293604bc3bd93190ff62f1c4748d2e8b3f28c42c8941f0f76167c5108a2f146a526c38a86891449160627987bc883306747c5412f945e11ec2c0941f0b02106451a8a2713ce189c8d88a25144604bc5104581883228d4a4d863909ba279c51b871d0b02287c483890518c510662a88a350b52526c09c8a270102507c23d8a2b214a28dc516874d0831156e242848d22e5104e1498413082d147e11782231fae3f7439d8fc08a3b50f4110822f20051466a3185191eb208a477d4519844a08c480144a59cda39ec39d8e80893f1acc35b911c88bf50ec82891310dae449221bc4372076411435b9046886f10dc36486bd209510de548903c882f446436286d12251104e35f86d7223d0fbe36186cf22510eee60a8e1f082e369a1d6c2291c790ea613a82b2866f4d9c5c4431991662e0216cc27704ea1702157c2a113c505c654087db05de0b6475340b7a53a3abc676402d816e05c4a1387a3005902ae31e8cb4805b02940b880ab005a37cc2d48786805b02dc0b894270f460abc05b80ab02e2509ca158df3014a1d9401689fd140227d44f4863b0e3a1472157c0ab016e05c4a1585a91be61d94157802d014a0c64327861b00fe18f40388e2d0f761ab470883bb21f10c662c885a9248e15549cc87bb0b66104c25e874d0632020431f8a40863329246018ab5155a0eec3bf417182e202ac6f99302855704641b8418f8142443a0b8c171016e52820b8c0ab1be6040c05580b707ca02946f98b87121e1534975889d11822c14339811d827627d2055c1710b220274055811d014a044c09480a114e6) (ReplayFast.packedGroup 6 0x241e4a18d5e920b1244a4b47a98d0e221210ec21d0f51103610e8b3282db08740b642af843a0aba1b0c21d06c10ea610e840c814f08740534023843a008a0c7c21d075104be0c7812e8633087418c402d805a04ba47fc21d251d1a4e10e86928c4f087431348fd843a4a9a47dc21d26d117d610e85f48e63087439848f5843a2f3a479c21d18a5064610e819082d308740b448f1843a31ba33fc67f025d23be10e8d248c97192c097481b843a206a474ccf1025d239e10e8b609193087446448e3843a2dca470c21d22ad237610e88ee91b708749b3416f843a05ba2dcc21d0b710a7e10e829e91af08745ea48d3843a4e123b8c21d0ee1234610e8c06919b08744af4461843a118241dc21d1075232e10e929091670874a174215843a0852337c21d0cdd22be10e93a4914b08749824875843a232a433c21d25f5219610e93c690c30874a024855843a48da429c21d2819214610e93b2909f08749b1483d843a34fa41bc21d238920b610e9250905708749104821843a33da40fc21d177d1d1e10e8746903b08749834811843a497a406c21d1149124e10e84928fe708748ca42c7843a0b1a3edc21d23491f2610e91d68f6b08748cc47b3843a462233ec67d025d1eb610e9144848b09140974241848204ba39bc21d115d08e611c812e847f08fc0974243848604ba11ec23d025d0286050812e846708cc0974235846a04ba104c209025d059e10e8166856708741594213843a084a15ac21d0569086610e8218842f087410b436d843a0db2154c2a9025d0816102812e843f000439b8221043e33e239bcd33044a33d2278c49107a90e367c28dfd215a42c445b90b284a74ea42788223122e42fa080c1d703be07740e283330296087404380b3069a22cc8cc84fd0e6e1eb41c6801b081a4c1c0808253043a165418c85530a8610348a28101260e03b43c98c6f02a61ecc3da8a730e0624aa129d0d51c12409c7c890b72186436c12988b68f6b0af440f8a85060b4ae4381830511a91ece10e88b316261ecc15e8c7f0e062ccc9e047b398d2317c38190d51c1210bc861438da012416c82e8de71eee417c1c68253198e21523d6c0b30ed70df41c48a868e6f087463780070f5a1dac206821d260e04048a28b330ebe0e949898737045241323b5c21d18de001c1c4837d1166088411785950632154c63c840d02024514599876b1fda10bc6e847ad86fa0e2464147a9808e049445a926c8f37033450c477fa1021cec868477384523eb23afc76b0ebe41123b5c221045e3fda2d5c5ab0ed608a49e08e85201d1dae7dc8fa90e763eca3b2d0f31fca08a4858475f84523eca21ac20d08691c964a190dc8e3f049c84b4719a1923cbc116901e8e2319ac2ea401b803620820c7c01b031d02d600d80b48d9f006c6c846c7803647b20b4c01b02d1131e00d84c68ac3006c2b04137803604da361c01b1a5919fe00d867e8d83006ca0d46a5803620da1cac01b07291a7e00d940a8d3b006c4b2468b803625c2343c01b28cd1a0e00d93c28cd3006c466463f803624a22f4c01b2555179600d869e8bc7006c40645e1803645022efc01b22e9176e00d91848bab006c2f2402f803600ba2e6c74d0e3a1c049dd873e8b8f4c9c550863d143102ae31d80aa8b8708849da45aba08a1a9480a45859b363b6c0d48eec8b0708c42c18df7033a37022c1c1b5033e3e021d3c225074d147628e8f4d044a3fda28ec23104523bd226cc4d9036e2eea26ccee103563c7220cd07f08323cc2268d1171f3e06ac84a41218036048225cc02d0d0d11ee2c1847b036e06e46fd447b9b623ca2236d1511dc10f562368f3107aa4082236c46d045608c4822446d9e9a08bc783446784523eba1fbc02d238d0fd679b8f57045e3c3219bc02d066e04ba1f9c2fb21550f861f08aef1e5d0f8617682f11e910ec61d892b516890f1e4ba9114874f06d46e743a1813e028c1ba439b8bf200f40db842b1246515a1bac01b0cd10ac6158908885bb10a41be811085b306d46e842a38cea0a8a053c2b1014e49b40129484855f119c6cb42a38cee2d3a14ac4cd09ae137c65c407b904e2812015c07b005624520acc14f02a204641ba40a5814a04ba015c13f0056056403d814b02a238544858f1106a604e48d888fc805701ec015891482b301ec48a402b82b200ac09c88fc805700ac00c8885107e01ec3df415980f6267c4ee829513ba0564149897700f6267c15189d9070a1e6c3a683e1109e206425c89d4852b0e9c1d0839b128a26043f9898e82b305644ee89d900f6267c4bb814f02a20abc4df829507360dac4c742af8296053c12385dd0b9e219214ac5c313a905660a7814b048e164403d85e10b9e0a542a8871902b22f6c442896f027224da14ac5dd0b9e0a542d9417182e20b72151c33d13a90a562488680848f091c5c4812e80f700b40978295029e05441b583c70bba052c2e782d9055e0a8c03d8f13044e1a0c7df43c787120df44ca43618b9e4a7a16cc02d025e17740a7814b0b9e1a0c5c442cf89be263a157c14f02a20dac488407b85460a54016812f06fa053c0a8836b029600ac00c836115ba3cac1f182e700f620fc76442a3852a00b4097837d029e052c015801902a23ef477782db05ce3f0475983e3078e20fc4a1429592da00b409785dd029e173c0a8897d0d060a0e33a8fbe813b)) (q (ReplayFast.packedGroup 6 0xf7a04bc10702820cac01682b304e6063c912864f029e0f8c04f80a300fe257c04b8669275a14cc29d83df00da177a04bc7bb020e48943c9802d27fe4afc342809716ea19d42e6432b805a1eec15986f1065610cc95f8a068283041c0a783a107c6027c912858f005a16840a082ad04ea09cc327807f12be4c9c5bb909b0cea2b8a0a0c1d504960db4333814087bf053c04f80a3244a163c01685a1025215fc46687310b66039403f852b0a5e25a20a0cd4d1a9e1acc6a54107805a00a4053810707c6155c2a588550b22012c02383b522e6220c1568140820f0fa42cc80a7005a021c0838301075f0f7c15941078b32021c053802d0566491c32783af04ee041a1d7c02d292e491c2748599010e193c960852b014e0acc2c893a10a02011c094857b0976063c083c557005a1464083821486031e3c664878c820f1e7431d8a1c814f00b42ab824710aa02442c8804b008e26148b988830432176458b83e5010e465c37782eb07aa18ec503402986660f94016851d0f76041c2c880a7055a155c3c98293066622bc47d80290252220c2ef804b22e6050418088c304fa174a0a0c03f0aae09cc0a0840c8603187c2ab85a911861e1c3568e4717961d3406888f7082e0eba014c02d0a3a1eec30f81070b22029c15685a90aae1e4c14985a1008e4fa447f85010c22023c3a583af0c760cfc10a864f0aaa16cc25e83011176206482b8028875f155c4618a1d1c8e063482b812d11ee2b8c1d78ad88c3f18ac442804711fd041e01688af0f5200b42ab80a7055a164447d8107031e023406093990a43193c151c5c70429041e2c880a7055a00b42ab8333020e17d44c28855012209cc08c8125009608648b981418bb21bbc58b849d12be281a083c591014e0ab4016851d0aae1e4c2d481072732193c57c8214820f14743dd802d020e19dc33a8cc30d2e32ea083c0a70a3a00b42ab82ad049216a43dd87930786391c0c6812d020e0cec0a087ed108a0f0434b89f6820f1fac34b8ae4814f14743dd802d0aae041c053859127321abc47d87cd0c560ed410a82a31c8e063409685d3189e09b45858aff0a422c022e9cfff21b208947aa42a38d5e19dc33a86b30546330c5ff8c0512810ed646d81191309029e083802d0a3a1eec15986450c8616842c885d3014e26142bb8098814f0acc32186450b22174c9cc81cf0aae0ccc47d87cd0c56187c2d0861111023b5405383291e220ed440f818c8c3f15542c885b3088e16a4023896714c2295c30dc80f13d5174e98b81190bb62622083c02d0a3a1eec30d8591252a4af49c781071106011c7438500831b263c85941078aae0ccc08388c312fd041e94a938f0aae199c12586110566073c1998a39103e4edc0c686470ba6187430f810705a2306437b84d4831b16842e5818d1102005c16a8fbf14a1186e384851d262e16a401685570f2616443608119130a085431c861a8e1300b446d802d0a3a155c3c98215115e18e43d485a90c35147619983e8842b1474384421391e200b204cc66f042a026410945cd8b1217324cdc8fd1efd26663e9864e932f48942ab4995804a005c28049938112059c00b91be932306dc77482291db5263e4c78229044a3cf24c7cef104623f9a1ecc0b307c90ed651c83d9161e0ed460b4493892621862e5913e866f00b44308336931b2d54611498b810230b2433c669243600ba164c2c910cd1a4e5e28df3022600b43458c47002a1a4a4c4c9850555026e04d8c1d048d140e1c383791849133e2819255099d2616094804710a9260e39d90b0930323ec91c4829815620a24bed2e1048d2586086932a8203040401640b9835602e2157c14f055d127e35a849e8867066421947318e6200b2378c6f112c1254e01e9248920705344a944a9829e12a2131c04904c522b618f93008bc74c5c2f1487d82a21bb42ea4797915a240a251c79709450c8e0f483228fd72b6c5d4808117450f1609c902e850b1fac14283c510f925e6442897780561a1a4b8c00112e208841148d4092e334cc1118d5492db06846dd46d992da1b624b7cd890452361a4b6cc0526d925ae8bd80c713d125a6036802e92cf22a48b9871492cb3e0484d834b211d258e6fb82291b89152e2a589631dda08c47e54963844a08a4791496186d22ce24acc959152e0de45434959870e0e0453c47638ec633d4681822f19f11d8e3b1822b046235023b1cd55045a34ca308d12f000235541138cf8882b10543b186111c691d8e3b187671c6512ce4ac84b292bb257481e46ab8d0631da166c49d0d560b34788495fa51613644af8583035a070476f495f8b064a2c6d081ab1b31256e4af896112b636724b0c22d045e368a4afcde11b5608ac702495d84623c124adc2311bb1256629591e692af079c15b40858cb602149494953811a019401747118a5a4f5a254c61d0e2111ce25484728c9b17f4326494ba0261acc80b4945835e377a49cc5090e2924de0328c20926306ec49881b91df924d621a87ee92671cbc1984931837e06ea497ca050ac124ae13a862a925304fc54f49258cea040a491c02b0741248609f8a52923303ac01749178cd6086248ac60717791dce48a8773205a08847f34773845e1dca48ad0b31fa2088c80d490fa05a3dcc12d8fb4921719ac10b44378c0e05b220bc8c10601104e21b84130d96105a484cc6b0935) (q (ReplayFast.packedGroup 6 0xb41e1822921363e8c12d81a305e2232489542cf9c52380c1148dce8577096c0d1c055061a0d0c0d1817284ab0f0c1a141f598d600b2035c30d00d602e20cad0b7130641e2049c81702f6052c016809303ea50743da804911f623fc2ef863f025216440ca41f5805a265401683f703860f8c194809302f6507416a85cb2405024e1fb81c307c600b440e804d01260ca48da80e518d606a65e180fe812705ec016809309260daa049c02d103a06a41fb81c302f600a442380930f7623d47df8be318fe31f43818c22812700b4026814b012623fc31f4093805206a43c980930dce1ab2049c02d009a23fc2808025012607d447880fe83eb00b40bd802903ea416490141f5810631447f190ed045242ba0d4c02d009206a447f862a835316a40bd8581009200b428080250b5205ec90185cb05aa065646182ba831b145428b417b805205ec01640159b160054352417b849602f62e49202810712f414a844b15ad00a601484bd010602f40bd818d099a135c26e8504831b00a425e8083017a0a5426684df13920e820bdc17b0052020c0168675031902f605e8303026a15ec92c418d8c5624ac05e82950742054498b82cf06c23efa0bdc083005212f412a4083805212f4156879301061eec24284d709ba06340bd8195244a163c2d9854315422a9454e85c70e02162496c41958b2216cc2aa8a9a82f7020c01484dd09ae12f40bd87d3195506360168675118605ee9128aa281070ab4041932c82af137c26b8ba4810707d4041802d0206044433a8b8e8177108405d84b4810700b42ab817b02ae020c15683e3005a4ec40b588dd0cca198414882ab248a06320bdc08307c600b420b8390805300a40ca85cf005a0ab43a3817b01060f8c2ab83a10352040c99683df072106a60ca8029005a155c30182ad0e8e05ec338808307c60a4c3c987bb015639cc03f81a90b8e4a2a0d4ca1d14321c742e386e1117e224c5078a150e7e286a0cac1a9005200b45de86610556020c0b682910aae0ab43a3817b07c60a4c248849728f60eec0c6845b0f76451c0ca41a9805a00a40cdc665177906361b0855707424cb408184290702291a0bdc029055a015c0164157855a00b447e887e8157265c016405791fa055a014c1f5005209d405582ad0c56015c9964141916615fa036c52b0a5e01b2074c11916fe15fa02bc02904ea09dc04182ad04920f8c02b80e909b2106423b8b5a81d30f8c12482ad010600a413b827500ae00b40748141046242547c08477034222e20a0cf1f1e4a3c8c23b86b3028103a60148275015618ac981833f0221015e0168a4712be160c37788a300ae36840648e3e80af0d64315802d0786015c4868ee91c7604b433a89fe80af06a46d28dad1b0a04b4186861700ae05ec42483bc815700a405582ad012e2862055c02904ee020c15683e3005a03a44cc9471077613442fa82310cea48940558f4481d300b404183e3055a00a42d6818d12be16bc3dd8275029e0a4c07488b9083200fc11886750122025c2b08f3b1c8a04b45b1418d8c9e1bbc91289850232228a0a0c8b9083208c479040e9829e18bc31e863b12be02442fa803f244a42942b08651105232dc2518cac805300b408480e907c600b42a58083055a050450c8029244a1482074c02d0212020c15683e301d2066c0c681418a96050403f8453042a13640d589908547263c3dc41b59c8e1864118832e833700b4156947b033605060a0854a83374cb448083a081d30f8c016854b01060ab427580e928f602f49968141948e160c19d8585035208a477440e9805a23ec1f1854b01060ab4315932d247203a4523822904621612084c19b021208a41188ef282133fcc1128f4681d305041d3822505b1020e084808304f209cc15683e3005a0a8c074854b251a18ac9968103065619d40a0c7df036a3cca074c2a30212020c13982ad07c600b4074814d01b20504024879e82834cb4081832b0cea05021d3c32f01920cee6cd82291b550cbe1d68e46854704243de418d8c564cb2084c08304e60ab40168109244a193c0fa82a28283434470281c12101042604183e30f764a3413982ad005a042432781f50a96041c10a8a1919822052084c02d04f218ac13d8273055a0a4c8b28165019b00b408380cd198206340968e46819b2d342918b62810700b42ab802d11fa467413c8491055a081c04183e3005a042494687d5265a12144658a190fa21292041c27904f609cc15683e3052600b4197833b0aae07ec912914700fe171c0a08195074e10cc04180cd040e36a2219c491090906562198a188213490c09a8109032910ce50e8a13098a283a19dc02d0676105e08183df8712044219dc2790c550cbe13982ad07c600b43dd88fd065605343cf832f258d0cae08184f326e107d615683f682833f2483f8225040e3c82041c02d06760cfc0419243022248948a388f327f2050450089f3098a27da0a0c47d0282459c26a4141956e1c045594083810629dc9548a6d22ce18ac4f6409787c6041c91287bb0b1e00b404b92f922b2266c24884890cca0ab41398883023212142d980ed00fe423437885b916fa26b49454097820e07548a383e3013e48943dd858f005a16840a08097055a092c1b685c90bb2199c38981f50cea313c6bb873b1b01025e0a08107005a0acc0c782730656025c27a855b024a) (ReplayFast.packedGroup 6 0xd942ef417389ea47f44b8412b825635f20b7c09d005d00ce0198344825708bc6a340f1929203c47ae873d1ea103c639d87391ea503a64a190e2819b1cdc01640b996960fb4369926a815b00041108d3880d72e6c4844057838224fa014c027005a00a402b855709220fb443a866111fa01ac0b7821f19e6087446583cb22aa49ac049c6d70d7a024a055c02707c9015e013805707c9024e2649025044a3c2a02bc02d0052009c25c80571dee02ac043899b0125015e013802d005233cc10f84b909220fb4244806b00ae02cc04380e92606144c16e812511ae040c93587030dae409a02bc027005a00a402b926b012f4c0c31d932c8127171c935406b8932155a031c0a3025500a6123802780d600a41f1802d012e009c05c8093015a018c315914d0a5e14f4066810901e223fc56b803f0e9103c68a6853d0226165c235920b0f06244a066d41306c20e82031c5a300c60334a0983610b2e11ac05184b7096a1e0c2988421043a17a2031c2b30b46023409185592906018c47d842103e2165c235920b0c3a05ac3c28611071e126a049c0970f7a05ec016802902e602e4013809700d60f8c3c9819503ea080c3c286a3005a065415984bd0126165c05184910c221e5c092802b0bd244ec07881748127024c5c342038f2214ec8b692a909761f5c28041f5805a0234837812329060ae425688fb00c6472c3c893bd0e520b5c0ba41958c56453415c853f0f2105ee2b4857d025225dc2bc81730172009c04b87bd0f0605ec046809f27b105ee3aa857d0ad204a4023802d0a021244087802d02eb040c141842882e702e404b85808257027c01740b9805200b446d8693005a024401487b3004e168c33788db02323b440ea8097017241bc09188c511f6165c07f8882817346cc9ec4027805a00a40568097004e236c97c88650b2e02e2013c02d0052009c31580ad012e01ac1f184f3025606d436c82a3004e06d4096862b05ba27a433a82611fb104ae0168027005a23cc2798393093a18ac08840cd819a0422013c0270ee1033606881b481731dc427582950c56230c74780b921d902b63de809780d600a43dd80ad012d02e60969176815b00b405682b30b224e6405c88fb020e0ed430f8cc10546048c0da812d160e032413082671ba207347b440b989c6451c2428256815b504c47e91e5228d025e3dd806b00520f8c3c9802d0d5e04ac0668475244a009c31580970ce24be405c8491092e266c2a18551119605cc36c875302ea05ec38d85890e02065431c80ad0d3228fa0cad0f708fa3fec96c8261161505ee0bd8ff9044a3d3a0bdc38923fd05d6357819502ea420c86f873b21a505d6136871b0e02435431c8a3e82e71abc0b98175044a39fc7408e771cf639b473c8c4f0e361c1c1cd41759c92391435e8e4282e7397472c86bd1cad009e06280270741025e03587bb005204ac066809f244a164435785a1052600b43158173012e0db43a98ceb19c608c46734173854606d409686d90ea619d42e9826d147e2c2c2628b00819b0a4c016941311fe4fa4066412b8b220a4c016801301461f34a0983b5019b187c06640b9a826163c24885b28127040c21493031dba1534476889f25d501ae1f1802d02f60fdc0ec881700d6024c4b18dee812700b4014817b07ee07641f1809308ea205c0b9806b038602e40958dd11b92371c0ba8a390d921acc133800b1ba60ae44b7417585e223246ea412b88ea05cc01681d9038602e430a8199025638146fe830d04b605d402488011066095490188c90b96382417b82df1b2a379c359810f01ca0b4c703869f20b104ae01680b90c2a0f0c1148e13061a096c1ae81751002212c1de812b025a3634062859708d631ac186835d04b618540ba880110960ef40968d8d077e1dd441987fd10ae473423a8e1b093617b4a3b8e2f0cb6080c00183fd0c720d2205ccdc11b7208a46d9406b87c605ec1fb809308ea205c0b981c303b606640a58029005a01ac05c822906060aec0fa8f9b05de032402982d91c9d0aee016822908ea01540fa832b04b60aec1a582f111924442195c2ef21d10aee1e182ba860708a423a8f812116096c6358964817301ac1f1817b07ee024c23a881702e6070c01680b9210241e47bd825b116e41ec24686c920f902e640b817b07c60fdc049847502e6070c0cc814b005202e40fa8f8705de03240298e4d05b30e8409140b988ea00b402a82ef18d600b41e190ad061a02e440088c91066430c39d834880d70f8c0bd83f7012611d440b8173038600b40358fc11ec63f4402a80b90ffa31ac42b8ec51fa501ae016881702f60f8c1fb809308ea05cc0e1806b1f963d8416c86c91f8d0b667e1848d1f8a22dc49682671f9a0ae4729406b902e05ec1f183f7012611d40b9819905b2015403580d71fc612347f082ef885e3b1401b948a85b3205c0bd83e307ee024c23a81730386066401683c318d623247b28f6b1d8a0bc439d92e680d700b41e1861500aa0c349a0806b0ffa0bbc178885718d63b1475a881d1fdd05ce0e181d903b6066401683c30eca0b3c0b98ff71fae3d9c7e4830d05b2068c1a1826704d220c472c8ff910ae0ae47f88cfb18d63faa16cc2f111923fea0b9c02d07860b6483f8f8b061a015412d8173034601243fe880110ae20cc635873711920d2485e85e721aa00dc382840085b3))))) (q (q (q (ReplayFast.packedGroup 6 0x39c20683b7162d033601683370f66039a053c0cd050600a40138015012200b405388b30eb64aec38a85fd07aa00b404b8307008e21542ff85c6819b02ac1aa802d002a00a401382830122003c05384d111661ecc2be856912b60ebc4c280a30cd220242ed80cd091a1292066c60f04a2193a053c02d00520054013895b0506029c9968029002a009c016895b01660a0c00a802d0122003c06640a7804e0244007802d014e02cc066cae1043102ce14e81f50dde0f540dc8f090d663c2a053c06d004e003c0168a1915c2029c20682510dde171c1ea4015815602cc141802700520ebc01680cd010e0d340808c6b002a362c026852f031a0c643e491c0816702ac05980cd805a234c14183f502cd02ce055833302a600b43c9808701660d34080821318d6033446485cb07522f0c076913f0a862b84968930302061d2c984870307120c144638a7088c333841178cd687cb3ec4114901e8507009c14183e485df11841774283804e00a41238049005a0a0c08c810101110a0e0138029048e13dc01680490252165414144f7805a04944698087069a040407d8592844308846e844e989b21d7c11782290d923ec226cc4d90da21d8226cd0c70d96407a26ac0db2045132681190d10d7e4362258c5ab08c2147c2e1877e85df4f04177904c88c34f04117822120010bbe1148fb8805312e449182ef00510f4609d8aba8053205c01442ef87a2456417792d10f7a009c8ac82ef097212641f2849115c2385c96880ed0cca4be424b802d271e1f4c2d988dd1b7e021c03f871111a2118414e85c70fa2398a230c087143a26e450c43f587ea17242cb888308190fd6024802d019a182c387828287a312e424c888322b10c7642f816685df205c007c3f50122003c3768027005a31ec682876307a2465c23080e508464bfc093804706d20f9418e836d0d3a0bbc1d988ad08423dc2230c00f0dda465c780812887a3009c016800f07ea31ec3b18d0507a20544051802d012206442cf859701ca108c97f8125005e0da41f2831d063648fc68588ad069a142424284b111b24cb432688a087eb0544013824700520e8425c400f82a2003c25c83f5074200a21fac02d001e0d9c1fa84b90b2e4bc4016800f06ce12e42cb80e502510fd600784b90b2e00b427a846100520d9c1fa88a70a5212de8ac83691169118625c85970b4e044c6f984892336144a1fac49709710d9e2be85710aee15ac1b388e08767465c09480e525e1006e1fa8e4a801f00b4013824701220ecc007806d09a2006c2cb88c2803700b40a884b700362492007c02d004e0ecc00783f4876700b40138e4b048e0244682846100da0ecc26882b10c4e1322268c759116512de0168d05048e0ac425b8882876715a42cb89950bea4e6c150879110420eca230c02d004e392c007c7631a0a091c0a886f1001e165400d82b106ce11849c784c9822213dc08142b18fb60ac4206400f804e091c378802d096e1ef42c881291106003c20644b78ec634140728047024a049c5e688cd12b6129606b822a89470bf417f8f3287eb0fd4118822d204d096612c840c889732a422586cb0d7243d2225c44b21e5126e09f8a0c892700ac49741c1a51606dc0e0447d8ace165c62844719bea375c6d0446383c612fa225c6bf21f501b63dd806c88671b3c2b044298232165c361441983ca12fa20bc7af0b810f462cb83d087d34b4442943e38cd224ca1cac39522b50a1e02d805f050e245c14743d38cd20cc21e5c7b70f410efe941839c877717dc2fc910c85cb1ec454a42e185c23cfc1728f1485c30bec170906a87730ee46d18daf05ca367a1dcc3b91bda0bec6f343b985c20ba470443b59aca35a43598d66875f052c0a7824685df118c2bf42df85de0b7a1d6c4910aad0e9e588898b184d08ae38c895d045e08ac7a340138b2a004c07e838e816b02d49fa802e871f296c094434f9bf22a921a2c0b508e10d0e02488fe86771f7c19d8231044a374219fc3b919450cbe4838d07046235f2195ce7b1c9a25bc45b8e7686073b941188f9e835b06b476d43018bc21e2217bc48d10e50bc61788f67033e373a178c1b9034236ca177c2ef1f2a067c70842ef837225b216fcf3b1dc606b46d242dd910e174a15dc835069d07060d581c11b31098601382b48117022c2c78261092201b415a84e322ba0c0415d857d0eb21d544ac806d03aa09ec2cc9217025214bc16e810f12650b7638a83530cf63f3c83c908507a630aa15dc78b0a5a247a157d0d1069642fa130c8df0117525c180806d056a1a9c567406da84e00b415d806d04c2509c0168107055e022c01f804b008e256c8b9808705b3491c3cd42afa84e1664043830100da0ebc016408b80da09840168855048d01b6157942700da03348ae858f04c2195c016808b0602166490b85b7054634c40439459036a460c10a42af80da0334130802d048e0abca3c40cd80920332036c8df09c6173c8ae858f04c2509c32b802d0b4a0fac04583010b32485c69881f3010e149c296852f04f62f9c03f806d05b20854151918303690b662cc8087005a012446985e88577084c0248283810e0222136c79b04cf105441482ce84c3241425c425b871231ca0b8c1711501095e80e8dd920420d2c7b64255870a0ddc543420392fa07d6335865f048d065605583e882f7016c01741758aee) (ReplayFast.packedGroup 6 0x114799946903c6118c7678039056e09e413a8f8d1fb210d423b87ef23c64342008c0450d1a15cc702801101be078c01d947081bf1354864403b9e6651a47678039010a118c6aa8d5705b242fc2fc803f274e0c8c21286b121b6128c962803a802301147999081002206bc0db819d00fb408c8688bb71f19004602285731c0a4204164805b1e660044767802b0072453c03e815f0bf242fc226928480fb15cc70280451e663b3c01c82c90fea1f940bd80df1d9d004602285731c0a016c799868d00820c2486880f70fde0ccc123808503ce01f425f844d00210cce2b98e05008a432434683330d8a408a199c08504ea255a07bc30921a215cc702804521023ccc106833301ee3e3415f90b28667470c10680450d1a3f641238085176e079c7c684bf28a50c2635e90c885933ccc43182f300563b3c072817a852308d47ec426b84be4d2c40187dd00aa13740394201916205748688d75217d07460e8908081a7034c8644045808a07fc81140459cfa3ccc6aa8d5700de381401f8045046a3f64100880b234e1f3c14890c9059209ac7c6830927be07448688449210217bc85f81b7007a44f2164c199039a0b22135c26b034211dc868429180de381402282351fb239f410086bd21a2079c40591a70d1a021401f8f331aaa355c15b82910c464d749ef844308aa113419090bf0d6225fc4a942918d1a0a42022c68d00de381404284bf008a079ca384085804e0c6486e81e7089e4342022c06f1c0a39f47998143107a12fc23190d10332073484085ef0c263e3413587fd239a0ccc2fa899511f63f64022865b010a42fc1ac83f1007a223c76186e305aa218a199c1991cfa3e3413587fd10ae42047998475091a42fc01e83fd135e3b0c21284fd05e646e4767406f80de39f40648e048633009c23f8724860b12fc175c02701ce1c9216cc44d15310b261358f8c857306fc0d890d1106e3cca159c44f0da61abc27190c8856313e410f814f0cca1752143cf4b219e08947fa40898f861e645a540378092205c4648089087e1cdc635819921aa43442e485cb0bce42f414381d7181e070c83f8e031f1600dc14ec0c91cf500de01b80d7218e0a7442e83f111fe1fcc15c84751fae434c8a184010cb2097c76688ab26961bf437286f91002417c4198347227d0a7602a8805019239ec3f982b91fae4cec8694287887e0a8481041698bfa05a443e836e8507003c3e341a9808e04940938ae1211a03940d440998ad615dc08c809884cf3d6c1189136827b2b4c5ec8807027907060e0826684db24c42384267a516099c3b78da084cf06e44a3425b9a2e166c8af417b807e02340bd425982364cba128cef90daa0fba026c04d226244b435c9048849700b498e404d8f4a413c35986cb20a1002602680088433407c4aa90248427173c2ee8681075d06461e1892114b90636246804b10a9059e04e8683071d05567118a5282a71eb410b41078c06066a079c39f16cd039e01680e70542297c01680f32406041c007949709c605040c6924701ce16640368a630f3a298452a8675098a30fc89c40e781ce00b40a9837d0712003c2cc815506aa1c5400792c10a5e16442cc80f3005a2a1c44181190de63a1c97882c90bc60ecc4044155831a0642073c0e7001e166404381550e2a3c420aac00f0b32021c2c883b30dda06420a9c00f0b3203cc01692030282054c0c68191010e05540b34191805a03cc901800f1e2222a4023851a831b003c2924167805a041c16c847f06750556016851900da457403f864f04ce0854136834f0f2a20a20a9c141005a03cc9018153001e166401581d50e2a059c206824b0e8209cc0ca81550b1e457490b864f1b7e18b437985d482cf0654336800f0b3200b40a080f32406054c2d080870566084413981550b1e485c15887111b7d055601681070bea0b646608e0482a7003c1f540f381e6039e01688f101ce0592079c0f3028312e4007858f005a0eb42db40f3801e05042cc85910e2a03cc30741418b3216442da92890b6d03ce00785990b6a193c073c08703290336891911d0d96410a059c25b183e0e0461740ab8156383c872842f21d502ae0558e0d0862439a055c42d0b3901e600787c0806300f4a2b40298fb6050200acd050ec60642007c02d004e00a41d78283006202ac048803f0bea165c00a800f1a0a1d8c39881910b3e01e403f805f050e4894441810300fe489499680f30166494c0aa838908a611b427840b380fe489408840ab806200a401380ab03ba00fc1418091005a3414007808709ea0ebc2fa859706da02cc96883e9050e177a059c02d050600c405585f5007e021c1a687bd244a12143b68551091a2e845e140a79af251f469e86b31a8900c601882830052009c00a8091005a1d8c682800f075e029c02388550322049c092873107d215fc459875b0e821a0c78b870d01664e3c3de40b3891a12143de40a78062009c00a800f014e0f640b88973010d029e0188027002a003c14180a705d60f62053c259005900c61418029004e0054048802d12b6003c1d780a7019a167c01880470096039c175801b031a054c20686530dde02cc1ea8a19129a2de42f586390c62035427f86f9275619dc4484153a3821a2a073c027014e0a0c00a800f0052024406683af0b3e011c3a28027014e0a0c00a800f0052024406683af005a)) (q (ReplayFast.packedGroup 6 0x10ec93f915f01ea4b4439492131215021e0738101005a02c41978101005a02c404b80e7028a07540ad814f0282021c4418687020619d41ef8010810f025c0ca802d0b2a11f4043818e8283040401680b1012e039c0a281d5032a05042cb8595010e063c04188c32245050601680e7020202c40a28097012234240ad814f11060db43438275020619d489180d11d4502c6073815b012e053c080802d0972041c0cd859707421814441848903520da45938110812f06240a0815b02320dc43ac843b0202062425c8597005a056c08c819511e6220c1b8856f0aea235c1b083a101620dac89f834d012d0626080802d0a320624073815a831313cc3d14145835e05140c48f38828b051424041af803a051482741a19c8608c4747410182020fda095c12b120d06766a48d63045e35fa091c1231cbd0406007931b005a040405ec091017a085a080c10106d606541a6819c820304040ca419d805a31ac3e48993010e165466d851710c21cda0c4c22d002105e64c6838906fa31fa0adc00f02b600b40bc8381000d05e60ad802d000e0e24528415b950e003c0168a6106fa001a010d23928f600842b0415182a208846f04151845208bc6e141498cea0042026c251009905161178544824739941148e5081bf37347f840d9a18e3fc41128f4481a711bc75e407d813e028c497406f8922091a036c11b029a240c31f405980b209bc764405980b23ab41718f1480b30be4393404386ce12da01dc1fd1ed9009e00787be8023009c81181ff00224364021806d004e12bc44684ed08ea109401d8f33048e3b9c25380c310421234160806e8077004486c91df0086004486c806d111a009c2468ee71f1a023481190b31fb209342578475075e00ec1578e0504b205ea01dc04300224364013902300b200ea036c027204607fc01383af0f52010c00890d9095e009c811808d265e00ea021c0df004f004486c8043005a009c39290dd292e01b4923807d1cfa032470283191022079c15682b321a101f613e947680df25d485f403183ae00c2022c115005d010e00890d903aa3f640218f8d028a0a4c02284bf033201bc73e80d101920974702883d007e118c0ec82b521a2420479986150bde42cc3f4812d079a0c343fe880110960ef41e081f91f7e0d8c3ba81510b3e24f4447872100fa1e4c36e92050ef101f61e590dc80df0114008883b21b101160218f8d002243640228e0500de43240688e7d01a6434430a823f1e6617bc13e807d00b6048c3e6803f056e078c84082c922fe1fe442680d9217e093c84090d12192034473e803f0c82137c3bf90db0c12210c94093991be60cd206cc4d70735034e13e895680fb066415b406f847e3ccc00890d903aa3f640378e7d00fa01fc229844921a22fdc85f407d9e6606640f185bf0b7642043f7897f05e6057476790bf08921432037c05b04fa12bc3e64045802243646aa8d5701ae03248648e7d014a2234467927d248d010e00890d912a238140218ee700dd010e00890d912a215cc702401180224324021804501ae3812021d023061e00460088e0500fa0354811401180fa1a34008804303c21322021c04300b601f434690710991010e03e81490022408c0218f8d0392034a021ce7d20463f6432d80430022185c06c92108293004411c801100fa408c06cc84f01a71afc868407d802201f411980d31c0a076418c84be81a70bac008807d01a609d403740d3856a08ca03ecfd9002205240088049008a38140ed81c31f1a097c0648e7d011a08fc280803908ea0aba022c01103b20112021c0430332052400840438332004481180431c0a06fc15c90d1047223a2021c0112046010c73e819901b201fc7c681a721a2114c06940438022010c702819900fa408c0a4c305047d01f60cc81bf17be4342021c0110332010c4724045863200c625f823e80233ccc0228011006201f4702805b033235546ab907121a206840db81d11f1901f60dc81b1033e01f2018c031029201141d7902301aa38140bd811b0ab105260ad8031048e408c1d78011008a3ccc346827f040a3e3485980d51c0a05ec08d81490ffa1fc40ae90bf1aea13220a4d023079e03547028617005a1a340a481792102062456a81e9099106261d58a7882b70114018824720460ebc008803b00b605ec2fa803f02364ccc07bc4e1250100ee06a8e04806300ec0188e0500220114799868d01ee00b410082350fde1fe47ec884d086a3e340a68065176e216486885ef0c260adc0e5844f21ba056c32087c7210200b4272934f1515056e0468425085e42fc246804b08221aac27740f785d60ad201dcf330062381401a8011008a050c124827904ea3e347ec86172696196c04687fd0fe2080401c90bf07e217e4447815f0dc600ac175803b12fe12fc84081f110c60bcc2fe8ecf008e44fc2119197010b19a40c485e280773ccc12480311c0a011413c8f8d26961ff43f88011040200e417588030fba00ec86e86bb0832434201dd0bf00aa00d4013841921a210bc0394039891a012c47f4031808a016c008803121a2079c8384031808a00e484082c90d1a02140088f33007612fc0e690b31f1a0afc046803f0a021ff424687f1006242fa01dcf330bde011401c908105921a34042815b0fde00ec15b81cd1f1a10d4148403b84f209d47c684351fb100e634680850022) (q (ReplayFast.packedGroup 6 0x24444585970052046446684d10f46009c83240af8542095a04ac95b01aa091c05780ef012a37cc40640af81b6091c0c68263037e07ec4ad8f6d034a02446828763002203e40238125024e03bc466882109a202bc013902881f33bfc75b80f905ce0bfc80491bb003503e675b8eff006a091c00893950fde1fd410687e501f251349d490090bfa1bb42549025269609a483b426392b63db402a81a500223bfc2f980db048e063480e84250cee00d40ded48b07f9058e27381c880d715b4035411d9bb2088c6e34117823a2aaa014c091022e00a2039c249056900de03981628063000c11f8049075a004433a82b5049200c40a58037037a123404f826303aa15841c6832b019204b46f783cd055909f63c1807884c700dc001823f075a004414e8162837b08fc1d68011056a0edc11f86750cee058c09c829d11f22d3a01bc003047e0ad4124827d04c600e4008803700e71acc7038f8f116e4302001c29f037a08e41228011045a0cc46ec90211eda3eac02a86150cb2484472f803b112a1ff440191cd0fba4d6c00180a5119e10940394331853e06f412280110d960354701429f837a03bc02482a104c623fc01c801108ea08b412b8821007508b622790250d96434a0fdcdd903f640820dec1ef004106be38a838f215506ae2f284ba831f1e4419883ce82af055c36886b72049055e80f86b92195034670080d11b11036e06d83bc804300840ab80a506aa0a7c6ec80d7203e123480e81c9244a06fc327842f2041055e0ab8011031e069e0d38322831f00840d781570022230c15380a1013a063c0898835035606f20c7c139031d06f61a0822c835f05340a587e1058224020d5c2b7023624ba0d3c673061d063e4ff867313e901fe1ec8a16804348e402f818f035e00841758390804301fc01f945d004200b491289812472017c0c7947b035e08fc0de81ab05d6069a0ded021019e39ea0d5c1bd03563db20d3d07f201e069c7bd41af835e01fa1bad225090a446a14ec6b31c0e081e0648e7e82c70a74701415782ae11b40b180ee83f710bc80e416388da081c91c807f00be063c0b181af88a61154a2e803f0042479c016418fa8ba00fc010813282af055c236820728f60c540fd81a482af51ec0ab91fd092e012c302897b026613d42d3811323d5055e236808d02ae12442ab80a104260dd4099c133031d055e23681af037e116c2fd8157014a0a7c1ded01f01ae37620abc1af037e116c0ab8459083a19220abc55502ae0f641de901e88db0d5412141af835e036e06d80d51c01119e83d907d085641fa231d01f204210ac80e4117822e012408c8850889f1ae43599020888740742339038873b0e743b9442780f243c20d9c45b036606fa20dc0b30ed6140a20cce6f019237c2200c5a10aca1c7a03ac075037d0fde013859887eb106c0df43ef8232219405284a087d701e400342518cea09421efc555037d04f6a2881be801f003c09e4031801e00c2044c00f01110cfe007833e82ab003c0aa43d9801e126a1eac00f083102ce00780b2877f003c1df42bb801e0aea172c00f05c90e9e00783a68683003c1a0429f801e0a7a1d8c00f07610e660078398879f003c31243cb801e19ea1e1c00f0985099600782648783003c5ce43bd801e2e621dbc00f0fb10eae0078aec873b003c1ce43a9801e418a1cfc00f0f890e6e0079488872b003c41d438f801e30aa1bec00f11110dbe0078d0086db003c5d54369801e24f21b3c00f12750d8e00789a886af003c4d34355801e12fa15bc00f056d0ad600782b486a7003c6134351801e2cea1a7c00f19150d360078c28868f003c5474339801e2cf219bc00f18ad0cd60078c8e8667003c64f432f801e3232191c00f15190c660078a94861f003c54b4309801e2a4a182c00f14f10bae007835685c7003c65142d9801e2fea164c00f17e50af60078be48573003c51e42b3801e2d02157c00f15f90ab60078b428527003c5a24291801e2c42142c00f13e109be0078c3084d7003c5fe425f801e0174034854e84bb4efc89340998ae2026212ccc6b048d059e2ca8166849b09340c8c191042d09461c38010849b085ca578e22846710fc1234217801e294a100c45b037d07fe396832483f348940df41e188d64adc0df41b1801e06c20dbc557070e06da0ebc09d06e906fe0df82010f5207e20dfc1d7037e05644c341d7842e07fc0eb81e106f62a8a0ffc1d706722a820f0c20103c22a7c4428359042e07fc117884720aa0af452a422f801e0d4a116c00f06a6403a110c09d0135080610089f2842f07fc53442018272075a0dfc1bf154907fe0df8aa503ae04e48d889f283fb19d41c383ad002106fe0078aa303f21dd43df859903ae2a8409c81be82930294248814883f324a40eb41e1827e075e0078a8a83a30e04008416f814205ba0e4c00f0f8e001a0dfc7230f562a744f98701110a03b4142877b154a45c48d888d50e8629a20dbc679002106c62c78aec835f407c6ec842d203906a608c8426832b0e5449740e99da60bfc0744141828204020c7c00f141906262ef891882b70a04123414185f60be476c41019eba3ce417e8eb081cf003c1a840b19fa609ac7c340978b4a13043c491e90bc1021e007865c805b4c74007c00f012e00b4073815b010e02c410783eb1056457c21d40b1810e039c0ad8097005a) (ReplayFast.packedGroup 6 0x6d631886950db506be27381be834b136400841a3827209920cfd0a312961ae4365909c831b0c7c8d74189810a1dca0c3c75f002240841118fd682e30a8490a403188b606fc0b88187006237720c3c42b0862376a0b8c45b02e206fa0bdc42b085e00120b8d03b1bbe10b481b416387da49ac2158463174e3c0a0afc3d113f1051e88e842f221103e607c8028820312348f840eba25a38cc217911281af3fc488b8229218d034601480d1059e035c21682291fd503a61bc802881c30f944e840db89ca06fa067c2e1216e3cac174905a81070824006407b877e0212016c08705060f2c1ee81ae804b021c080814101d1007e06a80c91cd1005e3c8878d0a5a14ec14183751efd003e593824c801b17442ee85d9048e005c0fa800d004a1984145816f09f6198c00780890cfe007c2bf8591005a036c2e885dd0bb2091c00b81f5001a1984145816f09f6198c00780890cfe007c050871f05a201ea033ce95019e410a00fc5a10b4a45241b6933f010e020c213400d802e17742e885d9048e19fc2e48067024a049c06d800d09f6007c2d391ea801b038406d85dd0ba2176412380170cfe028404e866303ea02d4481829509d60032070c2470cc61984200806681b707d4146406780ce036c2ee80170ad6028404e86a50261036e0338591002e092a00fc01f09f64ccc2d191ea80cf005c04e85dd0ba21764123867f001e198c0fa8129022a044c0d480db0506019a06dc0170bba17442ec82470cfe003c2d4822f02e20ea4046ce23074d009601f828b0bbd005e12381f50bba005c012803f051616340174025811207d40464017848e198433185c90ba20ac4679871f0bba007c01280170bd21402044c2470cc20aaa033c087014205bc05a828b09d60a54713808709d60a5401ac0d52085003e2e885c9001e04642f1400f8bb217442e485dd0d8e03ac0078597014a0eac044400f83ea0a342ee82470aae04bc050809d0cc2198c0fa85d9001e0a2c89a817b267e177c38f91e91da220d40c4859127f24f6c1668110801f17241238557014203ac2ec85d10bba1b1c330866303ea37cc007816f068a240c033800d194a0a542aa8374801b036c12386610cc607d400280d51a7634e481f8fb11e0a3dbc38f8035033e3c9c21a8eb9001a1f8c070400f803e045499985a309664adc768808700f20fac56b887120860f6c0078322811b106c04640eb848e07d42ee83ad22920284097828d051217642e885c90bba1b1c3308663030e240c2ef84fb1da21c7c2bf93f901d6164418d8079059a093202bc26d00ae06ec4a28da88287021c1418144823b01e421d8144821704641b940f99b9a08a4710910481af38a4216910a81a310c42158e1b0452372a058c3c9025a0aba055c0ab0401021604283b1073102163ab820b073101ce1168010806f18848224031a06a10bc81d4029805200dc0688b0303660d540e18199006100de014803700e609ec15a4073810a01ca054c0d706750216014803703aa05ac19d839501f101ce06881b3075a03440148073006e0754008833b042a042c45b8f2d044e3f4a01bc029011a021401b827505690216014808d04e60ad201bc02901a202140d98073075a00440688036810b0234048814f01a200a41aa819903ca073c0548dff1b46381c6f78db9007a17e415a82751b123b0c17982f505b636547048de7008e17f497f8423024a0212054c029011a034415a8275040e0ad413a80a901923902054c355033207940e782b5049209d40c683ad00220244058934b0ffa1fc49ca80c919ce33a473680a905ea0b6c0238e811cd61404093842309064992058c0c91c9902a601a8e771c9a39b471b85f926960bcc668408d81a200a40a38143011a381c86080a90bf200d41aa85570332073c23a84911f1e432c02a842d037902a606881a5028502360a1814701a202340d280d11bfe00f42fc8cd919ae00a41aa8557033207940e784991bde36e446e8661043a3654179815f0fde083415f8dfc811b050c0a380d10052058c0d9808d006a0d5415a819903ca073c124855708ea047405482f321763e242fc8055266e489ca2a40a9806a047417980b1006a17e421686cc811b050c0688163036617ec05480d71aa6354473c8ecb011a011c2808499024a23ba054c0a90319058e1d68143828e0344014801106760b741138fd302c63f7c13080f904920d540cc83f10022089c2f98655028609e40858055116e185c99b82150ffa0f543f8888f0a961b8c5e9870d1fb9058e35a8010828f3cd4777865b01a23cb40b180110be206d40148da306aa073c085861707e2051c0cc8055056a092499b87fd111e1b8c400883303ca152c151830d079a068c1a486fb0e1a3cda0dac16300221acc10a416382c6368a0d2c3ad0365058e06b83ad1e5d05861ac810e823b41f483d908302c23dea068c029023a0ad4246816304ea03440c6c0d7019239e20b1cc6b023a00ee246803b0676035c084411d98d6012c47f885500760cec07cc0c9036902be008947103aa04243648214812b15d42b7857d11dd00ee24b8556807311740df402981b60eb407782a1012a00ec057802911c600e40fd81bf01b6058c1a1403981b600e407740af9a660354230403b854234d2014c095002200a408e80ef01aa10fc04a834308ea036c01c803b015d00a604a804901b6)))) (q (q (ReplayFast.packedGroup 6 0x554109816700fe044c03d805880ff04342a0872f004d016616b8059042d0156157835114860ce2001c013040e001c2c8809d01b606bc2d08257006a000c034824300a901a608c8d2b23f9015630281b70436060c27a91eb02260314077837b044d000e0098207000e164490b809d01b606bc2d0826104ae00d402a809b000601941e4844a80cb080c35781f302321e0c768810080070c5400140558aca004c003820701b606bc130822304ae00d44bc8825003e25ac06282a7027227dc4f48c550d3621e474c8d8f1c9239fc40981b907920154138401f8b22485c04e85a119121abc66a847303aa0fbc3c28783036e15042bf812f0352065c7df4007816a01fc00f80130496087427a8223040e00d40038065005608bc097808709d6168c0c68541073e1cac3898b2680cb001c04e8013040e088c00f826d09ea00ac117824d02220e7c26340078026007c1258257006a098427585a322d607c4136821d09ea088c10380070af6045409285df1206467c0348a67030a150437481ab0e65001e009801f0496095c01a826109d6168c8b581f1013a165413684f50106088c103800709560194481857f0d0602fc082882719220c9c49b40078026007c1258257006a09848b58207044616540b3812914ce1f9c1e58283000d007e0c580a50e2a007c04384bd006a0fe408b815f044e161c3398011059621ac43487fb11324c3c0cf85071eae0be452e419f844e1c1c52e41978ce6089a0c5c0130202082c2e781d6803f0a0c8fe8243002609b427a818b0b46122c3028083016a021c1308257006a08f42ca801f111a065c481811523d5065e0f789271f7641246f18f0f1eea414449a88b08317122c275401f810e007a041c083046a004c130803504ae02d40c581ef00fd062e00982570106021c13f8283003d060e8fe82468107020c05a82a900fd020e01a848d0106091c302868082ab181497940cf85e2366c0d68ef4816b0664043801304c2095c01a828305d611ea046c32101cd021617581c0800f021c0038f2905da0932039c57b022a02d2009c013014a16f2038c2fb0499004e03886050916062c1468551002501c6038860900960afa038c071009602941454071814a154478d804f0316172c03983110e6a03ec015803505ee02742cc843300e213cc0134071805606dc16a80710552023424e822f03960f8c04280ce811b1e4c2d4808c80e30b0c17580711e22281a039c035091a012c14585510316182478d8599024a0ebc04e868301f613d42e58d750b220c442198183205601cc0cb815503d63c5c12a82eb033d065e161805f0e2e01440f64183891a012c1fb828a82ab089c0aa819701aa249c1dc818305a5065e1c28303034e4132065c31b04321b5c36290d2803f007c0cb40518e5e08ba01ac0510506014401a823f048a029402680cd111a032a066c087034a0cc406640cb80a2021c01a8245014a097c065801104720cc498f912281971b2c368911d1d3a4c7c0658e2c84bf0144043823f014a00741989043263e007c6f142398472032c71986d51c5108e675186d51d2d089e9cb830e80a300d404e823f048a02943ae860d00a2062c0e7897b23aa052c11c931f00ea089c18685b10562009a11cc0a50c1a01440c582db0c1a47540cc805112f602943ae818b048a08fc01a83330472073c0a582230b32009c0b3825f231e1bfc3c287810e5e042c22583cb045e06dc1ad862886670694001c07300063b9c07740358c1a0144052818b04c2424c16d823f010e0a0c0e48331006a002a198c4d709be30dc65f8385069d0cbe6b98d490d8a360a12ac3d704aa085a038c63d00e237ac701835f1b9d0cae141845e863f18145de431b8432431c35f90ca8513137414442ed85da0fca0a3c14704010c3611783cb202106ce85390a10d6642a2055c0ab03650c1605284dd04550c0e3b382fb1e110bce7488e8d0d663a3a0abc157002103e610281b681bf0d1c34d82b88157080405584dd05c2037a06bc1b701ae0f141d340d786fe0ddc19982ad01020cba068c0d101f2035a045c08b0f45051e26e814685d30ba41c3838906990ba619a838318810b9e043803909ba16f40a34255836e09541bf830e85c70eac03c42e186ba0b7627981b6836306c403c42c985360b2216dc59107be16ca168c86d036d04f60d7813c859f0f7c0d785b285631cbc2d28866837711ac15841b7950e0c140dd8a7d036e0b3a0ddc911074206ea167c3050f5e2444542813f1506029453e80810f5227ba166c41b00510afe052818a85774c5c3d442b187ea12d2057c0af0349005640d801482eb15c40ba41a1834239e212fc10d04bd099e13390e08087010c11e42a38ce213a2079c0f305c50a7e1818f88853b047c15d41b983723a22035c56300d502562b48094836f11d40db4089842202220a2c087028905460a8802881a7165c06940ad815a3542090d31702410406025810084b703d412d40198bde0eea009c01900250a5621284ec851b1094207428b884a10420dfc457037d0a2622c81be84db10240df426389c206fa130c447037d095e22481be8497100c0df422d888206fa113c43d037d088e21c81be80ef01dc0df421d880e06fa10ac405037d082e20581be841311340df4207888a06fa0fac451037d073e2a981be837b107c0df41bb8abe0c120a3c1471c4d) (ReplayFast.packedGroup 6 0x6da059c2ab036d02c61ac8916814f0d6420640a3910606da04dc159036d026696881b6811307fc0db4085a2be06da03fc325036d01ee4a781b680df07ac0db406da4fe06da034cc47036d01961ac915880bb03d40db40598bb606da026c211036d00de3ac81b6805b04640db4023a852435a00ac0a300f612441d780150b3e008c24881b700fe089a011c0a300f6124400a8119004600dc02685a1035e138c1619487038e077402e8961005a1d6496891ad1a1500b615d85a1005a016202ec05b091e01ec00a853300ba064c14740598542521c4b08059003d00b615085af005901666a0867500b234da026c119009a01741be8119009a021c248807b00ca342c03c819c80cb021c248807b00f204aa02ec53300c9013603d84910eb201b43ac856f0aea021c0118037109e0464051809f00f612441d7848f002a1bc402e826300f20a840269033209e030c14081930cea01541e9805880bb005403d8491013e028c011803700ba01a412784db0eb21bc43ad81c703ba0ca49f0828e80d315bc2ba80a3003d01763ac86f1010e213c1d7852d03ea0b0c0e383d300f20a54150804d095e40cc82780550cea016201bc0230232028c03d84910906123c0378d050ec6342c9328759006e04743ac807b002a022427182c3290e017c02d805d051e1aa49078809045e0602011c119092201ec0118d050ec6342c3ac811d0576009c034403780f606bc08e4023814601ec24883af002a167c21f8022805b1e8c046904e804700dc03d8491075e123c00a8165004607140424023823204a404f8165004605f40bf8683005900de248848d00f600dc0d74085891e01ec248848d002a092401b81af010900de1508037011b19d41134085810e0464094881d0506026203dc01504920d5403d814b0066070c60781db091a123c248808300fa023408c80850252207404c836f00f21d646854099805211d4113867528521054889834b1f4d023601481b701170e04113407d823601f2042c2bb044e01ec08c85a10066342c3ac81af010612442468c0f06aa076c33a802701d501ee248807b0106146401384f3036e01fc491822681071e4c045808680ff19d40e8407b80fe01ec1b7801504ee009c08c8015041e134457485331a1501fe0db80151256089c1c0814880f700544958069844e09341c48148802b0ad400a8069009200560378091002901a605e8b9b00d200a44b882a100f60e1c07481b7023201fc1148d191a161d6403684e30d5e313c7db407f854225c46a18d0b0eb201b427186af189e412a03dc06912e200a403d807f0b42342c08c80b280ff021c14183a480f71234221806902a200a403d81af09c610bc15c8347016615743ac87a280f7021c1d2807904fa1d640db877307020b8416c8fb71f6a09a43598f5f11c6061a036c08700f20e92034c597013e124400a80690aee25c40a9812880d3124404f8015109e01a4026806d035e0a0a036c0a309220ebca43805d00c201a4036807b013e158400a884f009a12342cb82c303ba01fc0948119013206dc0c4839d0e5e229411381750a2e0bbc1c085af04a6057a03fc09f002a054c04f8015103a0494248804d0906165c2588227260616bc43b82a10cea07f41e1904a80f7098c9f3948680db028c07b944e80d3027c00a8069109e1244485818700da12bca27406d8922027c48583af0146158403681af09c618e41508753024501b604f890b0922040c15086750292048c48780b10ee501a60e3805f0639019629c8d0a802b0054037400387be000a02bcd17036d015608f8d27026d013e1ac902f05220dfc156401f86ca521a009c0010909001e3e882f28007021c1954001806a004c10382570446098400381af01b6000c00f80550b5a000404e8057009e0ebc12380a70442012c10281950266208c78b85df02de04a422580e310ee0f3a027c0030552001c000809d0266221408d804f0925015e000800300ae0aa447c813280af00d4001801f00d2001c000801304c2095c1d781ef0f5204ca000c01f0006004c1308257006a000402b81b700ca01a613d815a80cb228416082df04ee0d7406740578002004c0cc801f0006098412b8035040a091c13d8084800300d4009826104ae000416f800700aa00042d6800300ae14d429984f90aea15dc09881f70252043c0c740578026095c1308007006a00040e0819900061684111820700ae08141b5818d01cd015e16088a1036e0d7411a80ce80030664003801f00261684130822304ae081c01a8001014e023402b40018332007c001801304c209cc03285750aee0ed40008371036e0d740104065800e000c01a82790332004c2d082610446095c1038065264a023420c406580aa012c0368227004e00d400f804b029a001c02a8013035e1684130822304ae081c032807f013a0ac2032c19901ce0d043ea94230ce60f241914059867e151c07940558026001c10392c0803f004c00381af0c0a000c01a823d0486003434040038026001c2c88003040e52aa001c00312f2001a001c0590006004c10380070b22485c04e80db035e16842d48223006a019402a81f3020213d400f81a306a10156062805480cb031404d806500ab089c02a80c7034e037c74f40598006004c10380070b22485c04e81af0b42088c01a80690436090c0c184f51a5615f408a8125280e)) (q (ReplayFast.packedGroup 6 0x1e81380d51c1100161c48028800702940018017000e07e400288f306c20d5400d807500ee07640f1807d00c617a407d80e527f23c44088400580060d5400d81d9000e005c0028015010607e400e810904ee0a0c265401d800e000c0fc801506aa006c0ec8005015e020c03a8077099a137c071801d0a3203a403c401d8006001c00b801504ea03da00dc0070006005c00280150402085400d801d04ee066c04181f90506132c133849f0d7a44b200ec01b000e0054002803b0401006e00a8007000a31ac10040078006005c1aa8005002a137400d81d9003a09d413b823b000d00760018355003607640028015003a31ac068401d802a000c1aa801b03b2020c00284970932051c05582e28037000c26e8005002a006c6b790c71ae203647a280830462447488b81b10086019404c401b8006005c26e8015003605ec00e8109010600fc24c8361050e0b8c3cf802f044e0e0416e402f802a005c00d817b0006137400e810900620d540e681e307f209240cc80051e5e3e24233803d005e1b7c3f7820d266239e2018c03f049d00be00a88f307260f8200ec00306aa005400b801b02f607340f183f90c6e13740cc800504ea09dc00e8f2f1f1239e4a3890cb08ce00f4761810707c100760018017029e0d5400a801b02f6073431984dd04920664041803f0b2e01f4a43822700a60e041c4802d005e00f436f87ef041a05dc6898fa11a22007414f402f802e053c03e8015044e19d42cb8f4719fa33fc7a5801d80860fa4171401b89ba006c00e8003002e09dc0028015217600c4a38401d89ba006c017801c8063199418f402f8006005c13b8275029e18e426e8005002a012c24b859f034243bc09683c9056500760018017003609cc13a824906aa066400a8f411ad635b474590e51f3208c499891050ffa199408380a7008646f4883906d05f60c4c9a2401b802a042424b8f411fd2089485d4017856a000e150801709ba0054001822b009203840488005082602c4416882100aa023481e4017802a00140018413002e012c00d8091105a20840588055011a006c00a80050006104c04880b1002e012c016882103760b1c2438495075e06941508d43207a35047b9902d019e15fc266900b03260c4c1e98c61070e0cda00dc00304b2005e00a8005000606941508017030e038415186d3099a413c00d83f505d1005e001801505420014018803f016e104c1d78091104202c405e8017005e03942f44017802a0014018806101e6006c0439049209e1b2403340038542001400a88fd092e1224018801700ca4be400e8061017600cc0df801b0a5a000c0368b20806700541508005092e00c400e805f00b6005c97c8249020e08ec26e817108c6410478290351cc224747b782fb007a4cc491386de803b00541508005092e00c401f801701220d840179487002e1994032849711fa001400a801d037e006c296800300da20840dd86a8803b001400a84fb002e0194332849911fa14dc1fa804301321aa417182cf010e117a00bc0150542001424b8031007e12641b088fd002e02e40b18cf3043e0fb49358093003606f41fa8b210f06023c02288b48037001400a80f30505005e00a82a1000a125c018803f093223cc1b088fd122a10dc303806b00660e8c06580df0226022a002c01d000a02941ea80170b2e005447383050ec608ac266801b041202dc16291f905d2008200dc005014a0f5400b801511ce006a00ec005014a0f5400b801503be07a400dc305048e08ac01484cd0151005e052801d0bf6165c0028015054223f4026816b06c223cc01b808700f201641aa832f0036005c06f405983ca077c5a54037803a17ec2cb802724e604f200ec5fb003a0a0c05288fd01e900762fd801d02da029200ec5fb003a17749c0401d898216942cb801d0afa235c052401d8b2e17ec00e80050e160c04939867d0c9204f40f2801a803b00dc016809b012d002e82990290ece413a002c0a500160d540f380eb0009002e0058005014a0054a4b801b85420054043801d2086137c07140178a4e351c2d880868017006c00b80a50b2e0a0c00584dd059d002e02682a1002a0fb4730884f0192002a00dc36f002e0294026836100360054293853102e602b489a82888037005c2fd80a5012a0d840b68597000a005446b80d3022a044c00d920b0842018a00dc0c100b6022c0144017814a001400a809f046602c40618156800b029400284dd099a00541508017009a024402c80a9002200a40ab900f0cea213c10488210c3a19ac77f82c50376310406382f5003502a600a80a9104203de0dd82e8815300540f082e880b3005c26e84cd002a0d540ea81e703c20ba40144017802e08cc1aa81db03ce02a200bc5fb06c223f402c80b2800b005405282a1000a34ec69c801707da03840a5860111e623f406f4017814a005c026c5fb0335005e0528015000a10fc1154005802a0d540ed8005002e020c1434005802a0ad41aa81e7000a076c026827511ba03240d0401786aa079c0ed8015021217ec47e816b012a005c0d840f58b1e49cc16740f387be06fa00ac015014900e60de803880ab01540db40eb86b20b32074c121036d035e1ac80d681cf042c0db40e386b205e206fc429036d033e93281b6818f05a40db40c584b606da061c359083502fe14e81b6817b2b840db40b58c96) (q (ReplayFast.packedGroup 6 0x1c1c4f540138006002400280db0016162c65988ed10de1a84232813913ed001e04a80090006003c009801700020a9c00a801b07f6001c1bd82432039001e0048003001e004c00280170002005400d8673000e00142c880a28037002c00cc009027227e200ac009002e027400285910b4215448b980fd005601cc03140138012005c0008055000a1a34021865f0c064e3c00a801300322b0400180090f5e0a9c91888bd0ffe22ec40c877d0792152200cc6a70129005600180090d1a00143d7801701b60a9c91886a900de22f43ff8cb28027000c004868d0f5e19cc1fd82a7246222f443482ca801f0024005813913d1002e4bc8005800600243d78004800f000c07684cf000d0026005828500060c6400485a905ca0202005c9790013000c0438005061d001e06d82da8007001c01d80290f52000a003c13f0035000e001801a800b001c184800500120a0c126833d082d002656180078276001414180070012003c00980150b16134c5c188990ffe19cc3b4874b112e20642a6889b11264b3c44e88c1001602d400c88eb1471006613580850112015c062805d00fe1a8c5f48fa113620af200ac00905061c0c126401389a600242a6867306160642007c58b09a600245c188990ffe003c0278316801f162c269800917062274460889b112622643ff88971032153400380050506002c09f858b06ce0da4157806f0526152434792cf10821c0c1c5400b8ce601dc28793cd0e76429a003c007001304fc18c40078ce6134c2c58b83113a230400381b511320014141829b246227842eb89e30d1a1a4431786350012021409f867300161bd44e5400b86ae0d8c3ff88690b1619cc00593cd250e1da482991390e9e09042e28bef01e1002e381826e801318bc2c584d3170622643ff854d0ce61d4419690670ed21bd4380873b0366406484c8241000203c4a199090800f0a5c31d86e0800b002414180050012009c11791b10b5200bc30d8a5e800b00540048007000a002c00b80130505001e0288026800b002400c80050b5e0a0a002c009001600641c280150506009c175822f236200140f481e5000e1c0c06e40058b22159400b8001070a0dbc01580050252028409785df02ea150400e8038800b005c04e91b10aca00041c2836f005648fc0078005003a036c23c80ef008e007a002c09d000a0ac2007c00f008208b4158401f81fe011408d80a4803b14f4153809503f612b40228135014900660058385001204fc3c980150506009c11782db2362137404c8b1f2199002e004800b0505001600280a0801f00fc00f400b8b5200243c9822f004e46c4035400980121e9c3d78318801300c4004807700220e241264009806200540058009008a003a004c00b00620054004800f802244e40388f5880130054004800b006a003c88a90c500e23d0a007c0150012002c01a8037054e003c7a98f5d0dae00cc7a5400f802a00240058035004600dc152804d003200f40ae87f710b600741ff84fd004a049c1d9800e803b028426e8025290e48fc02d801d00cd00961268b27004a465c41740238012002c00a8023006f40a482980711e1d008e01180358c0a0004021845e80470a9c00a8147003a03541c78e348017002400a800b048a008a005c015006208fc01a88172272002c36b82a704ba00ce00e838e8063002400a86710cea008c365800b047e00540048671004619c4364825d0cea000400e867300620bac0368199078e3d72018c6730c7200c200ecbc3271e025c0e74009802a002433886750ce6007400586d104ba00042348247054e0a9401b808b01f20dfc3448f391836431200ecb0303ca002433a82b7013a0284339802b002a0934593803306fe0e140a080bf00ca039409d883f003900ce8718f390e0e0bfc0198ed30b3203ec497807a8013093400a80092272438c02f86650cc2012a004c0150012013402f85fb0cca19840258d631abe205c5938f39232e0bfc0308ed302c201a2025c37f0165002600882fb05fa3d640048ed68027004c9c7404987ea036c0794015802a17f43e58715002a17f43bb9273039e165432481df17820124123809103a646845d8807907a608ba00ac2eb002a08dc49c802b00921c5402580870506016404f839b028d0166046809707ea020c58e81e300ea05140b3404b802a1c5411780fb024a142c27a8049008e16a441f84850f26009c02c91b105a201f400880a50132019200ac04b00921c542ca80151192050c04980a2802b1c54024804b0506021c1758015013e078c0a3860923424aec0e4809b011d005604b80010029023e043809f046a20e4073404b8b42164438a830709ea154428886eb011e012c2d940a78c064e02049c35503c603aa025c0010096024a052c011032e000e0018824813f000c066409b80060cc204cc0030345025e00185bc812b000c188409380061402046c00309d5022e00182c88107000c173407d8006035a03dc003022d01e6001821280ef000c2ab406d80060f9a035c00304c9019600183c080c7000c6954061800647aa02fc00324510166001902a80ab000c43d4053800601ea026c003280d012600191f4808b000ca09404380064bca01dc003155500de00183528067000c554403180062ab2017c00314ad00a6001891a803b000c1a7401b80060c8a00bc0030aae094200ac1cf26f1) (ReplayFast.packedGroup 3 0x44bc80028003000411340038012000409f8ac48003002400d80090006003401680050b221ebc0008a4309ae001c14c85a1001619cc00890291a66407c2d791e900a6028c09c806300be03b44fb8019099e0122006c0090002001c14c837b072e406a003c003001219cc00b8243000d000600184d7000600240008673000f006c00840018012005c007800706f60004002859100de0eaa003c00900020114153901e8003003c0038009002e000400980f9102e011400680a7002a002400dc3850272002c4f540158012011440b8017054e002c0108eff203a409c0cc8e250272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33691 : (runProg 6 (evenMask 217) (s33691,get4 s33691 0) p33691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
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
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h56 h70 h76 h78 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s33691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z7628,(R u1 Z3 1)⟩,⟨Z1067,(R (R Z4936 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1756,Z5566,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z6850 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3712,(R Z7737 u94 94),(R (R Z193 u72 72) u76 76)⟩,⟨Z1187,(R (R Z5006 u12 12) u76 76),Z1187,Z1187⟩,⟨(R Z1969 u6 6),Z5746,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7143 u94 94),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z512,(R (R Z4058 u12 12) u76 76),(R Z7816 u95 95),Z512⟩,⟨Z1329,Z5228,Z1329,Z1329⟩,⟨Z2176,Z6332,Z2176,Z2176⟩,⟨Z2958,(R Z7426 u95 95),Z2958,Z2958⟩⟩,⟨⟨Z969,Z4494,Z969,Z969⟩,⟨Z1528,Z5352,Z1528,Z1528⟩,⟨(R u45 Z2330 45),Z6702,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3238,Z7527,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,(R Z7655 u94 94),(R u65 Z26 65)⟩,⟨Z1097,(R (R (R Z4953 u12 12) u76 76) u90 90),Z1097,Z1097⟩,⟨(R u107 Z1828 107),(R Z5602 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6870,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3763,Z7762,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2018,(R Z5787 u124 124),Z2018,Z2018⟩,⟨Z2828,Z7168,Z2828,Z2828⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4100 u12 12) u76 76),Z7838,(R u109 Z663 109)⟩,⟨Z1394,Z5248,Z1394,Z1394⟩,⟨(R u43 Z2222 43),(R Z6416 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3011 43),Z7448,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z993,Z4572,Z993,Z993⟩,⟨Z1579,Z5389,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6783,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3271,Z7556,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3601,Z7676,(R u65 Z63 65)⟩,⟨Z1134,(R (R Z4971 u12 12) u76 76),Z1134,Z1134⟩,⟨Z1870,(R (R Z5636 u90 90) u126 126),Z1870,Z1870⟩,⟨Z2652,(R Z7073 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R Z348 u72 72),Z3829,(R Z7779 u94 94),(R Z348 u72 72)⟩,⟨Z1275,(R (R Z5046 u12 12) u76 76),Z1275,Z1275⟩,⟨(R u56 Z2052 56),(R (R Z5835 u124 124) u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2848 56),(R Z7240 u95 95),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 (R (R Z800 u12 12) u14 14) 16),Z4224,(R u16 (R (R Z800 u12 12) u14 14) 16),(R u16 (R (R Z800 u12 12) u14 14) 16)⟩,⟨Z1431,(R Z5274 u124 124),Z1431,Z1431⟩,⟨(R u107 Z2241 107),Z6478,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3074,Z7468,Z3074,Z3074⟩⟩,⟨⟨Z1009,Z4632,Z1009,Z1009⟩,⟨Z1597,(R (R Z5440 u90 90) u124 124),Z1597,Z1597⟩,⟨(R u49 Z2496 49),Z6802,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7588 u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R Z7701 u94 94),(R u65 Z118 65)⟩,⟨Z1162,(R (R (R (R Z4989 u12 12) u76 76) u90 90) u126 126),Z1162,Z1162⟩,⟨Z1889,(R Z5691 u126 126),Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z7112,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R Z7795 u94 94),(R u1 Z414 1)⟩,⟨Z1312,(R Z5205 u124 124),Z1312,Z1312⟩,⟨Z2076,Z6014,Z2076,Z2076⟩,⟨(R u56 Z2866 56),(R Z7402 u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z908,Z4340,Z908,Z908⟩,⟨Z1477,Z5306,Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R Z6599 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3169,Z7491,Z3169,Z3169⟩⟩,⟨⟨Z1031,(R Z4728 u124 124),Z1031,Z1031⟩,⟨Z1647,(R (R Z5519 u90 90) u126 126),Z1647,Z1647⟩,⟨(R u113 Z2519 113),Z6825,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,(R Z7605 u95 95),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R Z7634 u94 94),(R u1 Z9 1)⟩,⟨Z1072,(R (R Z4940 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1772,Z5576,Z1772,Z1772⟩,⟨(R u113 Z2556 113),(R Z6854 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3719,(R Z7743 u95 95),(R u1 Z211 1)⟩,⟨(R Z1196 u95 95),(R (R Z5011 u12 12) u76 76),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u70 Z1979 70),(R Z5758 u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2785 u126 126),(R Z7151 u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4068 u12 12) u76 76),Z7822,(R u107 Z556 107)⟩,⟨Z1361,(R Z5233 u126 126),Z1361,Z1361⟩,⟨Z2197,Z6348,Z2197,Z2197⟩,⟨Z2968,Z7430,Z2968,Z2968⟩⟩,⟨⟨Z980,Z4520,Z980,Z980⟩,⟨Z1537,Z5367,Z1537,Z1537⟩,⟨(R u45 Z2335 45),(R Z6739 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3258,(R Z7533 u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R Z7659 u94 94),(R u65 Z30 65)⟩,⟨Z1104,(R (R Z4957 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1847,(R Z5610 u90 90),Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6874,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3773,Z7767,Z300⟩,⟨Z1228,(R (R Z5030 u12 12) u76 76),Z1228,Z1228⟩,⟨Z2025,(R Z5793 u124 124),Z2025,Z2025⟩,⟨(R Z2834 u120 120),Z7192,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R Z4110 u12 12) u76 76) u124 124),Z7843,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1407 u95 95),(R Z5256 u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2227 107),Z6430,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),Z7452,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z997,Z4587,Z997,Z997⟩,⟨Z1583,(R Z5400 u124 124),Z1583,Z1583⟩,⟨Z2435,Z6788,Z2435,Z2435⟩,⟨Z3276,Z7568,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3609,Z7681,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1148,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1148,Z1148⟩,⟨Z1876,(R Z5646 u90 90),Z1876,Z1876⟩,⟨(R (R Z2676 u120 120) u124 124),Z7079,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3842,(R Z7783 u94 94),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1292,(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),Z1292,Z1292⟩,⟨(R u56 Z2057 56),(R Z5855 u126 126),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2852 56),(R (R Z7257 u94 94) u95 95),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4248 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1438 u12 12),Z5284,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u43 Z2245 43),Z6492,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3078,Z7477,Z3078,Z3078⟩⟩,⟨⟨Z1019,Z4654,Z1019,Z1019⟩,⟨(R u16 Z1628 16),(R Z5451 u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2507 113),(R Z6810 u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z7592,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R Z7709 u95 95),(R u65 Z128 65)⟩,⟨Z1166,(R (R Z4993 u12 12) u76 76),Z1166,Z1166⟩,⟨(R u45 Z1899 45),(R Z5700 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2719 113),Z7117,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3876,(R Z7799 u95 95),(R u65 Z449 65)⟩,⟨Z1316,(R Z5209 u90 90),Z1316,Z1316⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z6136 u94 94),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u113 Z2921 113),Z7407,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z932,Z4384,Z932,Z932⟩,⟨Z1510,(R Z5314 u90 90),Z1510,Z1510⟩,⟨(R u109 Z2316 109),(R Z6618 u95 95),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3179,Z7497,Z3179,Z3179⟩⟩,⟨⟨Z1035,(R (R Z4923 u12 12) u76 76),Z1035,Z1035⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),Z5527,(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2523 49),Z6833,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,Z7612,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z7646,(R u1 Z18 1)⟩,⟨Z1083,(R (R Z4944 u12 12) u76 76),Z1083,Z1083⟩,⟨Z1779,(R (R Z5584 u124 124) u126 126),Z1779,Z1779⟩,⟨Z2575,(R Z6858 u95 95),Z2575,Z2575⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3737,Z7753,(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1200 u95 95),(R (R Z5015 u12 12) u76 76),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u70 Z1985 70),Z5773,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u56 Z2791 56),Z7160,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4078 u12 12) u76 76),Z7828,(R u45 Z634 45)⟩,⟨Z1369,(R Z5237 u90 90),Z1369,Z1369⟩,⟨Z2203,Z6378,Z2203,Z2203⟩,⟨(R (R Z2993 u124 124) u126 126),Z7434,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z984,(R Z4542 u124 124),Z984,Z984⟩,⟨(R Z1544 u14 14),Z5376,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6746,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3263 u95 95),(R Z7537 u94 94),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨Z35,Z3582,(R Z7665 u95 95),Z35⟩,⟨Z1113,(R (R Z4961 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1856,(R Z5616 u90 90),Z1856,Z1856⟩,⟨(R u56 Z2633 56),Z6879,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z340,Z3799,(R (R Z7771 u94 94) u95 95),Z340⟩,⟨(R Z1249 u120 120),(R (R Z5035 u12 12) u76 76),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2038,Z5801,Z2038,Z2038⟩,⟨(R Z2838 u120 120),Z7201,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R (R Z4116 u12 12) u76 76) u126 126),Z7847,(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1412 u95 95),Z5262,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2232 107),Z6446,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R Z7456 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1001,Z4604,Z1001,Z1001⟩,⟨Z1587,Z5411,Z1587,Z1587⟩,⟨Z2482,Z6792,Z2482,Z2482⟩,⟨Z3280,Z7572,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7686,(R u65 Z71 65)⟩,⟨Z1152,(R (R (R Z4980 u12 12) u76 76) u90 90),Z1152,Z1152⟩,⟨Z1881,Z5653,Z1881,Z1881⟩,⟨(R (R Z2680 u120 120) u124 124),Z7095,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3854,(R Z7787 u94 94),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1302 u90 90),Z5196,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2062 8),Z5972,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u56 Z2856 56),(R Z7263 u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4280,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5295 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2269 107),(R Z6578 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3115 45),Z7481,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1023,(R Z4688 u126 126),Z1023,Z1023⟩,⟨Z1634,(R Z5491 u124 124),Z1634,Z1634⟩,⟨(R u113 Z2511 113),Z6814,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3324,(R (R Z7597 u94 94) u95 95),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3680,Z7722,(R u8 Z160 8)⟩,⟨Z1173,(R (R Z4997 u12 12) u76 76),Z1173,Z1173⟩,⟨(R u109 Z1931 109),Z5709,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,Z7132,Z2734,Z2734⟩⟩,⟨⟨Z479,Z3881,(R Z7807 u95 95),Z479⟩,⟨Z1320,(R Z5219 u124 124),Z1320,Z1320⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6298,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7415 u95 95),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z941,(R Z4442 u90 90),Z941,Z941⟩,⟨(R (R Z1516 u94 94) u95 95),Z5333,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2321 109),Z6656,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,Z7507,Z3183,Z3183⟩⟩,⟨⟨Z1039,(R (R Z4927 u12 12) u76 76),Z1039,Z1039⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5541,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6840 u95 95),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,Z7618,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z7651,(R u65 Z22 65)⟩,⟨Z1093,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1093,Z1093⟩,⟨(R u43 Z1789 43),(R Z5592 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2590 49),Z6864,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z7758,(R u65 Z237 65)⟩,⟨(R u56 Z1210 56),(R (R Z5020 u12 12) u76 76),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u70 Z1989 70),(R Z5780 u124 124),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u56 Z2796 56),Z7164,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4088 u12 12) u76 76),Z7834,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1383,(R (R Z5244 u90 90) u124 124),Z1383,Z1383⟩,⟨(R u43 Z2212 43),Z6404,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7442,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z989,Z4556,Z989,Z989⟩,⟨Z1575,Z5382,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6779,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3267,Z7546,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,Z7669,(R u1 Z43 1)⟩,⟨(R u70 Z1127 70),(R (R (R Z4966 u12 12) u76 76) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1864,(R (R Z5629 u90 90) u124 124),Z1864,Z1864⟩,⟨(R u56 Z2645 56),Z7051,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z344,Z3823,(R (R Z7775 u94 94) u95 95),Z344⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5041 u12 12) u76 76),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2047,Z5818,Z2047,Z2047⟩,⟨(R u56 Z2844 56),Z7232,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4204 u90 90),Z7851,(R u16 (R u8 Z785 8) 16)⟩,⟨Z1420,Z5268,Z1420,Z1420⟩,⟨(R u107 Z2236 107),Z6470,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3065,(R Z7460 u94 94),Z3065,Z3065⟩⟩,⟨⟨Z1005,Z4624,Z1005,Z1005⟩,⟨Z1591,(R Z5431 u90 90),Z1591,Z1591⟩,⟨(R u49 Z2490 49),(R Z6797 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u56 Z3284 56),Z7576,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,Z7695,(R u1 Z104 1)⟩,⟨Z1156,(R (R (R Z4984 u12 12) u76 76) u90 90),Z1156,Z1156⟩,⟨Z1885,Z5667,Z1885,Z1885⟩,⟨(R u49 Z2688 49),Z7102,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3861,(R Z7791 u94 94),(R u8 Z372 8)⟩,⟨Z1308,Z5200,Z1308,Z1308⟩,⟨(R u56 Z2066 56),(R Z5996 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2860 56),Z7292,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z904,(R Z4304 u124 124),Z904,Z904⟩,⟨Z1466,(R Z5301 u126 126),Z1466,Z1466⟩,⟨(R u45 Z2299 45),(R Z6590 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3147 109),Z7485,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1027,(R Z4702 u126 126),Z1027,Z1027⟩,⟨Z1638,(R Z5508 u126 126),Z1638,Z1638⟩,⟨(R u113 Z2515 113),(R Z6820 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R Z7601 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3688,(R (R Z7733 u94 94) u95 95),(R (R Z188 u72 72) u76 76)⟩,⟨Z1180,(R (R Z5002 u12 12) u76 76),Z1180,Z1180⟩,⟨Z1955,(R Z5723 u126 126),Z1955,Z1955⟩,⟨Z2754,(R Z7139 u94 94),Z2754,Z2754⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3885,(R Z7811 u95 95),(R (R Z485 u12 12) u14 14)⟩,⟨Z1324,Z5223,Z1324,Z1324⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6314 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2949,Z7420,Z2949,Z2949⟩⟩,⟨⟨Z960,(R (R Z4458 u90 90) u124 124),Z960,Z960⟩,⟨Z1521,(R Z5346 u90 90),Z1521,Z1521⟩,⟨(R u109 Z2325 109),Z6690,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3232,(R Z7514 u95 95),Z3232,Z3232⟩⟩,⟨⟨Z1051,(R (R Z4931 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1731,(R Z5548 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z6846,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,Z7624,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7629,(R u1 Z4 1)⟩,⟨Z1068,(R (R Z4937 u12 12) u76 76),Z1068,Z1068⟩,⟨Z1768,(R Z5569 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2553 113),(R Z6851 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3713,(R Z7738 u94 94),Z194⟩,⟨Z1190,(R (R Z5007 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u70 Z1973 70),(R (R Z5750 u124 124) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7144 u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4060 u12 12) u76 76),(R Z7817 u95 95),(R u43 Z531 43)⟩,⟨Z1330,Z5229,Z1330,Z1330⟩,⟨Z2177,Z6334,Z2177,Z2177⟩,⟨Z2959,Z7427,Z2959,Z2959⟩⟩,⟨⟨Z970,(R Z4502 u124 124),Z970,Z970⟩,⟨Z1530,Z5358,Z1530,Z1530⟩,⟨(R u45 Z2331 45),Z6708,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3239,Z7529,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R Z7656 u94 94),(R u65 Z27 65)⟩,⟨Z1099,(R (R Z4954 u12 12) u76 76),Z1099,Z1099⟩,⟨(R u107 Z1830 107),(R Z5603 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z6871,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3765,Z7763,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u8 Z1218 8),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2020,(R Z5788 u126 126),Z2020,Z2020⟩,⟨Z2830,Z7169,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4102 u12 12) u76 76),Z7839,(R u109 Z664 109)⟩,⟨Z1395,Z5252,Z1395,Z1395⟩,⟨(R u43 Z2224 43),(R Z6418 u95 95),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3015 43),Z7449,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z994,(R Z4580 u124 124),Z994,Z994⟩,⟨Z1580,Z5390,Z1580,Z1580⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6784 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u56 Z3272 56),Z7557,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3602,Z7677,(R u65 Z64 65)⟩,⟨(R u70 Z1137 70),(R (R Z4972 u12 12) u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1873,(R Z5638 u90 90),Z1873,Z1873⟩,⟨Z2664,Z7076,Z2664,Z2664⟩⟩,⟨⟨(R Z349 u72 72),Z3830,(R Z7780 u94 94),(R Z349 u72 72)⟩,⟨Z1276,(R (R (R Z5048 u12 12) u76 76) u124 124),Z1276,Z1276⟩,⟨(R u8 Z2053 8),(R Z5837 u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u56 Z2849 56),Z7246,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4232,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1434 u12 12),(R Z5275 u126 126),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2242,Z6480,Z2242,Z2242⟩,⟨Z3075,Z7473,Z3075,Z3075⟩⟩,⟨⟨Z1016,(R Z4640 u124 124),Z1016,Z1016⟩,⟨Z1625,(R (R Z5441 u90 90) u126 126),Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z6806,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7589 u95 95),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R Z7703 u94 94),(R u65 Z125 65)⟩,⟨Z1163,(R (R (R Z4990 u12 12) u76 76) u90 90),Z1163,Z1163⟩,⟨Z1890,Z5693,Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z7113,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R Z7796 u94 94),(R u65 Z434 65)⟩,⟨Z1313,(R Z5206 u126 126),Z1313,Z1313⟩,⟨Z2077,Z6110,Z2077,Z2077⟩,⟨Z2893,(R Z7403 u95 95),Z2893,Z2893⟩⟩,⟨⟨Z922,Z4344,Z922,Z922⟩,⟨Z1481,(R (R Z5310 u124 124) u126 126),Z1481,Z1481⟩,⟨(R u109 Z2313 109),(R Z6600 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3171,(R Z7492 u94 94),Z3171,Z3171⟩⟩,⟨⟨Z1032,(R Z4732 u126 126),Z1032,Z1032⟩,⟨Z1669,Z5521,Z1669,Z1669⟩,⟨(R u113 Z2520 113),Z6828,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3412,(R Z7606 u95 95),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3521,Z7639,(R u1 Z11 1)⟩,⟨Z1076,(R (R Z4941 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1773,(R Z5578 u124 124),Z1773,Z1773⟩,⟨(R u113 Z2557 113),(R Z6855 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3722,(R Z7744 u95 95),(R u1 Z213 1)⟩,⟨Z1197,(R (R Z5012 u12 12) u76 76),Z1197,Z1197⟩,⟨Z1981,Z5763,Z1981,Z1981⟩,⟨(R (R Z2786 u120 120) u126 126),Z7152,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4070 u12 12) u76 76) u90 90),Z7823,(R u107 Z557 107)⟩,⟨Z1362,Z5234,Z1362,Z1362⟩,⟨Z2200,Z6350,Z2200,Z2200⟩,⟨Z2970,Z7431,Z2970,Z2970⟩⟩,⟨⟨Z981,Z4524,Z981,Z981⟩,⟨(R Z1540 u14 14),Z5368,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2337 45),Z6742,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3260 u95 95),(R Z7534 u94 94),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R Z7662 u95 95),(R u65 Z31 65)⟩,⟨Z1106,(R (R Z4958 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1849,(R Z5611 u90 90),Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z6876,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3774,Z7768,(R u8 Z308 8)⟩,⟨Z1229,(R (R Z5031 u12 12) u76 76),Z1229,Z1229⟩,⟨Z2026,(R Z5794 u126 126),Z2026,Z2026⟩,⟨(R Z2835 u120 120),(R Z7193 u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z724,(R (R (R Z4111 u12 12) u76 76) u124 124),Z7844,Z724⟩,⟨(R Z1408 u95 95),Z5257,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2228 107),Z6434,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R (R Z7453 u94 94) u95 95),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z998,Z4592,Z998,Z998⟩,⟨Z1584,Z5402,Z1584,Z1584⟩,⟨Z2456,Z6789,Z2456,Z2456⟩,⟨Z3277,(R Z7569 u94 94),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3610,Z7682,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1149,(R (R (R Z4977 u12 12) u76 76) u126 126),Z1149,Z1149⟩,⟨Z1877,(R (R (R Z5650 u90 90) u124 124) u126 126),Z1877,Z1877⟩,⟨(R Z2677 u120 120),Z7080,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u8 Z359 8),Z3843,(R Z7784 u94 94),(R u8 Z359 8)⟩,⟨Z1293,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1293,Z1293⟩,⟨(R u8 Z2058 8),(R (R Z5866 u124 124) u126 126),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2853 56),(R Z7259 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4252,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1439 u12 12),Z5286,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u43 Z2247 43),Z6550,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3105,Z7478,Z3105,Z3105⟩⟩,⟨⟨Z1020,(R Z4664 u124 124),Z1020,Z1020⟩,⟨Z1630,(R Z5452 u126 126),Z1630,Z1630⟩,⟨(R u113 Z2508 113),Z6811,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,Z7593,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R Z7710 u95 95),(R u65 Z130 65)⟩,⟨Z1167,(R (R Z4994 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u109 Z1918 109),Z5701,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),(R Z7119 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z3877,(R Z7803 u95 95),Z455⟩,⟨Z1317,Z5214,Z1317,Z1317⟩,⟨(R (R Z2099 u72 72) u120 120),Z6154,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u113 Z2924 113),Z7411,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4410 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5327 u90 90),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2317 109),Z6630,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3180,Z7499,Z3180,Z3180⟩⟩,⟨⟨Z1036,(R (R (R Z4924 u12 12) u76 76) u90 90),Z1036,Z1036⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),Z5532,(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2524 49),Z6834,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z7613,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,Z7647,(R u65 Z19 65)⟩,⟨Z1089,(R (R Z4945 u12 12) u76 76),Z1089,Z1089⟩,⟨Z1780,(R Z5585 u124 124),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z6859 u95 95),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3739,Z7754,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1201,(R (R Z5016 u12 12) u76 76),Z1201,Z1201⟩,⟨Z1986,Z5774,Z1986,Z1986⟩,⟨(R u56 Z2792 56),Z7161,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4080 u12 12) u76 76),Z7829,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1371,(R Z5240 u90 90),Z1371,Z1371⟩,⟨Z2204,Z6380,Z2204,Z2204⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7435 u94 94),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z985,(R Z4544 u124 124),Z985,Z985⟩,⟨(R Z1545 u14 14),Z5377,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 Z2360 109),Z6747,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3264,(R Z7538 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R Z7666 u95 95),(R u1 Z37 1)⟩,⟨Z1122,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1122,Z1122⟩,⟨Z1858,(R (R Z5622 u90 90) u124 124),Z1858,Z1858⟩,⟨(R u56 Z2634 56),Z6880,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z341,Z3800,(R (R Z7772 u94 94) u95 95),Z341⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5036 u12 12) u76 76),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2043,Z5802,Z2043,Z2043⟩,⟨(R u56 Z2841 56),(R Z7218 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z4118 u12 12) u76 76),Z7848,(R (R Z774 u80 80) u95 95)⟩,⟨Z1413,Z5263,Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R Z6458 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3047 u124 124),(R Z7457 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1002,(R Z4612 u124 124),Z1002,Z1002⟩,⟨Z1588,(R (R Z5415 u124 124) u126 126),Z1588,Z1588⟩,⟨(R Z2483 u80 80),Z6793,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u56 Z3281 56),Z7573,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7687,Z88⟩,⟨Z1153,(R (R (R Z4981 u12 12) u76 76) u90 90),Z1153,Z1153⟩,⟨Z1882,Z5658,Z1882,Z1882⟩,⟨Z2681,Z7097,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z363 8),Z3858,(R Z7788 u94 94),(R u8 Z363 8)⟩,⟨(R Z1304 u90 90),Z5197,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u56 Z2063 56),Z5978,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2857 56),(R Z7264 u94 94),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z883,Z4284,Z883,Z883⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5296 u126 126),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2270 107),(R Z6580 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3121 45),Z7482,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1024,Z4692,Z1024,Z1024⟩,⟨(R u16 Z1635 16),(R Z5492 u126 126),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2512 113),Z6815,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,(R Z7598 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3683,Z7728,(R Z165 u12 12)⟩,⟨Z1175,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1175,Z1175⟩,⟨Z1939,(R Z5715 u126 126),Z1939,Z1939⟩,⟨(R u56 Z2748 56),Z7133,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3882,(R Z7808 u95 95),(R (R Z480 u12 12) u14 14)⟩,⟨Z1321,(R Z5220 u126 126),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6300,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2942,Z7417,Z2942,Z2942⟩⟩,⟨⟨Z957,(R Z4444 u90 90),Z957,Z957⟩,⟨(R Z1517 u94 94),Z5339,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2322 109),Z6672,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3184,Z7508,Z3184,Z3184⟩⟩,⟨⟨Z1040,(R (R Z4928 u12 12) u76 76),Z1040,Z1040⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5543,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z6842,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,Z7619,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R (R Z7652 u94 94) u95 95),(R u65 Z23 65)⟩,⟨Z1094,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1094,Z1094⟩,⟨(R u107 Z1815 107),(R (R Z5596 u90 90) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2591 49),Z6865,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,Z7759,(R u65 Z239 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R Z5021 u12 12) u76 76),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1990,(R Z5781 u126 126),Z1990,Z1990⟩,⟨(R u56 Z2797 56),Z7165,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4090 u12 12) u76 76),Z7835,(R u109 Z657 109)⟩,⟨Z1388,(R (R Z5245 u90 90) u126 126),Z1388,Z1388⟩,⟨(R u43 Z2213 43),Z6406,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7443,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z990,Z4560,Z990,Z990⟩,⟨Z1576,Z5385,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6780,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3268,Z7548,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,Z7673,(R u1 Z44 1)⟩,⟨Z1128,(R (R Z4968 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1866,(R (R Z5630 u90 90) u126 126),Z1866,Z1866⟩,⟨(R u56 Z2646 56),Z7068,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z345,Z3826,(R Z7776 u94 94),Z345⟩,⟨Z1254,(R (R Z5042 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2048,(R Z5821 u126 126),Z2048,Z2048⟩,⟨(R u56 Z2845 56),Z7234,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4213,Z7852,(R u16 (R u8 Z786 8) 16)⟩,⟨Z1422,Z5269,Z1422,Z1422⟩,⟨(R u107 Z2238 107),Z6472,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3067,(R Z7463 u95 95),Z3067,Z3067⟩⟩,⟨⟨Z1006,Z4626,Z1006,Z1006⟩,⟨Z1592,(R Z5432 u90 90),Z1592,Z1592⟩,⟨(R u49 Z2491 49),(R Z6798 u95 95),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3300,Z7577,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R (R Z7697 u94 94) u95 95),(R u65 Z115 65)⟩,⟨Z1159,(R (R (R Z4985 u12 12) u76 76) u90 90),Z1159,Z1159⟩,⟨Z1886,(R Z5670 u126 126),Z1886,Z1886⟩,⟨(R u49 Z2694 49),Z7103,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3862,(R Z7792 u94 94),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1309,Z5201,Z1309,Z1309⟩,⟨(R u8 Z2067 8),Z6006,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u56 Z2861 56),Z7398,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z905,(R Z4308 u126 126),Z905,Z905⟩,⟨Z1467,Z5302,Z1467,Z1467⟩,⟨(R u45 Z2300 45),(R Z6592 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3150 109),Z7487,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1028,(R Z4704 u126 126),Z1028,Z1028⟩,⟨(R u16 Z1639 16),(R Z5509 u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2516 113),Z6822,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,(R Z7602 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3707,(R Z7734 u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨Z1181,(R (R Z5003 u12 12) u76 76),Z1181,Z1181⟩,⟨Z1964,Z5738,Z1964,Z1964⟩,⟨Z2759,(R Z7140 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u78 Z492 78),Z3886,(R Z7812 u95 95),(R u78 Z492 78)⟩,⟨Z1325,Z5224,Z1325,Z1325⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6316 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2950,Z7422,Z2950,Z2950⟩⟩,⟨⟨Z962,(R (R Z4460 u90 90) u124 124),Z962,Z962⟩,⟨Z1523,(R (R Z5349 u90 90) u124 124),Z1523,Z1523⟩,⟨(R u109 Z2326 109),Z6694,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3234,(R Z7522 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z1063,(R (R Z4932 u12 12) u76 76),Z1063,Z1063⟩,⟨Z1742,(R Z5549 u126 126),Z1742,Z1742⟩,⟨(R u113 Z2549 113),Z6847,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3498,Z7625,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,Z7632,(R u1 Z5 1)⟩,⟨Z1070,(R (R Z4938 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1769,(R Z5570 u126 126),Z1769,Z1769⟩,⟨(R u113 Z2554 113),(R Z6852 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3715,(R Z7739 u94 94),(R u1 Z206 1)⟩,⟨Z1193,(R (R (R Z5009 u12 12) u76 76) u124 124),Z1193,Z1193⟩,⟨Z1975,(R Z5752 u126 126),Z1975,Z1975⟩,⟨(R Z2783 u120 120),(R Z7149 u95 95),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4062 u12 12) u76 76),Z7819,(R u107 Z551 107)⟩,⟨Z1333,Z5230,Z1333,Z1333⟩,⟨Z2178,Z6336,Z2178,Z2178⟩,⟨Z2962,Z7428,Z2962,Z2962⟩⟩,⟨⟨Z972,Z4516,Z972,Z972⟩,⟨Z1532,(R Z5361 u126 126),Z1532,Z1532⟩,⟨(R u45 Z2332 45),Z6733,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3242,(R (R Z7531 u94 94) u95 95),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7657 u94 94),(R u65 Z28 65)⟩,⟨Z1100,(R (R Z4955 u12 12) u76 76),Z1100,Z1100⟩,⟨Z1837,(R (R Z5606 u90 90) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6872,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3767,Z7764,(R u78 (R u70 Z293 70) 78)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R Z5028 u12 12) u76 76),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2021,Z5789,Z2021,Z2021⟩,⟨Z2831,Z7170,Z2831,Z2831⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4104 u12 12) u76 76),Z7841,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1400,Z5253,Z1400,Z1400⟩,⟨(R u43 Z2225 43),Z6422,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),Z7450,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z995,(R Z4584 u126 126),Z995,Z995⟩,⟨Z1581,Z5392,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6785 u95 95),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u56 Z3273 56),Z7562,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3606,Z7678,(R u65 Z65 65)⟩,⟨(R u70 Z1140 70),(R (R Z4973 u12 12) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1874,(R (R Z5644 u90 90) u124 124),Z1874,Z1874⟩,⟨Z2670,Z7077,Z2670,Z2670⟩⟩,⟨⟨(R Z350 u72 72),Z3831,(R Z7781 u94 94),(R Z350 u72 72)⟩,⟨Z1278,(R (R (R Z5049 u12 12) u76 76) u126 126),Z1278,Z1278⟩,⟨(R u56 Z2055 56),Z5842,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2850 56),(R Z7248 u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4234,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1435,Z5276,Z1435,Z1435⟩,⟨(R u43 Z2243 43),Z6482,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3076,Z7474,Z3076,Z3076⟩⟩,⟨⟨Z1017,(R Z4644 u126 126),Z1017,Z1017⟩,⟨Z1626,(R Z5442 u90 90),Z1626,Z1626⟩,⟨(R u49 Z2505 49),Z6808,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7590,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R Z7704 u94 94),(R u65 Z126 65)⟩,⟨Z1164,(R (R Z4991 u12 12) u76 76),Z1164,Z1164⟩,⟨(R u45 Z1892 45),(R Z5696 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z7114,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R Z7797 u95 95),(R u65 Z440 65)⟩,⟨Z1314,Z5207,Z1314,Z1314⟩,⟨Z2080,Z6118,Z2080,Z2080⟩,⟨(R u49 Z2902 49),Z7405,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4362 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1489,(R Z5311 u124 124),Z1489,Z1489⟩,⟨(R u109 Z2314 109),(R Z6610 u95 95),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3173,Z7494,Z3173,Z3173⟩⟩,⟨⟨Z1033,(R (R Z4921 u12 12) u76 76),Z1033,Z1033⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),Z5522,(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2521 113),Z6829,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R Z7607 u95 95),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,Z7641,(R u1 Z12 1)⟩,⟨Z1077,(R (R Z4942 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1774,(R Z5579 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R Z6856 u95 95),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3733,(R Z7745 u95 95),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1198 u95 95),(R (R Z5013 u12 12) u76 76),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u70 Z1982 70),(R Z5766 u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2787,Z7158,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4072 u12 12) u76 76) u90 90),Z7825,(R u107 Z558 107)⟩,⟨Z1365,(R Z5235 u90 90),Z1365,Z1365⟩,⟨Z2201,Z6356,Z2201,Z2201⟩,⟨Z2971,Z7432,Z2971,Z2971⟩⟩,⟨⟨Z982,Z4532,Z982,Z982⟩,⟨Z1541,(R Z5371 u126 126),Z1541,Z1541⟩,⟨(R u109 Z2356 109),Z6744,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3261 u95 95),(R Z7535 u94 94),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R Z7663 u95 95),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z4959 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1850,(R (R Z5614 u90 90) u124 124),Z1850,Z1850⟩,⟨Z2626,Z6877,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z309 8),Z3794,(R (R Z7769 u94 94) u95 95),(R u8 Z309 8)⟩,⟨Z1232,(R (R (R Z5033 u12 12) u76 76) u124 124),Z1232,Z1232⟩,⟨Z2029,(R Z5799 u124 124),Z2029,Z2029⟩,⟨(R Z2836 u120 120),(R Z7194 u95 95),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4112 u12 12) u76 76) u124 124),Z7845,(R u16 Z732 16)⟩,⟨(R Z1409 u95 95),Z5258,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2229 107),Z6438,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),(R Z7454 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z999,Z4596,Z999,Z999⟩,⟨Z1585,(R Z5409 u124 124),Z1585,Z1585⟩,⟨Z2475,Z6790,Z2475,Z2475⟩,⟨(R u56 Z3278 56),(R Z7570 u95 95),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7683,(R u65 Z69 65)⟩,⟨Z1150,(R (R Z4978 u12 12) u76 76),Z1150,Z1150⟩,⟨Z1879,(R (R Z5651 u90 90) u124 124),Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R Z7086 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3847,(R Z7785 u94 94),(R u8 Z360 8)⟩,⟨Z1296,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1296,Z1296⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z5867 u124 124),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2854 56),(R Z7260 u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4261 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1444,(R Z5289 u124 124),Z1444,Z1444⟩,⟨(R u43 Z2248 43),Z6554,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3108 45),Z7479,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1021,Z4676,Z1021,Z1021⟩,⟨(R u16 Z1631 16),(R Z5462 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2509 113),Z6812,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,Z7594,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3675,Z7712,Z139⟩,⟨Z1168,(R (R Z4995 u12 12) u76 76),Z1168,Z1168⟩,⟨(R u109 Z1924 109),(R (R Z5705 u124 124) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),(R Z7128 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z459,Z3878,(R Z7804 u95 95),Z459⟩,⟨Z1318,Z5215,Z1318,Z1318⟩,⟨(R (R Z2100 u72 72) u120 120),Z6182,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u113 Z2928 113),Z7413,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4426 u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5329,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2319 109),Z6632,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3181,(R Z7503 u94 94),Z3181,Z3181⟩⟩,⟨⟨Z1037,(R (R Z4925 u12 12) u76 76),Z1037,Z1037⟩,⟨(R (R Z1676 u80 80) u95 95),Z5537,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u49 Z2525 49),Z6837,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3469,Z7614,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7648,(R u65 Z20 65)⟩,⟨Z1090,(R (R Z4946 u12 12) u76 76),Z1090,Z1090⟩,⟨Z1781,(R Z5586 u126 126),Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R Z6861 u95 95),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7755,(R u65 Z232 65)⟩,⟨(R u8 Z1204 8),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u70 Z1987 70),(R Z5776 u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u56 Z2794 56),Z7162,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4082 u12 12) u76 76),Z7832,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1377,(R Z5241 u90 90),Z1377,Z1377⟩,⟨Z2205,Z6384,Z2205,Z2205⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7436 u95 95),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z986,(R Z4546 u126 126),Z986,Z986⟩,⟨Z1573,(R Z5379 u124 124),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6755 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3265,(R Z7541 u95 95),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3586,Z7667,(R u1 Z38 1)⟩,⟨(R u70 Z1124 70),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1862,(R (R Z5623 u90 90) u126 126),Z1862,Z1862⟩,⟨(R u56 Z2639 56),Z6883,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z342,Z3813,(R (R Z7773 u94 94) u95 95),Z342⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z5039 u12 12) u76 76) u124 124),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2044,(R (R Z5814 u124 124) u126 126),Z2044,Z2044⟩,⟨(R u56 Z2842 56),Z7220,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z4120 u12 12) u76 76),Z7849,(R (R Z775 u80 80) u95 95)⟩,⟨Z1414,(R Z5266 u126 126),Z1414,Z1414⟩,⟨(R u107 Z2234 107),(R Z6460 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3061,(R Z7458 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z1003,(R Z4616 u126 126),Z1003,Z1003⟩,⟨Z1589,(R Z5418 u90 90),Z1589,Z1589⟩,⟨(R Z2484 u80 80),Z6794,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u56 Z3282 56),Z7574,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7688 u94 94),(R u1 Z91 1)⟩,⟨Z1154,(R (R (R Z4982 u12 12) u76 76) u90 90),Z1154,Z1154⟩,⟨Z1883,Z5662,Z1883,Z1883⟩,⟨(R u49 Z2682 49),(R Z7098 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3859,(R Z7789 u94 94),(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1305 u90 90),Z5198,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2064 8),Z5984,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u56 Z2858 56),Z7288,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z894,Z4285,Z894,Z894⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),Z5298,(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R Z6586 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3143 109),Z7483,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1025,(R Z4698 u124 124),Z1025,Z1025⟩,⟨Z1636,(R (R Z5506 u124 124) u126 126),Z1636,Z1636⟩,⟨(R u113 Z2513 113),Z6816,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,(R Z7599 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z177,Z3684,Z7729,Z177⟩,⟨Z1177,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1177,Z1177⟩,⟨Z1943,Z5716,Z1943,Z1943⟩,⟨(R u56 Z2749 56),(R (R Z7137 u94 94) u95 95),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z483 u12 12),Z3883,(R Z7809 u95 95),(R Z483 u12 12)⟩,⟨Z1322,Z5221,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6302,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,Z7418,Z2946,Z2946⟩⟩,⟨⟨Z958,(R Z4448 u90 90),Z958,Z958⟩,⟨(R Z1518 u95 95),(R Z5343 u90 90),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2323 109),Z6674,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,Z7511,Z3211,Z3211⟩⟩,⟨⟨Z1041,(R (R Z4929 u12 12) u76 76),Z1041,Z1041⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5544,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),Z6843,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3493,Z7622,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R Z7653 u94 94),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z4951 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u107 Z1818 107),(R Z5597 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z6866,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3761,Z7760,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u56 Z1214 56),(R (R Z5023 u12 12) u76 76),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2006,Z5782,Z2006,Z2006⟩,⟨Z2807,Z7166,Z2807,Z2807⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4092 u12 12) u76 76),Z7836,(R u109 Z659 109)⟩,⟨Z1389,(R Z5246 u90 90),Z1389,Z1389⟩,⟨(R u43 Z2214 43),Z6410,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3005 43),(R Z7444 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z991,Z4568,Z991,Z991⟩,⟨Z1577,(R Z5387 u124 124),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6781,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u56 Z3269 56),Z7552,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z7674,(R u1 Z45 1)⟩,⟨(R u70 Z1131 70),(R (R Z4969 u12 12) u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1867,(R Z5631 u90 90),Z1867,Z1867⟩,⟨(R u56 Z2647 56),Z7069,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z346,Z3827,(R Z7777 u94 94),Z346⟩,⟨Z1255,(R (R (R Z5044 u12 12) u76 76) u124 124),Z1255,Z1255⟩,⟨Z2049,(R Z5825 u124 124),Z2049,Z2049⟩,⟨(R u56 Z2846 56),Z7238,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z787 16),Z4215,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1426,Z5270,Z1426,Z1426⟩,⟨(R u107 Z2239 107),Z6474,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3070,(R Z7464 u95 95),Z3070,Z3070⟩⟩,⟨⟨Z1007,Z4628,Z1007,Z1007⟩,⟨Z1593,(R Z5433 u90 90),Z1593,Z1593⟩,⟨(R u49 Z2492 49),Z6800,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7579 u94 94),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R Z7698 u94 94),(R u65 Z116 65)⟩,⟨Z1160,(R (R (R Z4986 u12 12) u76 76) u90 90),Z1160,Z1160⟩,⟨Z1887,Z5671,Z1887,Z1887⟩,⟨(R u49 Z2700 49),Z7104,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3863,(R Z7793 u94 94),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1310,Z5202,Z1310,Z1310⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6008,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u56 Z2864 56),Z7399,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z906,Z4312,Z906,Z906⟩,⟨Z1468,(R Z5304 u124 124),Z1468,Z1468⟩,⟨(R u45 Z2301 45),(R Z6597 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),Z7488,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1029,Z4706,Z1029,Z1029⟩,⟨(R u16 Z1642 16),(R Z5514 u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2517 113),Z6823,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,(R Z7603 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3708,(R Z7735 u94 94),(R Z190 u72 72)⟩,⟨Z1184,(R (R Z5004 u12 12) u76 76),Z1184,Z1184⟩,⟨(R Z1966 u6 6),(R Z5744 u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2770,(R Z7141 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4054 u12 12) u76 76),(R Z7813 u95 95),(R u78 Z503 78)⟩,⟨Z1326,Z5225,Z1326,Z1326⟩,⟨Z2155,Z6326,Z2155,Z2155⟩,⟨Z2956,Z7424,Z2956,Z2956⟩⟩,⟨⟨Z967,(R (R Z4462 u90 90) u126 126),Z967,Z967⟩,⟨Z1524,(R (R Z5350 u90 90) u126 126),Z1524,Z1524⟩,⟨(R u109 Z2327 109),Z6698,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3235,(R Z7523 u95 95),Z3235,Z3235⟩⟩,⟨⟨Z1064,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1064,Z1064⟩,⟨Z1754,Z5550,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R (R Z6848 u94 94) u95 95),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,Z7626,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,Z7633,(R u1 Z8 1)⟩,⟨Z1071,(R (R (R Z4939 u12 12) u76 76) u90 90),Z1071,Z1071⟩,⟨Z1771,(R Z5575 u126 126),Z1771,Z1771⟩,⟨(R u113 Z2555 113),(R Z6853 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3716,(R Z7740 u94 94),(R u1 Z207 1)⟩,⟨(R Z1195 u95 95),(R (R (R Z5010 u12 12) u76 76) u126 126),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u70 Z1976 70),Z5756,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7150 u95 95),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4064 u12 12) u76 76),Z7821,(R u107 Z554 107)⟩,⟨Z1360,(R Z5232 u124 124),Z1360,Z1360⟩,⟨Z2180,Z6346,Z2180,Z2180⟩,⟨Z2965,Z7429,Z2965,Z2965⟩⟩,⟨⟨Z979,Z4518,Z979,Z979⟩,⟨Z1534,Z5362,Z1534,Z1534⟩,⟨(R u45 Z2334 45),Z6735,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3248,(R Z7532 u94 94),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R Z7658 u94 94),(R u65 Z29 65)⟩,⟨Z1102,(R (R Z4956 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1838,(R Z5609 u90 90),Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6873,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3769,Z7765,(R (R u70 Z296 70) u72 72)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z5029 u12 12) u76 76),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2023,Z5791,Z2023,Z2023⟩,⟨Z2833,Z7191,Z2833,Z2833⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z4109 u12 12) u76 76) u124 124),Z7842,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1401,(R Z5255 u124 124),Z1401,Z1401⟩,⟨(R u107 Z2226 107),Z6426,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3019 43),Z7451,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z996,Z4585,Z996,Z996⟩,⟨Z1582,(R Z5395 u126 126),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6787,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u56 Z3275 56),Z7563,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3608,Z7679,(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1143 u94 94),(R (R Z4974 u12 12) u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1875,(R (R Z5645 u90 90) u126 126),Z1875,Z1875⟩,⟨(R (R Z2675 u120 120) u124 124),Z7078,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z351 u72 72),Z3833,(R Z7782 u94 94),(R Z351 u72 72)⟩,⟨Z1279,(R (R Z5050 u12 12) u76 76),Z1279,Z1279⟩,⟨(R u8 Z2056 8),(R Z5852 u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2851 56),Z7255,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4236,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1437 u12 12),(R Z5282 u124 124),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u43 Z2244 43),Z6490,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3077,Z7475,Z3077,Z3077⟩⟩,⟨⟨Z1018,Z4648,Z1018,Z1018⟩,⟨Z1627,Z5443,Z1627,Z1627⟩,⟨(R u113 Z2506 113),(R Z6809 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7591,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R Z7708 u95 95),(R u65 Z127 65)⟩,⟨Z1165,(R (R Z4992 u12 12) u76 76),Z1165,Z1165⟩,⟨(R u45 Z1898 45),(R Z5699 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2718 113),Z7116,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R Z7798 u95 95),(R u65 Z446 65)⟩,⟨Z1315,Z5208,Z1315,Z1315⟩,⟨Z2086,(R Z6134 u94 94),Z2086,Z2086⟩,⟨Z2916,Z7406,Z2916,Z2916⟩⟩,⟨⟨(R Z931 u90 90),(R Z4364 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1509,(R Z5312 u126 126),Z1509,Z1509⟩,⟨(R u109 Z2315 109),(R Z6614 u95 95),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3176,Z7496,Z3176,Z3176⟩⟩,⟨⟨Z1034,(R (R Z4922 u12 12) u76 76),Z1034,Z1034⟩,⟨(R (R Z1673 u94 94) u95 95),Z5526,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨Z2522,(R Z6830 u94 94),Z2522,Z2522⟩,⟨Z3418,(R Z7608 u95 95),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3525,(R Z7643 u94 94),(R u1 Z16 1)⟩,⟨Z1082,(R (R Z4943 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1778,Z5580,Z1778,Z1778⟩,⟨Z2574,(R Z6857 u95 95),Z2574,Z2574⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3735,Z7750,(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1199 u95 95),(R (R Z5014 u12 12) u76 76),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u70 Z1984 70),(R Z5772 u126 126),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u56 Z2789 56),Z7159,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4076 u12 12) u76 76),Z7826,(R Z559 u76 76)⟩,⟨Z1368,(R Z5236 u90 90),Z1368,Z1368⟩,⟨Z2202,(R Z6368 u94 94),Z2202,Z2202⟩,⟨Z2972,Z7433,Z2972,Z2972⟩⟩,⟨⟨Z983,Z4534,Z983,Z983⟩,⟨(R Z1543 u14 14),Z5372,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 Z2357 109),Z6745,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3262 u95 95),(R Z7536 u94 94),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R Z7664 u95 95),(R u65 Z34 65)⟩,⟨Z1110,(R (R Z4960 u12 12) u76 76),Z1110,Z1110⟩,⟨Z1853,(R (R Z5615 u90 90) u126 126),Z1853,Z1853⟩,⟨Z2628,Z6878,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z310 8),Z3797,(R (R Z7770 u94 94) u95 95),(R u8 Z310 8)⟩,⟨Z1238,(R (R (R Z5034 u12 12) u76 76) u126 126),Z1238,Z1238⟩,⟨Z2032,(R Z5800 u126 126),Z2032,Z2032⟩,⟨(R Z2837 u120 120),Z7200,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z750,(R (R (R Z4114 u12 12) u76 76) u126 126),Z7846,Z750⟩,⟨(R Z1411 u95 95),Z5261,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2230 107),Z6442,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),(R Z7455 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1000,Z4600,Z1000,Z1000⟩,⟨Z1586,(R Z5410 u126 126),Z1586,Z1586⟩,⟨Z2478,Z6791,Z2478,Z2478⟩,⟨(R u56 Z3279 56),Z7571,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7684,(R u65 Z70 65)⟩,⟨Z1151,(R (R (R Z4979 u12 12) u76 76) u90 90),Z1151,Z1151⟩,⟨Z1880,(R (R Z5652 u90 90) u126 126),Z1880,Z1880⟩,⟨(R (R Z2679 u120 120) u124 124),Z7091,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3848,(R Z7786 u94 94),(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1301 u90 90),Z5194,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 Z2061 56),(R (R Z5872 u124 124) u126 126),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2855 56),(R Z7261 u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4277,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5290 u126 126),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2250 43),Z6558,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3111 45),Z7480,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1022,(R Z4684 u124 124),Z1022,Z1022⟩,⟨(R u16 Z1633 16),Z5483,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2510 113),Z6813,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3322,Z7596,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3677,Z7718,Z141⟩,⟨Z1172,(R (R Z4996 u12 12) u76 76),Z1172,Z1172⟩,⟨(R u109 Z1925 109),(R Z5707 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),(R Z7129 u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z469,Z3880,(R Z7805 u95 95),Z469⟩,⟨Z1319,Z5216,Z1319,Z1319⟩,⟨(R (R Z2101 u72 72) u120 120),Z6296,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u113 Z2934 113),(R Z7414 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z936,(R Z4430 u90 90),Z936,Z936⟩,⟨(R (R Z1515 u94 94) u95 95),Z5331,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2320 109),Z6654,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3182,Z7506,Z3182,Z3182⟩⟩,⟨⟨Z1038,(R (R Z4926 u12 12) u76 76),Z1038,Z1038⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5540 u126 126),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2526 49),(R Z6839 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,Z7616,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,Z7649,(R u65 Z21 65)⟩,⟨Z1091,(R (R Z4947 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1782,(R Z5587 u90 90),Z1782,Z1782⟩,⟨(R u49 Z2588 49),Z6863,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7757,(R u65 Z233 65)⟩,⟨(R u56 Z1208 56),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u70 Z1988 70),(R Z5777 u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u56 Z2795 56),Z7163,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4084 u12 12) u76 76),Z7833,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1381,(R Z5242 u90 90),Z1381,Z1381⟩,⟨Z2206,Z6402,Z2206,Z2206⟩,⟨(R (R Z2996 u90 90) u124 124),Z7440,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z988,(R Z4548 u126 126),Z988,Z988⟩,⟨Z1574,(R Z5380 u126 126),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6758,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u56 Z3266 56),(R Z7543 u95 95),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7668,(R u1 Z39 1)⟩,⟨Z1125,(R (R Z4965 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1863,(R Z5627 u90 90),Z1863,Z1863⟩,⟨(R u56 Z2640 56),(R Z7044 u94 94),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z343,Z3817,(R (R Z7774 u94 94) u95 95),Z343⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z5040 u12 12) u76 76) u126 126),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2046,(R Z5815 u124 124),Z2046,Z2046⟩,⟨(R u56 Z2843 56),(R Z7229 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z776 u95 95),(R Z4202 u90 90),Z7850,(R Z776 u95 95)⟩,⟨Z1417,Z5267,Z1417,Z1417⟩,⟨(R u107 Z2235 107),(R Z6462 u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3063,(R Z7459 u94 94),Z3063,Z3063⟩⟩,⟨⟨Z1004,Z4620,Z1004,Z1004⟩,⟨Z1590,Z5430,Z1590,Z1590⟩,⟨(R Z2485 u80 80),Z6796,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3283,Z7575,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z7693,(R u1 Z100 1)⟩,⟨Z1155,(R (R (R Z4983 u12 12) u76 76) u90 90),Z1155,Z1155⟩,⟨Z1884,Z5665,Z1884,Z1884⟩,⟨(R u49 Z2687 49),Z7101,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3860,(R Z7790 u94 94),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1306,Z5199,Z1306,Z1306⟩,⟨(R u56 (R u8 Z2065 8) 56),(R Z5994 u94 94),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u56 Z2859 56),Z7289,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z898,Z4292,Z898,Z898⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5300 u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u45 Z2297 45),(R Z6588 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 Z3145 109),Z7484,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1026,(R Z4700 u124 124),Z1026,Z1026⟩,⟨(R u16 Z1637 16),(R Z5507 u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2514 113),Z6819,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,(R Z7600 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z183,Z3686,Z7732,Z183⟩,⟨Z1178,(R (R Z5001 u12 12) u76 76),Z1178,Z1178⟩,⟨Z1949,Z5720,Z1949,Z1949⟩,⟨(R u56 Z2750 56),(R Z7138 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z484 u14 14),Z3884,(R Z7810 u95 95),(R Z484 u14 14)⟩,⟨Z1323,(R Z5222 u90 90),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6304,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2947,Z7419,Z2947,Z2947⟩⟩,⟨⟨Z959,(R Z4450 u90 90),Z959,Z959⟩,⟨Z1520,(R Z5345 u90 90),Z1520,Z1520⟩,⟨(R u109 Z2324 109),Z6678,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3220,(R Z7513 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1042,(R (R Z4930 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5546,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z6844,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,Z7623,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R Z7654 u94 94),(R u65 Z25 65)⟩,⟨Z1096,(R (R Z4952 u12 12) u76 76),Z1096,Z1096⟩,⟨(R u107 Z1819 107),(R Z5598 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3762,Z7761,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u8 Z1215 8),(R (R Z5024 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2017,(R (R Z5786 u124 124) u126 126),Z2017,Z2017⟩,⟨Z2827,Z7167,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4096 u12 12) u76 76),Z7837,(R u109 Z660 109)⟩,⟨Z1390,Z5247,Z1390,Z1390⟩,⟨(R u43 Z2216 43),(R Z6414 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3009 43),Z7447,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z992,Z4570,Z992,Z992⟩,⟨Z1578,(R Z5388 u126 126),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6782,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3270,Z7553,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3598,Z7675,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1133 70),(R (R Z4970 u12 12) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1869,(R Z5632 u90 90),Z1869,Z1869⟩,⟨Z2648,Z7072,Z2648,Z2648⟩⟩,⟨⟨(R Z347 u72 72),Z3828,(R Z7778 u94 94),(R Z347 u72 72)⟩,⟨Z1258,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1258,Z1258⟩,⟨Z2051,(R Z5830 u126 126),Z2051,Z2051⟩,⟨(R u56 Z2847 56),(R Z7239 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4220,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1428,Z5271,Z1428,Z1428⟩,⟨(R u107 Z2240 107),Z6476,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3073,(R Z7466 u95 95),Z3073,Z3073⟩⟩,⟨⟨Z1008,Z4630,Z1008,Z1008⟩,⟨Z1594,(R Z5435 u90 90),Z1594,Z1594⟩,⟨(R u49 Z2495 49),Z6801,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7584,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R Z7700 u94 94),(R u65 Z117 65)⟩,⟨Z1161,(R (R (R (R Z4988 u12 12) u76 76) u90 90) u124 124),Z1161,Z1161⟩,⟨Z1888,Z5675,Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R Z7109 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z3866,(R Z7794 u94 94),Z406⟩,⟨Z1311,Z5203,Z1311,Z1311⟩,⟨(R u56 (R u8 Z2069 8) 56),Z6012,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u56 Z2865 56),Z7401,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z907,Z4336,Z907,Z907⟩,⟨Z1471,(R Z5305 u126 126),Z1471,Z1471⟩,⟨(R u45 Z2309 45),(R Z6598 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3153 u126 126),Z7489,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1030,(R (R Z4724 u124 124) u126 126),Z1030,Z1030⟩,⟨Z1643,(R Z5515 u90 90),Z1643,Z1643⟩,⟨(R u113 Z2518 113),Z6824,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,(R Z7604 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3710,(R Z7736 u94 94),(R (R Z192 u72 72) u76 76)⟩,⟨Z1186,(R (R Z5005 u12 12) u76 76),Z1186,Z1186⟩,⟨(R Z1967 u6 6),(R Z5745 u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2779,(R Z7142 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4056 u12 12) u76 76),(R Z7814 u95 95),(R (R Z509 u76 76) u90 90)⟩,⟨Z1327,Z5227,Z1327,Z1327⟩,⟨Z2175,Z6328,Z2175,Z2175⟩,⟨Z2957,(R Z7425 u94 94),Z2957,Z2957⟩⟩,⟨⟨Z968,(R (R Z4464 u90 90) u126 126),Z968,Z968⟩,⟨Z1526,(R Z5351 u90 90),Z1526,Z1526⟩,⟨(R u109 Z2328 109),Z6700,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3236,Z7526,Z3236,Z3236⟩⟩,⟨⟨Z1065,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1065,Z1065⟩,⟨Z1755,(R Z5564 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6849 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3501,Z7627,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33691 ok33691)
