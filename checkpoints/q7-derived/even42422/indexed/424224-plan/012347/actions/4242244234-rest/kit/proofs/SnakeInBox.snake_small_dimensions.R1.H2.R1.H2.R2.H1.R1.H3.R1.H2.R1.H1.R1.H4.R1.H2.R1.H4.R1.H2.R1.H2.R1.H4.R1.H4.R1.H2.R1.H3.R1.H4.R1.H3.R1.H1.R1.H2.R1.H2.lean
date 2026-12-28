import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s25929 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214327) (lf 3589) (lf 3589)) (node (lf 5513169417) (lf 33860679696) (lf 5513169417) (lf 5513169417)) (node (lf 28104298121) (lf 7330049980126216) (lf 28104298121) (lf 28104298121)) (lf 64872167)) (node (node (lf 27022135943) (lf 205711) (lf 27022135943) (lf 27022135943)) (node (lf 88745) (lf 6766965536346142) (lf 88745) (lf 88745)) (node (lf 13040393805) (lf 14319978842124) (lf 13040393805) (lf 13040393805)) (lf 30729779)) (node (node (lf 10876099081) (lf 15419376713758) (lf 10876099081) (lf 10876099081)) (node (lf 48590505) (lf 25814925356) (lf 48590505) (lf 48590505)) (node (lf 126615) (lf 8177090014781476) (lf 126615) (lf 126615)) (lf 33356411)) (node (node (lf 95899) (lf 65111672) (lf 95899) (lf 95899)) (node (lf 66944699) (lf 33876408396) (lf 66944699) (lf 66944699)) (node (lf 115423) (lf 9020693001832504) (lf 115423) (lf 115423)) (lf 17695063011520))) (node (node (node (lf 99979) (lf 216393) (lf 99979) (lf 99979)) (node (lf 48583333) (lf 7470652178059288) (lf 48583333) (lf 48583333)) (node (lf 104011) (lf 8176261622958088) (lf 104011) (lf 104011)) (lf 31333388969)) (node (node (lf 11278859) (lf 212349) (lf 11278859) (lf 11278859)) (node (lf 49114803) (lf 7190414955148318) (lf 49114803) (lf 49114803)) (node (lf 30253882057) (lf 16236883769358) (lf 30253882057) (lf 30253882057)) (lf 65399525)) (node (node (lf 9716662359303172) (lf 51206188) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 33468797593) (lf 8954170937243692) (lf 33468797593) (lf 33468797593)) (node (lf 56994457) (lf 13491315439654) (lf 56994457) (lf 56994457)) (lf 6849983639570143324)) (node (node (lf 5155429569463331854) (lf 20438855696) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34544647865) (lf 34157427836) (lf 34544647865) (lf 34544647865)) (node (lf 54885) (lf 15970863194172) (lf 54885) (lf 54885)) (lf 200969))) (node (node (node (lf 51712645) (lf 210263) (lf 51712645) (lf 51712645)) (node (lf 25144153739) (lf 7190414149841944) (lf 25144153739) (lf 25144153739)) (node (lf 10891856397) (lf 13491046991884) (lf 10891856397) (lf 10891856397)) (lf 65919723)) (node (node (lf 10611335695) (lf 13426105548816) (lf 10611335695) (lf 10611335695)) (node (lf 24742807700) (lf 8739764289181726) (lf 24742807700) (lf 24742807700)) (node (lf 15727897157) (lf 17612083853332) (lf 15727897157) (lf 15727897157)) (lf 66973415)) (node (node (lf 14433815) (lf 48842298) (lf 14433815) (lf 14433815)) (node (lf 8740173357) (lf 8950049647657018) (lf 8740173357) (lf 8740173357)) (node (lf 113363) (lf 13491852310570) (lf 113363) (lf 113363)) (lf 17347436095)) (node (node (lf 25461265) (lf 6415394811697168) (lf 25461265) (lf 25461265)) (node (lf 30789702341) (lf 29985120316) (lf 30789702341) (lf 30789702341)) (node (lf 120483) (lf 8177093504442430) (lf 120483) (lf 120483)) (lf 202005))) (node (node (node (lf 6977933276680327) (lf 197987) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31855040165) (lf 7895338547451928) (lf 31855040165) (lf 31855040165)) (node (lf 16247379040964) (lf 16240641856524) (lf 16247379040964) (lf 16247379040964)) (lf 34019330733)) (node (node (lf 41754251) (lf 14594741413912) (lf 41754251) (lf 41754251)) (node (lf 8668436978558102) (lf 7472303592996904) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 61011) (lf 12666411184164) (lf 61011) (lf 61011)) (lf 34559356649)) (node (node (lf 5047131659050690568) (lf 53577292) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17062196791) (lf 30115151936) (lf 17062196791) (lf 17062196791)) (node (lf 32815701) (lf 15966836652082) (lf 32815701) (lf 32815701)) (lf 17347428929)) (node (node (lf 44386949) (lf 7261194137665552) (lf 44386949) (lf 44386949)) (node (lf 8106588688450694) (lf 9776435043336) (lf 8106588688450694) (lf 8106588688450694)) (lf 61196965) (lf 208165)))) (node (node (node (node (lf 9739) (lf 203069) (lf 9739) (lf 9739)) (node (lf 14103629321) (lf 6062590089247768) (lf 14103629321) (lf 14103629321)) (node (lf 31329718981) (lf 12662653087752) (lf 31329718981) (lf 31329718981)) (lf 60657319)) (node (node (lf 27022135941) (lf 207221) (lf 27022135941) (lf 27022135941)) (node (lf 86673) (lf 6415396690745374) (lf 86673) (lf 86673)) (node (lf 13040393745) (lf 17620136927244) (lf 13040393745) (lf 13040393745)) (lf 16808995443)) (node (node (lf 28089589385) (lf 17339227109406) (lf 28089589385) (lf 28089589385)) (node (lf 33470902967) (lf 27693980716) (lf 33470902967) (lf 33470902967)) (node (lf 23374409) (lf 9023988852385828) (lf 23374409) (lf 23374409)) (lf 66976507)) (node (node (lf 49100427) (lf 66684542) (lf 49100427) (lf 49100427)) (node (lf 34275683999) (lf 33340059726) (lf 34275683999) (lf 34275683999)) (node (lf 115297) (lf 13494536666172) (lf 115297) (lf 115297)) (lf 197891))) (node (node (node (lf 3412485) (lf 218445) (lf 3412485) (lf 3412485)) (node (lf 48583305) (lf 6556133374842904) (lf 48583305) (lf 48583305)) (node (lf 54368971) (lf 11289062546444) (lf 54368971) (lf 54368971)) (lf 33481396905)) (node (node (lf 44906123) (lf 210303) (lf 44906123) (lf 44906123)) (node (lf 63796915) (lf 8949633572697118) (lf 63796915) (lf 63796915)) (node (lf 15421268400328) (lf 8600948797657102) (lf 15421268400328) (lf 15421268400328)) (lf 64342741)) (node (node (lf 76435) (lf 13425310200886) (lf 76435) (lf 76435)) (node (lf 8471737899) (lf 7894517940256822) (lf 8471737899) (lf 8471737899)) (node (lf 65385161) (lf 16377544472614) (lf 65385161) (lf 65385161)) (lf 6849983638762731580)) (node (node (lf 15281266963598) (lf 6062589015505936) (lf 15281266963598) (lf 15281266963598)) (node (lf 35395) (lf 31733897228) (lf 35395) (lf 35395)) (node (lf 6381115388755739682) (lf 17620136927292) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198925))) (node (node (node (lf 3936775) (lf 218455) (lf 3936775) (lf 3936775)) (node (lf 6051088909) (lf 7050088977301528) (lf 6051088909) (lf 6051088909)) (node (lf 5984586550283113484) (lf 16377276024844) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 65918635)) (node (node (lf 9505144613903882) (lf 42803216) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 8470687283) (lf 28495620126) (lf 8470687283) (lf 8470687283)) (node (lf 6128138514200037396) (lf 6274522567693348) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 127609)) (node (node (lf 41758355) (lf 14044996081728) (lf 41758355) (lf 41758355)) (node (lf 21723960603692) (lf 33871689786) (lf 21723960603692) (lf 21723960603692)) (node (lf 128735) (lf 16378081343530) (lf 128735) (lf 128735)) (lf 34560925375)) (node (node (lf 26147) (lf 23123220496) (lf 26147) (lf 26147)) (node (lf 8036082504795268) (lf 31999188028) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 117349) (lf 9023993147353156) (lf 117349) (lf 117349)) (lf 213273))) (node (node (node (lf 9808650761) (lf 209251) (lf 9808650761) (lf 9808650761)) (node (lf 97963) (lf 7895475986406424) (lf 97963) (lf 97963)) (node (lf 14918913551) (lf 24711819276) (lf 14918913551) (lf 14918913551)) (lf 17349179197612)) (node (node (lf 27824823943) (lf 42807320) (lf 27824823943) (lf 27824823943)) (node (lf 8739122713) (lf 27424495656) (lf 8739122713) (lf 8739122713)) (node (lf 114393) (lf 13078728570916) (lf 114393) (lf 114393)) (lf 33484559065)) (node (node (lf 29173822101) (lf 15421668114516) (lf 29173822101) (lf 29173822101)) (node (lf 50691771) (lf 34141699136) (lf 50691771) (lf 50691771)) (node (lf 66437853) (lf 8175854943239218) (lf 66437853) (lf 66437853)) (lf 17345856065)) (node (node (lf 10351222039006754) (lf 8738937776406544) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 14114132551) (lf 8313700577454088) (lf 14114132551) (lf 14114132551)) (lf 64342725) (lf 204071)))) (node (node (node (node (lf 75397) (lf 200005) (lf 75397) (lf 75397)) (node (lf 14107824649) (lf 7188490004479000) (lf 14107824649) (lf 14107824649)) (node (lf 31327621769) (lf 13074970474504) (lf 31327621769) (lf 31327621769)) (lf 16267907625)) (node (node (lf 27022144137) (lf 214393) (lf 27022144137) (lf 27022144137)) (node (lf 50682513) (lf 8948671500015646) (lf 50682513) (lf 50682513)) (node (lf 13040390673) (lf 8314800894396430) (lf 13040390673) (lf 13040390673)) (lf 13097123365570644)) (node (node (lf 13380115) (lf 13424769657896) (lf 13380115) (lf 13380115)) (node (lf 50688665) (lf 8741140557774892) (lf 50688665) (lf 50688665)) (node (lf 31769177) (lf 8174478943081510) (lf 31769177) (lf 31769177)) (lf 66975475)) (node (node (lf 112794) (lf 5569595485728784) (lf 112794) (lf 112794)) (node (lf 17071677) (lf 33341632596) (lf 17071677) (lf 17071677)) (node (lf 6345578553394901072) (lf 16793084132412) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 203659))) (node (node (node (lf 5511685) (lf 201041) (lf 5511685) (lf 5511685)) (node (lf 14376786475) (lf 7893139524179992) (lf 14376786475) (lf 14376786475)) (node (lf 54367883) (lf 16236883745804) (lf 54367883) (lf 54367883)) (lf 8741766846058664)) (node (node (lf 10346570253) (lf 217471) (lf 10346570253) (lf 10346570253)) (node (lf 64320179) (lf 7472302250819614) (lf 64320179) (lf 64320179)) (node (lf 15421267873936) (lf 6485626654315540) (lf 15421267873936) (lf 15421267873936)) (lf 31254071)) (node (node (lf 40184453) (lf 47793718) (lf 40184453) (lf 40184453)) (node (lf 33738815155) (lf 27428165686) (lf 33738815155) (lf 33738815155)) (node (lf 48733) (lf 8177090283216934) (lf 48733) (lf 48733)) (lf 34021432029)) (node (node (lf 17055257) (lf 21244165136) (lf 17055257) (lf 17055257)) (node (lf 100933) (lf 29973575716) (lf 100933) (lf 100933)) (node (lf 117443) (lf 17623358165052) (lf 117443) (lf 117443)) (lf 208141))) (node (node (node (lf 39654023) (lf 218459) (lf 39654023) (lf 39654023)) (node (lf 14641550861) (lf 25809682456) (lf 14641550861) (lf 14641550861)) (node (lf 31864494789) (lf 16240104983564) (lf 31864494789) (lf 31864494789)) (lf 16805841485)) (node (node (lf 38084235) (lf 13421544225816) (lf 38084235) (lf 38084235)) (node (lf 5588619561984091158) (lf 8881876168130590) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 8600134121530564) (lf 7330053738222628) (lf 8600134121530564) (lf 8600134121530564)) (lf 16271069753)) (node (node (lf 48049799) (lf 50366016) (lf 48049799) (lf 48049799)) (node (lf 97855) (lf 27430787136) (lf 97855) (lf 97855)) (node (lf 128715) (lf 8175853869497386) (lf 128715) (lf 128715)) (lf 9024755801373886)) (node (node (lf 91811) (lf 24465402896) (lf 91811) (lf 91811)) (node (lf 27038279) (lf 34418262076) (lf 27038279) (lf 27038279)) (node (lf 28625477) (lf 9023998516062316) (lf 28625477) (lf 28625477)) (lf 210207))) (node (node (node (lf 4758337232222555140) (lf 209257) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 85647) (lf 8740313239693336) (lf 85647) (lf 85647)) (node (lf 32132931215) (lf 25517651980) (lf 32132931215) (lf 32132931215)) (lf 122479)) (node (node (lf 74257) (lf 17343520503832) (lf 74257) (lf 74257)) (node (lf 16255315481) (lf 33330098216) (lf 16255315481) (lf 16255315481)) (node (lf 108231) (lf 16239836559396) (lf 108231) (lf 108231)) (lf 34559349433)) (node (node (lf 14868143221908) (lf 58769443) (lf 14868143221908) (lf 14868143221908)) (node (lf 25954184863) (lf 28506630216) (lf 25954184863) (lf 25954184863)) (node (lf 113365) (lf 13493731358776) (lf 113365) (lf 113365)) (lf 34560930529)) (node (node (lf 48059047) (lf 27418204176) (lf 48059047) (lf 48059047)) (node (lf 14112033289) (lf 6907425195051016) (lf 14112033289) (lf 14112033289)) (lf 29151847) (lf 199979)))) (node (node (node (node (lf 75399) (lf 209221) (lf 75399) (lf 75399)) (node (lf 44387977) (lf 8877339877325848) (lf 44387977) (lf 44387977)) (node (lf 8177095005538440) (lf 16236078462984) (lf 8177095005538440) (lf 8177095005538440)) (lf 12674634408824872)) (node (node (lf 7048439726935172) (lf 221561) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 15450533427) (lf 8738252460682270) (lf 15450533427) (lf 15450533427)) (node (lf 28105874065) (lf 13075775780878) (lf 28105874065) (lf 28105874065)) (lf 66448115)) (node (node (lf 76309) (lf 12804950881324) (lf 76309) (lf 76309)) (node (lf 65368729) (lf 33868019756) (lf 65368729) (lf 65368729)) (node (lf 31765017) (lf 8175028698899494) (lf 31765017) (lf 31765017)) (lf 65918651)) (node (node (lf 8140303) (lf 6554757911556112) (lf 8140303) (lf 8140303)) (node (lf 17070649) (lf 33881651296) (lf 17070649) (lf 17070649)) (node (lf 17622443342040) (lf 16244131530812) (lf 17622443342040) (lf 17622443342040)) (lf 218023))) (node (node (node (lf 18098693) (lf 214357) (lf 18098693) (lf 18098693)) (node (lf 5372024290913567754) (lf 7893826718952472) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14651005515) (lf 12254091692044) (lf 14651005515) (lf 14651005515)) (lf 29153899)) (node (node (lf 9434640309819914) (lf 13422884311056) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 48581269) (lf 26885001246) (lf 48581269) (lf 48581269)) (node (lf 108227) (lf 13488899520532) (lf 108227) (lf 108227)) (lf 65400551)) (node (node (lf 109205) (lf 13426116558906) (lf 109205) (lf 109205)) (node (lf 17205419664554) (lf 33333768246) (lf 17205419664554) (lf 17205419664554)) (node (lf 63059) (lf 8315766725174314) (lf 63059) (lf 63059)) (lf 17626208786652)) (node (node (lf 25461279) (lf 7259544870211600) (lf 25461279) (lf 25461279)) (node (lf 5839625836689654788) (lf 24717850680) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 118467) (lf 17624163474492) (lf 118467) (lf 118467)) (lf 206095))) (node (node (node (lf 43851399) (lf 215393) (lf 43851399) (lf 43851399)) (node (lf 14645746189) (lf 7472851201331224) (lf 14645746189) (lf 14645746189)) (node (lf 15146256012484) (lf 13079533868044) (lf 15146256012484) (lf 15146256012484)) (lf 34019333837)) (node (node (lf 27821153927) (lf 13425302336536) (lf 27821153927) (lf 27821153927)) (node (lf 25683650199) (lf 23129511976) (lf 25683650199) (lf 25683650199)) (node (lf 8600133718083732) (lf 9018903611069476) (lf 8600133718083732) (lf 8600133718083732)) (lf 6777925770117427256)) (node (node (lf 6564361) (lf 17480969944128) (lf 6564361) (lf 6564361)) (node (lf 8740695583) (lf 27699223616) (lf 8740695583) (lf 8740695583)) (node (lf 25475669) (lf 8319477576945706) (lf 25475669) (lf 25475669)) (lf 17347443297)) (node (node (lf 5263725831013024772) (lf 25002275856) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 52792967) (lf 13074970449928) (lf 52792967) (lf 52792967)) (lf 26511909) (lf 198949))) (node (node (node (lf 20573393543) (lf 207213) (lf 20573393543) (lf 20573393543)) (node (lf 122511) (lf 33325903896) (lf 122511) (lf 122511)) (node (lf 8389164252630158) (lf 31703726092) (lf 8389164252630158) (lf 8389164252630158)) (lf 66969319)) (node (node (lf 4464137) (lf 13426109218846) (lf 4464137) (lf 4464137)) (node (lf 16255308313) (lf 24472742956) (lf 16255308313) (lf 16255308313)) (node (lf 126687) (lf 7331428127767588) (lf 126687) (lf 126687)) (lf 9024343486083256)) (node (node (lf 15482395) (lf 17072546181216) (lf 15482395) (lf 15482395)) (node (lf 34276212383) (lf 27702369356) (lf 34276212383) (lf 34276212383)) (node (lf 49759) (lf 16379960391736) (lf 49759) (lf 49759)) (lf 34560406209)) (node (node (lf 48057991) (lf 30102568976) (lf 48057991) (lf 48057991)) (node (lf 5912387943877872648) (lf 8314937528044552) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 62771943) (lf 219437))))) (node (node (node (node (node (lf 5637) (lf 205113) (lf 5637) (lf 5637)) (node (lf 14103629349) (lf 34129116176) (lf 14103629349) (lf 14103629349)) (node (lf 31325523593) (lf 12250336224264) (lf 31325523593) (lf 31325523593)) (lf 62770887)) (node (node (lf 20573393541) (lf 209263) (lf 20573393541) (lf 20573393541)) (node (lf 98989) (lf 7892865451577374) (lf 98989) (lf 98989)) (node (lf 10892384785) (lf 17618526308364) (lf 10892384785) (lf 10892384785)) (lf 64349875)) (node (node (lf 21242381) (lf 42810398) (lf 21242381) (lf 21242381)) (node (lf 48590489) (lf 26888671276) (lf 48590489) (lf 48590489)) (node (lf 8670640303869078) (lf 8317827504185380) (lf 8670640303869078) (lf 8670640303869078)) (lf 32831035)) (node (node (lf 41760403) (lf 66143868) (lf 41760403) (lf 41760403)) (node (lf 34275686047) (lf 34144844876) (lf 34275686047) (lf 34275686047)) (node (lf 114383) (lf 8317830188539960) (lf 114383) (lf 114383)) (lf 17695062999232))) (node (node (node (lf 99987) (lf 211277) (lf 99987) (lf 99987)) (node (lf 44386953) (lf 7892864646271000) (lf 44386953) (lf 44386953)) (node (lf 20748875) (lf 9020686559381512) (lf 20748875) (lf 20748875)) (lf 33481411273)) (node (node (lf 11279883) (lf 213919) (lf 11279883) (lf 11279883)) (node (lf 48064147) (lf 7471889933956126) (lf 48064147) (lf 48064147)) (node (lf 28105347729) (lf 16374323247118) (lf 28105347729) (lf 28105347729)) (lf 65399509)) (node (node (lf 18977855382532) (lf 17065558470700) (lf 18977855382532) (lf 18977855382532)) (node (lf 8738943295639704) (lf 6768205708162102) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 59093705) (lf 14315952306214) (lf 59093705) (lf 59093705)) (lf 6849983639570143292)) (node (node (lf 25677346455) (lf 8736188997316624) (lf 25677346455) (lf 25677346455)) (node (lf 67470015) (lf 29966235656) (lf 67470015) (lf 67470015)) (node (lf 54887) (lf 16245742149692) (lf 54887) (lf 54887)) (lf 201993))) (node (node (node (lf 43330181) (lf 213335) (lf 43330181) (lf 43330181)) (node (lf 8245948021818506) (lf 7471889128649752) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14651005453) (lf 14315683858444) (lf 14651005453) (lf 14651005453)) (lf 62248651)) (node (node (lf 9501844199707654) (lf 13770105589776) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 32797451428) (lf 8950870523287582) (lf 32797451428) (lf 32797451428)) (node (lf 12504566293) (lf 5992772710976548) (lf 12504566293) (lf 12504566293)) (lf 66973367)) (node (node (lf 41759383) (lf 51213370) (lf 41759383) (lf 41759383)) (node (lf 16794286651) (lf 28502960186) (lf 16794286651) (lf 16794286651)) (node (lf 113355) (lf 14316489177130) (lf 113355) (lf 113355)) (lf 6886012574028586078)) (node (node (lf 18979) (lf 6556132301101072) (lf 18979) (lf 18979)) (node (lf 27567426181) (lf 31703737916) (lf 27567426181) (lf 27567426181)) (node (lf 124611) (lf 8600956045414468) (lf 124611) (lf 124611)) (lf 206101))) (node (node (node (lf 70153) (lf 200035) (lf 70153) (lf 70153)) (node (lf 62216869) (lf 27420301336) (lf 62216869) (lf 62216869)) (node (lf 106063) (lf 16378081334284) (lf 106063) (lf 106063)) (lf 31869737645)) (node (node (lf 27824823947) (lf 15415080173592) (lf 27824823947) (lf 27824823947)) (node (lf 8668024526163094) (lf 25813876776) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 36375) (lf 6697697108586532) (lf 36375) (lf 36375)) (lf 33485083321)) (node (node (lf 20574972553) (lf 17344739735628) (lf 20574972553) (lf 20574972553)) (node (lf 17062196767) (lf 8881880731533376) (lf 17062196767) (lf 17062196767)) (node (lf 32815693) (lf 16241715607602) (lf 32815693) (lf 32815693)) (lf 17346916961)) (node (node (lf 60117669) (lf 7472300371771408) (lf 60117669) (lf 60117669)) (node (lf 102985) (lf 6694807132445704) (lf 102985) (lf 102985)) (lf 64346853) (lf 197927)))) (node (node (node (node (lf 4650039322884967428) (lf 205117) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7661177353) (lf 6555171302161432) (lf 7661177353) (lf 7661177353)) (node (lf 31325522569) (lf 6908799584595976) (lf 31325522569) (lf 31325522569)) (lf 8671741968485542)) (node (node (lf 22722978441) (lf 203659) (lf 22722978441) (lf 22722978441)) (node (lf 98961) (lf 6556134180149278) (lf 98961) (lf 98961)) (node (lf 13040392777) (lf 16248963387404) (lf 13040392777) (lf 13040392777)) (lf 16271074901)) (node (node (lf 54862479) (lf 17343522076702) (lf 54862479) (lf 54862479)) (node (lf 24878338713) (lf 8739903607184428) (lf 24878338713) (lf 24878338713)) (node (lf 31765077) (lf 11704606938150) (lf 31765077) (lf 31765077)) (lf 66451187)) (node (node (lf 78996) (lf 17350645315704) (lf 78996) (lf 78996)) (node (lf 66944671) (lf 33876932686) (lf 66944671) (lf 66944671)) (node (lf 33866333) (lf 14319173532732) (lf 33866333) (lf 33866333)) (lf 199555))) (node (node (node (lf 5509637) (lf 210255) (lf 5509637) (lf 5509637)) (node (lf 61174441) (lf 7048714587756568) (lf 61174441) (lf 61174441)) (node (lf 61709003) (lf 11701380979724) (lf 61709003) (lf 61709003)) (lf 17073763371208)) (node (node (lf 53302923) (lf 211867) (lf 53302923) (lf 53302923)) (node (lf 8527424342803602) (lf 7050089782607902) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 14390073069712) (lf 8601223675566094) (lf 14390073069712) (lf 14390073069712)) (lf 8883537143515348)) (node (node (lf 40184453) (lf 14044993460278) (lf 40184453) (lf 40184453)) (node (lf 8202774059) (lf 25817546806) (lf 8202774059) (lf 8202774059)) (node (lf 56988313) (lf 16789862905894) (lf 56988313) (lf 56988313)) (lf 34560407277)) (node (node (lf 15281266961550) (lf 6555170228419600) (lf 15281266961550) (lf 15281266961550)) (node (lf 101059) (lf 28357195790) (lf 101059) (lf 101059)) (node (lf 118501) (lf 16248963387452) (lf 118501) (lf 118501)) (lf 199949))) (node (node (node (lf 10228231) (lf 210267) (lf 10228231) (lf 10228231)) (node (lf 14641550885) (lf 7190826466705432) (lf 14641550885) (lf 14641550885)) (node (lf 5984586550283110412) (lf 17614231324684) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 61707947)) (node (node (lf 9505144613903878) (lf 51191824) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 7664854567) (lf 8740314044999710) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523092) (lf 6485628801799204) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17345867381)) (node (node (lf 48049811) (lf 15419385626688) (lf 48049811) (lf 48049811)) (node (lf 11126791401141292) (lf 34140126266) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 114331) (lf 16790399776810) (lf 114331) (lf 114331)) (lf 9024756340350174)) (node (node (lf 84643) (lf 8737563386861584) (lf 84643) (lf 84643)) (node (lf 8036632260609156) (lf 32002333756) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28627557) (lf 8319482677219408) (lf 28627557) (lf 28627557)) (lf 217369))) (node (node (node (lf 9808654857) (lf 199017) (lf 9808654857) (lf 9808654857)) (node (lf 87695) (lf 27688737816) (lf 87695) (lf 87695)) (node (lf 6020685853485732934) (lf 13081412923404) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 16317982808236)) (node (node (lf 54337159) (lf 39880216) (lf 54337159) (lf 54337159)) (node (lf 16257413687) (lf 8739765631359016) (lf 16257413687) (lf 16257413687)) (node (lf 111303) (lf 13491047004196) (lf 111303) (lf 111303)) (lf 33484559033)) (node (node (lf 29173822089) (lf 55658068) (lf 29173822089) (lf 29173822089)) (node (lf 25954186911) (lf 27432884296) (lf 25954186911) (lf 25954186911)) (node (lf 115421) (lf 8316592432643122) (lf 115421) (lf 115421)) (lf 34560932601)) (node (node (lf 10351220159693830) (lf 8879675265810448) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 14112034313) (lf 5992631513925640) (lf 14112034313) (lf 14112034313)) (lf 64342693) (lf 207143)))) (node (node (node (node (lf 83589) (lf 202053) (lf 83589) (lf 83589)) (node (lf 44388005) (lf 7469964983286808) (lf 44388005) (lf 44388005)) (node (lf 31329718921) (lf 13487288907784) (lf 31329718921) (lf 31329718921)) (lf 12674634408839208)) (node (node (lf 5921439234722948) (lf 215971) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 50680465) (lf 6556821374921758) (lf 50680465) (lf 50680465)) (node (lf 11827525788405776) (lf 11426507803662) (lf 11827525788405776) (lf 11827525788405776)) (lf 13097123769010260)) (node (node (lf 40708755) (lf 15419379335208) (lf 40708755) (lf 40708755)) (node (lf 65372857) (lf 8881878047178796) (lf 65372857) (lf 65372857)) (node (lf 25473561) (lf 8315216432485414) (lf 25473561) (lf 25473561)) (lf 66975467)) (node (node (lf 57750676) (lf 5921439209238544) (lf 57750676) (lf 57750676)) (node (lf 17071673) (lf 33878505556) (lf 17071673) (lf 17071673)) (node (lf 34553049809) (lf 17617720998972) (lf 34553049809) (lf 34553049809)) (lf 206083))) (node (node (node (lf 9705989) (lf 203089) (lf 9705989) (lf 9705989)) (node (lf 10488934528992266) (lf 23125317656) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 8247326714725514) (lf 19879962636) (lf 8247326714725514) (lf 8247326714725514)) (lf 17073763356840)) (node (node (lf 9432437527680004) (lf 219519) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 47008405) (lf 7894514719031326) (lf 47008405) (lf 47008405)) (node (lf 43603) (lf 11702191019028) (lf 43603) (lf 43603)) (lf 33353271)) (node (node (lf 55915157) (lf 51211318) (lf 55915157) (lf 55915157)) (node (lf 33738815147) (lf 27696602166) (lf 33738815147) (lf 33738815147)) (node (lf 47691) (lf 8317827772620838) (lf 47691) (lf 47691)) (lf 9024618900871388)) (node (node (lf 25443865) (lf 8736601314180112) (lf 25443865) (lf 25443865)) (node (lf 11428729413) (lf 16247770109988) (lf 11428729413) (lf 11428729413)) (node (lf 117411) (lf 16386939738172) (lf 117411) (lf 117411)) (lf 197903))) (node (node (node (lf 43848327) (lf 207763) (lf 43848327) (lf 43848327)) (node (lf 8199096845) (lf 8738938850148376) (lf 8199096845) (lf 8199096845)) (node (lf 31867642573) (lf 12254897001484) (lf 31867642573) (lf 31867642573)) (lf 16805829165)) (node (node (lf 27821153931) (lf 13422886408216) (lf 27821153931) (lf 27821153931)) (node (lf 5588619561984085014) (lf 33327476766) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 7755433910044820) (lf 8174478674646052) (lf 7755433910044820) (lf 7755433910044820)) (lf 17345860153)) (node (node (lf 6414433838244998) (lf 51216448) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8740697655) (lf 8739768852584512) (lf 8740697655) (lf 8740697655)) (node (lf 104091) (lf 8316591358901290) (lf 104091) (lf 104091)) (lf 8989227831901374)) (node (node (lf 84517) (lf 8738250581634064) (lf 84517) (lf 84517)) (node (lf 19172871) (lf 11288257239048) (lf 19172871) (lf 19172871)) (lf 28625445) (lf 215327))) (node (node (node (lf 4758337233296296964) (lf 199021) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 122535) (lf 8951419473799192) (lf 122535) (lf 122535)) (node (lf 8389164252632262) (lf 26324531212) (lf 8389164252632262) (lf 8389164252632262)) (lf 25168269071462)) (node (node (lf 2285640201) (lf 17480959458328) (lf 2285640201) (lf 2285640201)) (node (lf 8739115545) (lf 33866971176) (lf 8739115545) (lf 8739115545)) (node (lf 126675) (lf 16377276037156) (lf 126675) (lf 126675)) (lf 33481405113)) (node (node (lf 14868143221896) (lf 58803808) (lf 14868143221896) (lf 14868143221896)) (node (lf 34276212407) (lf 30117249096) (lf 34276212407) (lf 34276212407)) (node (lf 66435789) (lf 14318368225336) (lf 66435789) (lf 66435789)) (lf 34560930497)) (node (node (lf 44387975) (lf 8950868644239376) (lf 44387975) (lf 44387975)) (node (lf 14114132489) (lf 8314800089090056) (lf 14114132489) (lf 14114132489)) (lf 27577895) (lf 203051)))) (node (node (node (node (lf 83591) (lf 211273) (lf 83591) (lf 83591)) (node (lf 61166247) (lf 6766964731039768) (lf 61166247) (lf 61166247)) (node (lf 8177644761352328) (lf 16373517940744) (lf 8177644761352328) (lf 8177644761352328)) (lf 12674634408300584)) (node (node (lf 7048439728771718) (lf 199555) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 10774259678340642) (lf 8949358694788126) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 30253883081) (lf 13488094214158) (lf 30253883081) (lf 30253883081)) (lf 34022484709)) (node (node (lf 11415071251) (lf 13425307579436) (lf 11415071251) (lf 11415071251)) (node (lf 25952604825) (lf 34136456236) (lf 25952604825) (lf 25952604825)) (node (lf 59093717) (lf 12666679619622) (lf 59093717) (lf 59093717)) (lf 8954181570909370)) (node (node (lf 8138255) (lf 6765864145661968) (lf 8138255) (lf 8138255)) (node (lf 17331157561) (lf 34150087776) (lf 17331157561) (lf 17331157561)) (node (lf 17622443342032) (lf 16381571008572) (lf 17622443342032) (lf 17622443342032)) (lf 220075))) (node (node (node (lf 18106885) (lf 217429) (lf 18106885) (lf 18106885)) (node (lf 10492234942923786) (lf 24467500056) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 14649955909) (lf 12666410125324) (lf 14649955909) (lf 14649955909)) (lf 28628523)) (node (node (lf 9434640309031940) (lf 13425300239376) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 64320165) (lf 8739489411272734) (lf 64320165) (lf 64320165)) (node (lf 124627) (lf 14313536387092) (lf 124627) (lf 124627)) (lf 65400503)) (node (node (lf 77335) (lf 13770116599866) (lf 77335) (lf 77335)) (node (lf 17205419664538) (lf 33870641206) (lf 17205419664538) (lf 17205419664538)) (node (lf 63051) (lf 12667216490538) (lf 63051) (lf 63051)) (lf 17419646130396)) (node (node (lf 17052177) (lf 7892863572529168) (lf 17052177) (lf 17052177)) (node (lf 5840188786643076100) (lf 16242520925752) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118435) (lf 17624968783932) (lf 118435) (lf 118435)) (lf 208143))) (node (node (node (lf 52240007) (lf 217441) (lf 52240007) (lf 52240007)) (node (lf 10562741395015692) (lf 26883428376) (lf 10562741395015692) (lf 10562741395015692)) (node (lf 16245767640260) (lf 13491852301324) (lf 16245767640260) (lf 16245767640260)) (lf 34019333805)) (node (node (lf 41755279) (lf 13426107645976) (lf 41755279) (lf 41755279)) (node (lf 33201942195) (lf 24471694376) (lf 33201942195) (lf 33201942195)) (node (lf 48729) (lf 12254094320676) (lf 48729) (lf 48729)) (lf 6777679273082794040)) (node (node (lf 14955029) (lf 52528712) (lf 14955029) (lf 14955029)) (node (lf 17062723127) (lf 28504533056) (lf 17062723127) (lf 17062723127)) (node (lf 25475661) (lf 9023439901874218) (lf 25475661) (lf 25475661)) (lf 17347443265)) (node (node (lf 10280713976038404) (lf 8949631693648912) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 60661447) (lf 13487288883208) (lf 60661447) (lf 60661447)) (lf 62247653) (lf 202021))) (node (node (node (lf 27015844487) (lf 197999) (lf 27015844487) (lf 27015844487)) (node (lf 62740111) (lf 33862776856) (lf 62740111) (lf 62740111)) (node (lf 8389164117101710) (lf 31972685836) (lf 8389164117101710) (lf 8389164117101710)) (lf 62770895)) (node (node (lf 10876100105) (lf 13770109259806) (lf 10876100105) (lf 10876100105)) (node (lf 10981929802813464) (lf 8738254339730476) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 114327) (lf 8175853064191012) (lf 114327) (lf 114327)) (lf 8777846451450040)) (node (node (lf 81563) (lf 17347424090208) (lf 81563) (lf 81563)) (node (lf 25684700831) (lf 28507678796) (lf 25684700831) (lf 25684700831)) (node (lf 48719) (lf 17616915691576) (lf 48719) (lf 48719)) (lf 34560393921)) (node (node (lf 8104935117636742) (lf 8741136799678480) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5912387943877871624) (lf 6485625043702792) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 64869095) (lf 197939))))) (node (node (node (node (node (lf 9733) (lf 210235) (lf 9733) (lf 9733)) (node (lf 7661178377) (lf 8953892301238288) (lf 7661178377) (lf 7661178377)) (node (lf 31327621829) (lf 6697281033626632) (lf 31327621829) (lf 31327621829)) (lf 62770855)) (node (node (lf 27015844485) (lf 218023) (lf 27015844485) (lf 27015844485)) (node (lf 88721) (lf 22590017566) (lf 88721) (lf 88721)) (node (lf 13040393801) (lf 15970863194124) (lf 13040393801) (lf 13040393801)) (lf 8813030826419378)) (node (node (lf 21242377) (lf 51199006) (lf 21242377) (lf 21242377)) (node (lf 65368759) (lf 27425544236) (lf 65368759) (lf 65368759)) (node (lf 111193) (lf 8319476771639332) (lf 111193) (lf 111193)) (lf 33355323)) (node (node (lf 41760395) (lf 66160252) (lf 41760395) (lf 41760395)) (node (lf 50163359) (lf 28508203086) (lf 50163359) (lf 50163359)) (node (lf 130783) (lf 9023441780922424) (lf 130783) (lf 130783)) (lf 17695061950656))) (node (node (node (lf 6836920372497540) (lf 212301) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 61166245) (lf 22588444696) (lf 61166245) (lf 61166245)) (node (lf 28088907) (lf 8177086256685064) (lf 28088907) (lf 28088907)) (lf 33481411241)) (node (node (lf 40705675) (lf 215421) (lf 40705675) (lf 40705675)) (node (lf 63794867) (lf 7894102402167838) (lf 63794867) (lf 63794867)) (node (lf 30253882001) (lf 16786641680398) (lf 30253882001) (lf 30253882001)) (lf 66448101)) (node (node (lf 18977856170500) (lf 17068647837740) (lf 18977856170500) (lf 18977856170500)) (node (lf 95803) (lf 25012237366) (lf 95803) (lf 95803)) (node (lf 65389273) (lf 15965226039334) (lf 65389273) (lf 65389273)) (lf 6849983639570135100)) (node (node (lf 15277104901262) (lf 8876926486720528) (lf 15277104901262) (lf 15277104901262)) (node (lf 67470009) (lf 29973563404) (lf 67470009) (lf 67470009)) (node (lf 58983) (lf 16383181627452) (lf 58983) (lf 58983)) (lf 206089))) (node (node (node (lf 51718789) (lf 214359) (lf 51718789) (lf 51718789)) (node (lf 88621) (lf 7894101596861464) (lf 88621) (lf 88621)) (node (lf 14649952781) (lf 15964957591564) (lf 14649952781) (lf 14649952781)) (lf 62248619)) (node (node (lf 4866634042318787590) (lf 14044983498768) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 32797451412) (lf 7895476791712798) (lf 32797451412) (lf 32797451412)) (node (lf 15725791765) (lf 11429460593700) (lf 15725791765) (lf 15725791765)) (lf 64868023)) (node (node (lf 40185479) (lf 17343529416762) (lf 40185479) (lf 40185479)) (node (lf 16793237037) (lf 30113579066) (lf 16793237037) (lf 16793237037)) (node (lf 128733) (lf 15965762910250) (lf 128733) (lf 128733)) (lf 6886012574028577854)) (node (node (lf 20003) (lf 7048713514014736) (lf 20003) (lf 20003)) (node (lf 8036632798268098) (lf 31730751548) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 100003) (lf 9023168513626180) (lf 100003) (lf 100003)) (lf 208149))) (node (node (node (lf 5509489161) (lf 202083) (lf 5509489161) (lf 5509489161)) (node (lf 31720821924) (lf 8739763483875352) (lf 31720821924) (lf 31720821924)) (node (lf 14919441935) (lf 17615036634124) (lf 14919441935) (lf 14919441935)) (lf 34019318445)) (node (node (lf 54337163) (lf 15419375140888) (lf 54337163) (lf 54337163)) (node (lf 8668436978551958) (lf 8950047231737896) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6165082517612825622) (lf 8316178236731428) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34559355625)) (node (node (lf 24870465161) (lf 15420854419534) (lf 24870465161) (lf 24870465161)) (node (lf 17062194719) (lf 33336389696) (lf 17062194719) (lf 17062194719)) (node (lf 59095765) (lf 17616110385202) (lf 59095765) (lf 59095765)) (lf 17346916929)) (node (node (lf 8033879178167428) (lf 7894512839983120) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 14112034373) (lf 5991532002289672) (lf 14112034373) (lf 14112034373)) (lf 62245573) (lf 200999)))) (node (node (node (node (lf 69253) (lf 209815) (lf 69253) (lf 69253)) (node (lf 14107824677) (lf 6766277536267288) (lf 14107824677) (lf 14107824677)) (node (lf 31329723081) (lf 8175436989231112) (lf 31329723081) (lf 31329723081)) (lf 119401)) (node (node (lf 27017945737) (lf 211321) (lf 27017945737) (lf 27017945737)) (node (lf 50682537) (lf 23126890526) (lf 50682537) (lf 50682537)) (node (lf 10891858449) (lf 17623895037964) (lf 10891858449) (lf 10891858449)) (lf 16808995413)) (node (node (lf 54862473) (lf 17480961031198) (lf 54862473) (lf 54862473)) (node (lf 33468804761) (lf 28499290156) (lf 33468804761) (lf 33468804761)) (node (lf 23374361) (lf 6696735304340518) (lf 23374361) (lf 23374361)) (lf 66451179)) (node (node (lf 57750676) (lf 17488084270200) (lf 57750676) (lf 57750676)) (node (lf 8950050334534814) (lf 34145369166) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 33866329) (lf 15968447265852) (lf 33866329) (lf 33866329)) (lf 199939))) (node (node (node (lf 9703941) (lf 213327) (lf 9703941) (lf 9703941)) (node (lf 61166217) (lf 7189452077160472) (lf 61166217) (lf 61166217)) (node (lf 53843595) (lf 19074653196) (lf 53843595) (lf 53843595)) (lf 17073763371176)) (node (node (lf 13904191757451) (lf 213375) (lf 13904191757451) (lf 13904191757451)) (node (lf 48588453) (lf 7190827272011806) (lf 48588453) (lf 48588453)) (node (lf 15421268400272) (lf 5992633124538388) (lf 15421268400272) (lf 15421268400272)) (lf 33354359)) (node (node (lf 78485) (lf 14594749278262) (lf 78485) (lf 78485)) (node (lf 8471209515) (lf 8950049110786102) (lf 8471209515) (lf 8471209515)) (node (lf 65385113) (lf 17614499772454) (lf 65385113) (lf 65385113)) (lf 34560404205)) (node (node (lf 7824008685366414) (lf 6766276462525456) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 102083) (lf 29967808526) (lf 102083) (lf 102083)) (node (lf 120549) (lf 16386402865212) (lf 120549) (lf 120549)) (lf 203021))) (node (node (node (lf 10231303) (lf 212315) (lf 10231303) (lf 10231303)) (node (lf 8199099917) (lf 7261195211407384) (lf 8199099917) (lf 8199099917)) (node (lf 31864494795) (lf 11704602217484) (lf 31864494795) (lf 31864494795)) (lf 121453)) (node (node (lf 9505144613639174) (lf 17068640497680) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 8470687271) (lf 8951420279105566) (lf 8470687271) (lf 8470687271)) (node (lf 6128982939130169364) (lf 11704338502692) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 17345866345)) (node (node (lf 41758343) (lf 50364451) (lf 41758343) (lf 41758343)) (node (lf 21732014455354) (lf 26893914176) (lf 21732014455354) (lf 21732014455354)) (node (lf 128723) (lf 17615036643370) (lf 128723) (lf 128723)) (lf 9024756340341950)) (node (node (lf 85667) (lf 6767925729979408) (lf 85667) (lf 85667)) (node (lf 8036632797480068) (lf 34393335356) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576901) (lf 9023445002147920) (lf 27576901) (lf 27576901)) (lf 218393))) (node (node (node (lf 4757210232804084740) (lf 202089) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 122539) (lf 7895888303269912) (lf 122539) (lf 122539)) (node (lf 6020121941324106766) (lf 16242520911884) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 17349179185324)) (node (node (lf 54345359) (lf 51195928) (lf 54345359) (lf 54345359)) (node (lf 7664849433) (lf 28498241576) (lf 7664849433) (lf 7664849433)) (node (lf 126681) (lf 14315683870756) (lf 126681) (lf 126681)) (lf 33484550841)) (node (node (lf 12664958429320) (lf 55674452) (lf 12664958429320) (lf 12664958429320)) (node (lf 34276212411) (lf 27701320776) (lf 34276212411) (lf 34276212411)) (node (lf 58043085) (lf 8177091893829682) (lf 58043085) (lf 58043085)) (lf 34560932577)) (node (node (lf 5299825683971458054) (lf 8950044010512400) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14114132549) (lf 11288263542792) (lf 14114132549) (lf 14114132549)) (lf 60132005) (lf 208167)))) (node (node (node (node (lf 99973) (lf 204101) (lf 99973) (lf 99973)) (node (lf 22726658697) (lf 7892177451498520) (lf 22726658697) (lf 22726658697)) (node (lf 8177645701663940) (lf 14311925774344) (lf 8177645701663940) (lf 8177645701663940)) (lf 12673603213496360)) (node (node (lf 7047339141565572) (lf 217465) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 25814978704) (lf 6767927609027614) (lf 25814978704) (lf 25814978704)) (node (lf 28105874121) (lf 11701385712654) (lf 28105874121) (lf 28105874121)) (lf 34022484723)) (node (node (lf 47000211) (lf 44123688) (lf 47000211) (lf 47000211)) (node (lf 48583321) (lf 8952246791880748) (lf 48583321) (lf 48583321)) (node (lf 31765065) (lf 6486178826052646) (lf 31765065) (lf 31765065)) (lf 66975419)) (node (node (lf 112788) (lf 6062176698642448) (lf 112788) (lf 112788)) (node (lf 17331158585) (lf 34146942036) (lf 17331158585) (lf 17331158585)) (node (lf 9022690991124688) (lf 14319978842172) (lf 9022690991124688) (lf 9022690991124688)) (lf 207763))) (node (node (node (lf 18094597) (lf 211285) (lf 18094597) (lf 18094597)) (node (lf 10492234943190562) (lf 8737564460603416) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 105037) (lf 11429454825484) (lf 105037) (lf 105037)) (lf 17073762832552)) (node (node (lf 9434636550935556) (lf 13420736819216) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 64317093) (lf 25811255326) (lf 64317093) (lf 64317093)) (node (lf 58963) (lf 12664263700500) (lf 58963) (lf 58963)) (lf 65400563)) (node (node (lf 76421) (lf 17066900647990) (lf 76421) (lf 76421)) (node (lf 25145726619) (lf 28501911606) (lf 25145726619) (lf 25145726619)) (node (lf 63069) (lf 12254899627050) (lf 63069) (lf 63069)) (lf 17626208790764)) (node (node (lf 17055249) (lf 8877338803584016) (lf 17055249) (lf 17055249)) (node (lf 13576213061) (lf 29974100006) (lf 13576213061) (lf 13576213061)) (node (lf 120551) (lf 16799258171452) (lf 120551) (lf 120551)) (lf 200975))) (node (node (node (lf 52236935) (lf 211297) (lf 52236935) (lf 52236935)) (node (lf 14645746213) (lf 8879676339552280) (lf 14645746213) (lf 14645746213)) (node (lf 31867640517) (lf 12667215434764) (lf 31867640517) (lf 31867640517)) (lf 12815647313021004)) (node (node (lf 21378702983) (lf 11841667356696) (lf 21378702983) (lf 21378702983)) (node (lf 24878343847) (lf 33864349726) (lf 24878343847) (lf 24878343847)) (node (lf 8600134121530516) (lf 8315216164049956) (lf 8600134121530516) (lf 8600134121530516)) (lf 6777925770117435480)) (node (node (lf 78361) (lf 17068653080640) (lf 78361) (lf 78361)) (node (lf 8740697631) (lf 8950875086690368) (lf 8740697631) (lf 8740697631)) (node (lf 128667) (lf 7331841249937450) (lf 128667) (lf 128667)) (lf 131713)) (node (node (lf 13567808037) (lf 6768200607888400) (lf 13567808037) (lf 13567808037)) (node (lf 54366919) (lf 11700575672328) (lf 54366919) (lf 54366919)) (lf 30722629) (lf 217375))) (node (node (node (lf 4758337233298133510) (lf 200045) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 97935) (lf 30104666136) (lf 97935) (lf 97935)) (node (lf 7825252091006094) (lf 27938289676) (lf 7825252091006094) (lf 7825252091006094)) (lf 25166254492750)) (node (node (lf 4464141) (lf 13425303909406) (lf 4464141) (lf 4464141)) (node (lf 16257413673) (lf 34135407656) (lf 16257413673) (lf 16257413673)) (node (lf 108183) (lf 16789594470436) (lf 108183) (lf 108183)) (lf 9024343486091480)) (node (node (lf 14868143220872) (lf 58769475) (lf 14868143220872) (lf 14868143220872)) (node (lf 50691743) (lf 33338486856) (lf 50691743) (lf 50691743)) (node (lf 113357) (lf 15967641958456) (lf 113357) (lf 113357)) (lf 34560918209)) (node (node (lf 24606232199) (lf 27686640656) (lf 24606232199) (lf 24606232199)) (node (lf 5912387943877872708) (lf 6274243931687944) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 29150791) (lf 207147)))) (node (node (node (node (lf 99975) (lf 213321) (lf 99975) (lf 99975)) (node (lf 31321313959) (lf 7048439709847576) (lf 31321313959) (lf 31321313959)) (node (lf 8177645701663880) (lf 16785836374024) (lf 8177645701663880) (lf 8177645701663880)) (lf 33481412297)) (node (node (lf 7048439728771716) (lf 201607) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 10774259140674578) (lf 6768202486936606) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 28105872017) (lf 14312731080718) (lf 28105872017) (lf 28105872017)) (lf 34022484693)) (node (node (lf 11415071237) (lf 15419380383788) (lf 11415071237) (lf 11415071237)) (node (lf 33470902953) (lf 8883527314632748) (lf 33470902953) (lf 33470902953)) (node (lf 56994505) (lf 8316178505166886) (lf 56994505) (lf 56994505)) (lf 129661)) (node (node (lf 16530967) (lf 7188076613873680) (lf 16530967) (lf 16530967)) (node (lf 33849917) (lf 33887942776) (lf 33849917) (lf 33849917)) (node (lf 17622443339984) (lf 16793889441852) (lf 17622443339984) (lf 17622443339984)) (lf 222127))) (node (node (node (lf 39129733) (lf 218453) (lf 39129733) (lf 39129733)) (node (lf 49109675) (lf 6768201681630232) (lf 49109675) (lf 49109675)) (node (lf 14649955853) (lf 22027454476) (lf 14649955853) (lf 14649955853)) (lf 29152811)) (node (node (lf 9434640309819908) (lf 13213483681296) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 64320149) (lf 8950595645378590) (lf 64320149) (lf 64320149)) (node (lf 108179) (lf 15962810120212) (lf 108179) (lf 108179)) (lf 66973427)) (node (node (lf 8139287) (lf 14594750326842) (lf 8139287) (lf 8139287)) (node (lf 17205419660442) (lf 34139077686) (lf 17205419660442) (lf 17205419660442)) (node (lf 6237280849675981850) (lf 8316179042037802) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 17626207213788)) (node (node (lf 25440785) (lf 22586347536) (lf 25440785) (lf 25440785)) (node (lf 5840189336398889988) (lf 25523158076) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124651) (lf 8176268870715454) (lf 124651) (lf 124651)) (lf 198933))) (node (node (node (lf 43855495) (lf 218465) (lf 43855495) (lf 43855495)) (node (lf 45438629) (lf 8739488605966360) (lf 45438629) (lf 45438629)) (node (lf 16247379040970) (lf 14316489167884) (lf 16247379040970) (lf 16247379040970)) (lf 31871310509)) (node (node (lf 27824824975) (lf 13770107686936) (lf 27824824975) (lf 27824824975)) (node (lf 6697699689188502) (lf 6768203829113896) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 61017) (lf 6697284791723044) (lf 61017) (lf 61017)) (lf 6777925770114281528)) (node (node (lf 7656974857) (lf 14595960645708) (lf 7656974857) (lf 7656974857)) (node (lf 17062723103) (lf 8740318608402496) (lf 17062723103) (lf 17062723103)) (node (lf 32817757) (lf 13492926052402) (lf 32817757) (lf 32817757)) (lf 17347441249)) (node (node (lf 10280714512909316) (lf 7050087903559696) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 54365831) (lf 14311925749768) (lf 54365831) (lf 54365831)) (lf 64344805) (lf 204069))) (node (node (node (lf 22722974343) (lf 201071) (lf 22722974343) (lf 22722974343)) (node (lf 62738063) (lf 34131213336) (lf 62738063) (lf 62738063)) (node (lf 107089) (lf 34393323532) (lf 107089) (lf 107089)) (lf 66969295)) (node (node (lf 21242383) (lf 14044987168798) (lf 21242383) (lf 21242383)) (node (lf 10985778093510680) (lf 7894104281216044) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 126663) (lf 8316590553594916) (lf 126663) (lf 126663)) (lf 9024343482937528)) (node (node (lf 79507) (lf 17484863044704) (lf 79507) (lf 79507)) (node (lf 34275686071) (lf 30118297676) (lf 34275686071) (lf 34275686071)) (node (lf 65119) (lf 8176268065409080) (lf 65119) (lf 65119)) (lf 34559345345)) (node (node (lf 86569) (lf 8881874289082384) (lf 86569) (lf 86569)) (node (lf 31325523653) (lf 11700580406280) (lf 31325523653) (lf 31325523653)) (lf 61198023) (lf 199987))))) (node (node (node (node (node (lf 5639) (lf 198973) (lf 5639) (lf 5639)) (node (lf 14107824679) (lf 5921852599843864) (lf 14107824679) (lf 14107824679)) (node (lf 28104297097) (lf 8175024672367624) (lf 28104297097) (lf 28104297097)) (lf 64868007)) (node (node (lf 27017941637) (lf 205173) (lf 27017941637) (lf 27017941637)) (node (lf 98985) (lf 8948396622106654) (lf 98985) (lf 98985)) (node (lf 10892382737) (lf 16245742149644) (lf 10892382737) (lf 10892382737)) (lf 125557)) (node (node (lf 38084233) (lf 17068644167710) (lf 38084233) (lf 38084233)) (node (lf 25952611993) (lf 8739766168229932) (lf 25952611993) (lf 25952611993)) (node (lf 25473621) (lf 9023439096567844) (lf 25473621) (lf 25473621)) (lf 32302651)) (node (node (lf 49102491) (lf 66668158) (lf 49102491) (lf 49102491)) (node (lf 66944695) (lf 30118821966) (lf 66944695) (lf 66944695)) (node (lf 114335) (lf 9023991536740408) (lf 114335) (lf 114335)) (lf 17694793515200))) (node (node (node (lf 68101) (lf 216397) (lf 68101) (lf 68101)) (node (lf 31317117577) (lf 6415395885439000) (lf 31317117577) (lf 31317117577)) (node (lf 20223499) (lf 9023985094289416) (lf 20223499) (lf 20223499)) (lf 31332864681)) (node (node (lf 44899979) (lf 219517) (lf 44899979) (lf 44899979)) (node (lf 49112723) (lf 25005945886) (lf 49112723) (lf 49112723)) (node (lf 30253879953) (lf 17611278546958) (lf 30253879953) (lf 30253879953)) (lf 66448085)) (node (node (lf 40184467) (lf 12806293058614) (lf 40184467) (lf 40184467)) (node (lf 8471737907) (lf 8949636793922614) (lf 8471737907) (lf 8471737907)) (node (lf 59093657) (lf 16240104994854) (lf 59093657) (lf 59093657)) (lf 6849983639568037948)) (node (node (lf 15281266963606) (lf 5921851526102032) (lf 15281266963606) (lf 15281266963606)) (node (lf 34410429624) (lf 58488844) (lf 34410429624) (lf 34410429624)) (node (lf 58987) (lf 16795500060732) (lf 58987) (lf 58987)) (lf 208137))) (node (node (node (lf 51726981) (lf 217431) (lf 51726981) (lf 51726981)) (node (lf 8199099941) (lf 25004373016) (lf 8199099941) (lf 8199099941)) (node (lf 5984586550283113540) (lf 16239836547084) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 62772907)) (node (node (lf 9505142734590982) (lf 15419373043728) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 32797444244) (lf 27690310686) (lf 32797444244) (lf 32797444244)) (node (lf 6128983214411523140) (lf 8314941286140964) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 8953906156129462)) (node (node (lf 48050839) (lf 17480968371258) (lf 48050839) (lf 48050839)) (node (lf 16794286637) (lf 33334816826) (lf 16794286637) (lf 16794286637)) (node (lf 113307) (lf 16240641865770) (lf 113307) (lf 113307)) (lf 6885977045520137278)) (node (node (lf 22051) (lf 7189451003418640) (lf 22051) (lf 22051)) (node (lf 7473132551373956) (lf 31733897276) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 8530729332999330) (lf 8601230923323460) (lf 8530729332999330) (lf 8530729332999330)) (lf 211225))) (node (node (node (lf 9804456457) (lf 207203) (lf 9804456457) (lf 9804456457)) (node (lf 87719) (lf 8950869717981208) (lf 87719) (lf 87719)) (node (lf 14918915599) (lf 23906509836) (lf 14918915599) (lf 14918915599)) (lf 17349179197644)) (node (node (lf 41754247) (lf 39863832) (lf 41754247) (lf 41754247)) (node (lf 94777) (lf 26887622696) (lf 94777) (lf 94777)) (node (lf 111315) (lf 9019865683750948) (lf 111315) (lf 111315)) (lf 34559355577)) (node (node (lf 24870464137) (lf 54101582) (lf 24870464137) (lf 24870464137)) (node (lf 25954186935) (lf 33873262656) (lf 25954186935) (lf 25954186935)) (node (lf 59095757) (lf 6909217538604082) (lf 59095757) (lf 59095757)) (lf 17346904641)) (node (node (lf 10347921624810502) (lf 25807585296) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 9816541705) (lf 10188751906824) (lf 9816541705) (lf 9816541705)) (lf 62245541) (lf 202023)))) (node (node (node (node (lf 71301) (lf 198981) (lf 71301) (lf 71301)) (node (lf 14103628297) (lf 7047752515075096) (lf 14103628297) (lf 14103628297)) (node (lf 29180138121) (lf 8316174478635016) (lf 29180138121) (lf 29180138121)) (lf 16267923017)) (node (node (lf 27022140041) (lf 213369) (lf 27022140041) (lf 27022140041)) (node (lf 45437585) (lf 8737565265909790) (lf 45437585) (lf 45437585)) (node (lf 13040392721) (lf 11289068849166) (lf 13040392721) (lf 13040392721)) (lf 16271067733)) (node (node (lf 27955371144) (lf 12529536101416) (lf 27955371144) (lf 27955371144)) (node (lf 50688681) (lf 30109909036) (lf 50688681) (lf 50688681)) (node (lf 25473609) (lf 6907841538446374) (lf 25473609) (lf 25473609)) (lf 66451131)) (node (node (lf 57750676) (lf 17488621141116) (lf 57750676) (lf 57750676)) (node (lf 98881) (lf 30120394836) (lf 98881) (lf 98881)) (node (lf 33866321) (lf 16243326221372) (lf 33866321) (lf 33866321)) (lf 201987))) (node (node (node (lf 18092549) (lf 216399) (lf 18092549) (lf 18092549)) (node (lf 8175441434724488) (lf 7259820821862424) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 61710027) (lf 13075775757324) (lf 61710027) (lf 61710027)) (lf 16042568028328)) (node (node (lf 6044260875) (lf 215423) (lf 6044260875) (lf 6044260875)) (node (lf 48588437) (lf 7261196016713758) (lf 48588437) (lf 48588437)) (node (lf 15421268398224) (lf 11289874155540) (lf 15421268398224) (lf 15421268398224)) (lf 31780407)) (node (node (lf 55915157) (lf 15419383005238) (lf 55915157) (lf 55915157)) (node (lf 5660817894048289818) (lf 26891292726) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8741146621743256) (lf 8176265649489958) (lf 8741146621743256) (lf 8741146621743256)) (lf 34560400093)) (node (node (lf 8139281) (lf 7892176377756688) (lf 8139281) (lf 8139281)) (node (lf 104131) (lf 22033496100) (lf 104131) (lf 104131)) (node (lf 124645) (lf 16798721298492) (lf 124645) (lf 124645)) (lf 206093))) (node (node (node (lf 37556871) (lf 215387) (lf 37556871) (lf 37556871)) (node (lf 14645746219) (lf 7894513913724952) (lf 14645746219) (lf 14645746219)) (node (lf 31863445189) (lf 22295890956) (lf 31863445189) (lf 31863445189)) (lf 16805844557)) (node (node (lf 21378702987) (lf 17343518406672) (lf 21378702987) (lf 21378702987)) (node (lf 8470160935) (lf 30106239006) (lf 8470160935) (lf 8470160935)) (node (lf 32939281045) (lf 6696735035905060) (lf 32939281045) (lf 32939281045)) (lf 17345866297)) (node (node (lf 48053911) (lf 50415168) (lf 48053911) (lf 48053911)) (node (lf 21732014455340) (lf 8739493974675520) (lf 21732014455340) (lf 21732014455340)) (node (lf 108187) (lf 6909216464862250) (lf 108187) (lf 108187)) (lf 9024756338244798)) (node (node (lf 87715) (lf 7893825645210640) (lf 87715) (lf 87715)) (node (lf 20746823) (lf 34415116348) (lf 20746823) (lf 20746823)) (node (lf 27576869) (lf 9023997979191400) (lf 27576869) (lf 27576869)) (lf 220441))) (node (node (node (lf 4758336132710927364) (lf 207209) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 97959) (lf 28494047256) (lf 97959) (lf 97959)) (node (lf 6020685853485730830) (lf 17616915689484) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 17349177612460)) (node (node (lf 7258857692533894) (lf 17068642594840) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16255315497) (lf 30108860456) (lf 16255315497) (lf 16255315497)) (node (lf 111255) (lf 15964957603876) (lf 111255) (lf 111255)) (lf 34559349465)) (node (node (lf 14863981684872) (lf 17345813477460) (lf 14863981684872) (lf 14863981684872)) (node (lf 50691767) (lf 7895894745720904) (lf 50691767) (lf 50691767)) (node (lf 66435797) (lf 13081412925496) (lf 66435797) (lf 66435797)) (lf 34560932545)) (node (node (lf 10351222038742022) (lf 26881331216) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 10890807817) (lf 6696318960945160) (lf 10890807817) (lf 10890807817)) (lf 118375) (lf 197931)))) (node (node (node (node (lf 71303) (lf 206149) (lf 71303) (lf 71303)) (node (lf 48583335) (lf 21246262296) (lf 48583335) (lf 48583335)) (node (lf 7614145052117128) (lf 15961199507464) (lf 7614145052117128) (lf 7614145052117128)) (lf 6489412817325690920)) (node (node (lf 7048438653193348) (lf 219513) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 91699) (lf 24469072926) (lf 91699) (lf 91699)) (node (lf 30253883085) (lf 12663458394126) (lf 30253883085) (lf 30253883085)) (lf 65399539)) (node (node (lf 7400970914441363) (lf 51204136) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 65368745) (lf 33331146796) (lf 65368745) (lf 65368745)) (node (lf 23368217) (lf 12254362756134) (lf 23368217) (lf 23368217)) (lf 65922747)) (node (node (lf 81439) (lf 6414020422152208) (lf 81439) (lf 81439)) (node (lf 33849919) (lf 33344778336) (lf 33849919) (lf 33849919)) (node (lf 15491736383696) (lf 15969252575292) (lf 15491736383696) (lf 15491736383696)) (lf 209815))) (node (node (node (lf 9710085) (lf 212309) (lf 9710085) (lf 9710085)) (node (lf 10492233063875594) (lf 8948670694709272) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 10891859525) (lf 11704333781004) (lf 10891859525) (lf 10891859525)) (lf 120427)) (node (node (lf 4830535838627795972) (lf 13421542128656) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 64317077) (lf 8950045889560606) (lf 64317077) (lf 64317077)) (node (lf 109267) (lf 8316176089247764) (lf 109267) (lf 109267)) (lf 66974455)) (node (node (lf 55913093) (lf 17068650459190) (lf 55913093) (lf 55913093)) (node (lf 13081846043802) (lf 30112530486) (lf 13081846043802) (lf 13081846043802)) (node (lf 42571) (lf 8175029235770410) (lf 42571) (lf 42571)) (lf 17626208790748)) (node (node (lf 25443857) (lf 8947707548285968) (lf 25443857) (lf 25443857)) (node (lf 13578310213) (lf 29975148586) (lf 13578310213) (lf 13578310213)) (node (lf 124647) (lf 17623895038012) (lf 124647) (lf 124647)) (lf 203023))) (node (node (node (lf 39657095) (lf 213345) (lf 39657095) (lf 39657095)) (node (lf 14641547789) (lf 8950045084254232) (lf 14641547789) (lf 14641547789)) (node (lf 8318658068976836) (lf 22832763916) (lf 8318658068976836) (lf 8318658068976836)) (lf 12814616116631596)) (node (node (lf 38084231) (lf 13423423281176) (lf 38084231) (lf 38084231)) (node (lf 24878337687) (lf 34132786206) (lf 24878337687) (lf 24878337687)) (node (lf 8599858840176788) (lf 8385584908751908) (lf 8599858840176788) (lf 8599858840176788)) (lf 6777925770117435448)) (node (node (lf 7656975893) (lf 17343530989632) (lf 7656975893) (lf 7656975893)) (node (lf 17062723131) (lf 7895481355115584) (lf 17062723131) (lf 17062723131)) (node (lf 8811378329097370) (lf 8177090820087850) (lf 8811378329097370) (lf 8811378329097370)) (lf 17347443321)) (node (node (lf 10280714513697314) (lf 7894100523119632) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 60658375) (lf 18269345800) (lf 60658375) (lf 60658375)) (lf 30722597) (lf 218399))) (node (node (node (lf 4758337233298133508) (lf 203117) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 122559) (lf 8881875362824216) (lf 122559) (lf 122559)) (node (lf 8389164252632206) (lf 31165806604) (lf 8389164252632206) (lf 8389164252632206)) (lf 66969323)) (node (node (lf 10876100109) (lf 13216058474526) (lf 10876100109) (lf 10876100109)) (node (lf 16257413657) (lf 7190141956287532) (lf 16257413657) (lf 16257413657)) (node (lf 114375) (lf 17614231336996) (lf 114375) (lf 114375)) (lf 9024343486091448)) (node (node (lf 79387) (lf 58820192) (lf 79387) (lf 79387)) (node (lf 66945727) (lf 33875359816) (lf 66945727) (lf 66945727)) (node (lf 129757) (lf 16242520913976) (lf 129757) (lf 129757)) (lf 34560406241)) (node (node (lf 31052354215) (lf 28491950096) (lf 31052354215) (lf 31052354215)) (node (lf 5911824443228325896) (lf 11425702497288) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 29150759) (lf 208171)))) (node (node (node (node (lf 75403) (lf 214345) (lf 75403) (lf 75403)) (node (lf 31317118601) (lf 7189177199251480) (lf 31317118601) (lf 31317118601)) (node (lf 8177645701662856) (lf 17610473240584) (lf 8177645701662856) (lf 8177645701662856)) (lf 33481412265)) (node (node (lf 3938827) (lf 211325) (lf 3938827) (lf 3938827)) (node (lf 10774259677545490) (lf 7049677465744414) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 30253883025) (lf 15962004813838) (lf 30253883025) (lf 30253883025)) (lf 66450165)) (node (node (lf 18969802318852) (lf 45172268) (lf 18969802318852) (lf 18969802318852)) (node (lf 33470902937) (lf 8953896059334700) (lf 33470902937) (lf 33470902937)) (node (lf 65385173) (lf 13078997006374) (lf 65385173) (lf 65385173)) (lf 17346914925)) (node (node (lf 16530959) (lf 7891764060893200) (lf 16530959) (lf 16530959)) (node (lf 50691769) (lf 34156379256) (lf 50691769) (lf 50691769)) (node (lf 52837) (lf 17618526308412) (lf 52837) (lf 52837)) (lf 198921))) (node (node (node (lf 43324037) (lf 221525) (lf 43324037) (lf 43324037)) (node (lf 45438603) (lf 7049676660438040) (lf 45438603) (lf 45438603)) (node (lf 14651005509) (lf 13078728558604) (lf 14651005509) (lf 14651005509)) (lf 62773995)) (node (node (lf 73231) (lf 13213484482576) (lf 73231) (lf 73231)) (node (lf 64309909) (lf 27421874206) (lf 64309909) (lf 64309909)) (node (lf 109141) (lf 16237689075732) (lf 109141) (lf 109141)) (lf 64874167)) (node (node (lf 14430743) (lf 15419384053818) (lf 14430743) (lf 14430743)) (node (lf 17205014647962) (lf 25818595386) (lf 17205014647962) (lf 17205014647962)) (node (lf 114397) (lf 13079533877290) (lf 114397) (lf 114397)) (lf 130687)) (node (node (lf 25461273) (lf 8948394743058448) (lf 25461273) (lf 25461273)) (node (lf 5840189336935760900) (lf 28374507580) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120515) (lf 8598481338927166) (lf 120515) (lf 120515)) (lf 199957))) (node (node (node (lf 52252295) (lf 220075) (lf 52252295) (lf 52252295)) (node (lf 62216875) (lf 8950594840072216) (lf 62216875) (lf 62216875)) (node (lf 16247378252996) (lf 15965762901004) (lf 16247378252996) (lf 16247378252996)) (lf 34019330765)) (node (node (lf 54338191) (lf 14044985595928) (lf 54338191) (lf 54338191)) (node (lf 8668436978558118) (lf 8949634914874408) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 42567) (lf 8175028430464036) (lf 42567) (lf 42567)) (lf 6777925769845846072)) (node (node (lf 14955017) (lf 15420594372684) (lf 14955017) (lf 14955017)) (node (lf 8471211551) (lf 8951424842508352) (lf 8471211551) (lf 8471211551)) (node (lf 24422989) (lf 14317562918962) (lf 24422989) (lf 24422989)) (lf 17347441217)) (node (node (lf 45437605) (lf 7190825392963600) (lf 45437605) (lf 45437605)) (node (lf 60657287) (lf 16236078438408) (lf 60657287) (lf 60657287)) (lf 61196997) (lf 207141))) (node (node (node (lf 27017941639) (lf 203119) (lf 27017941639) (lf 27017941639)) (node (lf 16380781481102) (lf 6555859302240286) (lf 16380781481102) (lf 16380781481102)) (node (lf 10892384841) (lf 16243326221324) (lf 10892384841) (lf 10892384841)) (lf 17486886587598)) (node (node (lf 4463113) (lf 14594742986782) (lf 4463113) (lf 4463113)) (node (lf 50688695) (lf 25009615916) (lf 50688695) (lf 50688695)) (node (lf 102039) (lf 9020278000614436) (lf 102039) (lf 102039)) (lf 9024343214502072)) (node (node (lf 79499) (lf 65095288) (lf 79499) (lf 79499)) (node (lf 50165407) (lf 33339535436) (lf 50165407) (lf 50165407)) (node (lf 48671) (lf 8598480533620792) (lf 48671) (lf 48671)) (lf 17695063011552)) (node (node (lf 7661178405) (lf 33323806736) (lf 7661178405) (lf 7661178405)) (node (lf 31327621831) (lf 6696731277808648) (lf 31327621831) (lf 31327621831)) (lf 61197991) (lf 202035))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b58d6e3a65ca31c18b0a7285d6b34e9d696e9cb0e6e95e0b34f8de9450cdb216fc5be4505e077798db1780c25209a804976cc96e2b8827276c45bf451911d16ec5ba28085bd77fcd86768cb0a3b79da177eca8a2a3867577dc966346899577ccd4e26a46f72c386f5727c6fa7275def2939d770a3860675d5deb0469bd9779cc364475c0725b9c05778c9661d9898d777cad60c85ddb3809ce973bcae273b4cef33b9dbd757caee0c09d5e775c57a0c75dd32bb825a0ca5dcf0c09da5772caee7405dc773f9119770c79e420d15642089c976fcd7a3608b8d76ece6e39c8c7e2f18cd576dcad67405c0325b9c0176cca4226a5daf08c831d76ac25a769caee0c7505f442905d768ce123a65d9f3538ade39b5d9b18882d9765cef67625d932c387066e95d8f3b69d8b2b48b31742c2f67425d8709682d9760cbfe3175d3325b9d3175fdbde0c85d7b070804975dc25a0b85ce72c08a4a7395d6f2c39d6d75cc9f22809d6f1b59ba575acade26a5c7725b9c75759cace2528b2d400d1264005d6335c8d6a2e35d5f3878e6d756cb0a1bc8e9a2aa834d755cb0a1bc9881754ce263888b8d753c9763888d09752cb0a38a87063a95d4706e88e9750c96e26a5d3f2ba893221488b174ecbb633449a325b89a142ed0be42e5d372bb8e6574cc25e26a5d2f31f9c9104ec7b2281413704d801a04e5d2b2b48e6d749cbf2748cbb63175d1f33b8cf22e35d1b38186863925d172bb8e71744c54219d5d0f29682e1742cb0e1b8829e0d35d072969cb9740c2f60c85beb0a69be90c2c30a0678349731cad60c7506f731906d736cb022929cd973fd1564545cfb15085c173dcafa35986b63a25cf3096831d73bc25e0c75ceb2be8d661b28e89093c256093804972dcb0272d5ce72b58b31738c7aa20e5cdf451914141cd07239291264525cdb2b58efa2cc5cd71fd9cd341b903b4519039730ca5a18f9cc1733d12641c46f71bd829e6e95cab2be8e023ad9caa3a29ccb4509cc7451915972dca4a72d5cc30a182e172fcbf23a55cbb0a382e134dcd2a34d8b8d3ebd0be3eb5cb72b48eee2cc5cb342e90be44b5caf0a38d861705cab3ad9ca73808e49728c2866e94cdf2c08cdd0ecc0760ec4fc70388fc644d8f3d303cc123038a05727ce2a726cd863a64dff0e68c1237f5c972ed8c59724cbb63355c8f07a81690edc3860ed43d31668bee0f45c8b0548aad70dcbc639b4fb770d8fb5721cbb62ff84363165c8335b8df53f8cc7a71e4b3f02683863f883d62cf8b460eb9c6e71e4fe30e18fc63f2913644e8fb23f883ae2d09c7971fc0ae2815017440901571ec14611b5c772b289a90f4c3860ff83d171ccaee39b5c6f3f78fb140bd0a640b5c6b3f38fb10eec3860ee5c671eb8839718c42e0fd5c5f1ec8049716c14205d5c571d4898a1de5c5328e8a05713c066712c3862e783b937fc0be0fd499f022899d37bcdee2768dfd436d1164365c4731f8cd13d5d13a3d55c432b98e6d70fcfe63c891293c4cf1200545370e2859614d4f1b3c6801570ecbce3345c374459011444caee39d4ff71d48baa262877d3e7c8aa2278aad3ced1363fd4f2b3ce8f9d39ecf2a4444e6b39a8a8a39e5c3302d8a051e6c7561e65c2f02f8a05576cbf2317510f2fc8c5940ad02a440910d434cc760e3814222295da11b4fcf44d8fc53c8cf223f34f2f2d48f2e4345c2b3208c862ab5c270a885c9708cfca707d13a3f85c1b050849a1a484663f7900d705cfde3d450d71d5808e2f687913c5c7560238bda1e54c273f18f164358c253e1c38a0f44f2b3ca8f853f7d1363f74ffb44e8ff9230c9de17248b72308a8622d5c136f78325703c176702d0f23d7d0a63d75c0728e9c032b889a96ffcf5a409d1164095bfb05084a205d5bf70e5808e2f683c9325d1163ed406f2e9806e0ee4157325815612150cb3c890ca2d455db32b8fde44d90e5337caca28d8b2d336ccda2d68cdd44ac38e02683d53e8d1563e8504356993fe06097113e6d0423e693e223f93e9410d3de5b589065b64f9b246890e5bc4f370258be60f54f3357995e234695d9274c9d227382fe0558aad31acc6a55c49c744a912e3cc8f364108f9a1fc89c60b05bf344290416fbcb02291894e2cb5beb06a9be131ad50a30895a5319cc6a2d58c656f9cb0224b885223a5be30bd83496f2cb066f248130e283860e399851fec8121fe8a0538bce3238b8b8d20fc30a012483320f89d620c499f1d5899e2f487996f7c2fa0bf80496f6ca560b95bd742b8c37451906d30ccc362cf8c316f4c86223d5bcf2c187aa214892a23a5bcb1ea88f16f1c7aa2c0893623a5bc338a8e9d6efcb022508ace2ca50633878e750bacaee0ca42db0ba89de0b64673408913a418466f19c8aaa19b5bbb2f88c7a33a5bb72ee8c556ecccb26ebccbe2e35bab32d8cc22e35ba70c3834d298ca321788db126dc96626d8a6226558830bd834d289cab62bc891e2898b215f8c3860ec57b75f8806601697b55f8d88201497e1) (ReplayFast.packedGroup 6 0x4245fb7421912d7ecc2827768d66422915d7ebc62a0b65fab38a8ea57e9c9fa20e5fa31ea88e57e7c28e0b95f9b21190917e5caa622e5f931e791397bbcab228389161d99eed7e3caea74f88527e2c7962f288b9070c1c20738049795caee7959da57e1c1160b65f830a1830a6fa824d7dfcd6e3a55f7b2ba9e957ddcc4a2e35f732f687997dbc2866f85f6b28082e57d9c9fa23d5f631c4834d7d7ca3677c5cd71d98abe73589917d6de062655f572bb83217d4c2720c65f4f09c89a57d2d04a3905f47280834d7d0ca462cb5f3f35b8f057cecd0e2635f372a888bd0fbc3ee3628c157cccd861c48ea535fc3023878d7d7cbc7067cace2a3a65f274178fa904ec0ae04e5f237978aad35fce7239b8aae2f18c8633549cb2158b8d152cd7e1528d091fcc9ca6fc87f1441ca364415f1f73a9dc62985cd30c383591fdc07a04a42971fd9cd2263422f0a5822d78fc5e278f5f1b1ea88e97c5de5e39b5f1321688b17c3c79e2365f0b020878d7c1cbc63345f032158aad7bfcad66fb51030a891013bbca4a3bb8b296f5dbd62635efb2ba9c117bdc766264888e7bcd04e41d5eef2648c3642b8b2179ccabe1d99e722645eeb425916540ec7ea40e888d7b9cad67045ee30a480497b7cd5a3808e8944dd13620d4547422915e3a3422f151822d7b6cbd21e45ed705f821d271c9c636e5ed3779898d7b3c8522395ecb2b58b2d7b1c2727af5ec32ac8ec63468b226f589957afc2f67aecae20c65eb726c90d6163509f3848e9d3c9cf264275eb33828e89706ceda7065eaf2ef879171ec3e21725c270fa9c25718cec63468a61706cd86455ce123a651473848e9544ec846235513727e8df5449c3e216e51232268aad445c0aa281510b2f18bca37a89fa20a51072b28b29440c29601250f722388d6415904543acc7e33549c728b89c5438c38e70650d312890d10eccbb20ec50cf0e29c7942fc39a7184f371048f3501bc38601b43cf0e283cd14ec39214e453f0e4853d0f5c38a0f543df0e283dd11bc38e11b44670e3846511cc38e11c446b0e3846911dc38e11d47771d487751dec7521de47731d487711dfc7521df499b25989990ebc3860eb48db2bd88d9265c966265498f259898d2c8caf22c84e8b2be8e890d0cafe0d04e872be8e853a3cafa3a348df2bd88dd235caf6235509742f9095421d0be421401744580153e0d1163e04f474458f45426d13a4264f1b44e8f19408d13a4084f7f44e8f7d431d13a43a504f442904d422d12642250c34499121423d14642350934559091402d156402501b4069105429d01a438503340690313dcd0a63dc4f4b4298f49401d1024014b5344d8b513c4d1363c450a344d90f53d9d1363d94b534308b51427d0ce2d4509b4318b5129ed09e29e50974288a79424d09629e508f4268a79272d08e272508b42289c9421d0922724f1f42189c9005cf1e00543db0e283d97aac2f60a1834d298cd5e2985cbf2c29cbd759cb027595e432969e41741c61a7415d8f2c29d8d765cb027654ff701c8ff53f8c38e3f85beb2c39be96f8cb0e6f85bc32c29bc16f4cb066f4478b1d587891e5c7561e54d0b25d8d0908bc97a08b43cb0e583c90fdc39a0fd4b372c08b352cbcb022cb4b2b2c08b2926cc96e26c49a725b89a526bc96e26b48671d788651e3c7561e347931d5879123acb0623a4b3b2c08b391f0c75a1f044870e7848523bcb0623b48e72c188e523ccb0623c48f72c188f53a9cb0a3a94e972c28e953a7cb0a3a745570e885550d5cb0e0d5434b2c383490d3cb0e0d34e9b2c28e993a8cb0a3a85e6f2919e6d783ce127835dff1b99dfd753cd7a75341570e781556efca466ef5ea72b58b332c08a462cc5ea33aa9ce57a7cb022928b310d6cb0e0d658832c3988126aca3e26a4c472bb8a5234f8df237b8e6e35c8c4679749ab2b8896e09c89a97a6ca8a0c74d472ba831926acd4626a5e970bd83197a4c30a0125e8f06d830e1bf83532c383517a2cb0a0a787126205cbf3609cbd7a1cae20c85df32b8896e09c9df17a0d7ae627841263b5e7f0b882da28080c637d8c1a1fd5e7b10499890c2cb0e0c25e6f2c09e6d414d0be414504b41e914d40ed03a4125e772f08c5d79cdcd21fa41ab06781aa0125e6f2b389422cb5e6b27f8839799c5be3925e632b3892e22b5e5f3868e162e35e5b2a39e572aa8e7540fd12640f5e532e38d3635a8de94e2c0d64e25e4f36e911a454d1562be91523a25d8b2c09d893ffd1163ff5e4b35d8d3e1828df1791ce0a2be86c23598e89790cd761868df9751cb0e1ea893a7515e3f3578db9726cb0e1c49c99264c9662645e3b2c08b3178dcc7e76f5e33308960578bc7666e25e2b1e787f175aca3e75a5e270e58585788cd6e37c5e1f1619e1e1624f2700590a63c943130c4885a2ab5c9f2c29c9d787c0860f24f976fc8f9541ed0be41e5e1b2c08a4e2cc50574559055785ce1e34f8e6d75ac96e75a40d33088a2a034879e24387f1784c9de2808df1783cb0a)) (q (ReplayFast.packedGroup 6 0x49a926e6eb523749392526eb446b768800a3b78e123a78c7e11983ae167852e77f84da19b846a838964911ac59e592865a193999a10195b50ebc46a48883ae3b78e123a78c7e0029da23609e0e136923683486965f752378048bce57e43af3b78e123a78e3a1c784da48da0122f38bca0eb9aa148ddda23b78e123a78c7e14b866e0028d8235e9e0e335923683899c71a59c9548dd23248d9bad5f7e0de0f295fb6a899f61239b19323c39e323a0ea12152233b7921f3849d1511acede384846a7454fff3ff921e6a9849a63f521f12784b262c4fff6c79a7e12898e111ac00a14b9da22768ede3848e9e31f84da19b846a3ff852611995b210484065f799d267f999e086865676599f22c795f93ffc46a14b8e123b78e9e0028c7e136866e7688a0227684f2143846656c840e10199c6674999e188865676583560d3446b3848ede3a7800a31f84da768846a1438466674999e126987d3edc3c635285852d3d2ee4828b430d991d92cfd44a0d995091a5c61e1d3446b11a853f69f8492638446b129848e62c44672f3a0d20f2400b3b78e122bb8e7212f9dfe7688d7a3608ede3848aee39c851a14f9e0e7258e6e1318cc23328d4e3a78c7e834879a1228e3a1c7800a1199a226869a16661a0fa687446714b866e39c848a38e846611a999e3ed9a7d11ac59e2d0864e666840648792226ea446714b866e6a8a0e23ff400b77f9da235e8d823b78e122bb8e721469e0e7258e6e1318cc23328d4e3a78c7e834879a1c780090ebc3ae67d4013195865a68f400b14b866e14f848a38e8466004a0e22d083ae1679a5e0029a490ebdb1a6de800b2ec8009004cb9e00283ae3ec8fde3ce80121969a3e1018b3e13c9931004c46a2d380110ebcb9e0ee83ae01d8406690400b195869600290124038c963f783ba0018471119c53e1228e3a83f86561a5846683c60ff674998a1968fff1678b4349392526ea453f0e683f600e9ba9119cb4e1958696404900e3ff8fde004c53e0048465002cb4e2d086561a590123258ffe0ee800a14f60fb19386962e7807683dd01232583b93edcb9e1018fb583cd00e3f7846983bc5761d360eb0109dbd839d8d236998f9838e0e2196864e6a260e36c686566a853af63e84926a6434f4eb834e0de83664d560df8048c59836c4ae66660d73b78e123a784da19b60d3009802a76f60cf2b28a3678e60cb4d0891e53160c73a78ea23609d517accd5a7ac5ebf2ad8b213eacae22684a6f3ea905e3e98afe060879e4228a6e2365d7b0c0832109bc3067af98820bd835209b829a75e60c32a28a8e19e60bf27f829a23aa0bb21880491f4c7d242060b72da8c550cacae209b832906ac30606a60b36f79e8506ac1aa20fc3060d583520a6883d06bddbe3a841a306881ae01243170c58a8e0ca60af3818e4982ac2f60c560a77548cef3a68cee3a760a330a8fc34298fc1827ce0a45460232bba02239b609b0c38351825c9de27f8835505c7764088f6906cc7ba06c88e90d3d4160db93310c1c3060a4834d7f3dfce1dd609336c85be394608f2bb9e956ebcc7e6eb608b30a80e2821cf4a4375d7338a9d723a66083238895981fcaa23a747cb1f2898d7b8c29a7b8607b06d8351819cace819607724f8b3552cca1628a94b181cceea7d19e3a756c9da2779d597eddfb636e606f81b94057d1ca8e2a286f27d1a06981bceae500606b1bc8e99770caf67704b3b291894e2ce47f32bd879e1fc60672528b35818c1da0d4605f3809f1d816cb7a33548670be88662ab48df2378341815c3020c748972af876622560530de9369425d0964536003357a02544ccc963d649b73298e4d1f3c9661f3906a41f8c364208f2a44782c21f58db5266c08a1e645471e785451f3c96626d899a1f382c23e38f2a420913280047cf1f387e2420911a36d604f20687fe281604b2fe8bf628160472ac899580fd4ea80f959d810d4fa0d995ad804cbba804554b24a88b13edc3ae3ed869d522d4fa0de9405454d1522c853af552948a0d793ad80fc35e4fc603b1d9899180dd04a7295cb336c9cb22c86033051846580bc47a19e602b2ba8321809ca163468ac27d660232aa831d7a6caaa7a6601f2989dc6791600f8038829454d15242a538b0329389806cd1a36c5ef72849ef5805cd3e37b60132ed8e697c9cb524075c3b3229c39237df26237600f0208799802dff22bb8ede3848e722f18b0a0c086da6f0867a7688c7e0e789e676fa0071d78aad800c7ca36d5fff263876222c5ffb30f9e5d7fdcbf27545d137548e9573ec9de27686ce73e4c4f1b38c4d044c1020448049313c3023879d11310cc423138b8d78ddff23848ede2bb8e722f19da278d8e9d7fccede3849c717fbc6ee3a65feb3b99e217f9c5ba133866d7f8c3021509fdf38a86757f6caea2ab5fd740987757f4c01a0fd5fcf40c8fc17f2ceaa7ef5fc72939fbd7f0cbca1e447c31f08a057efcad678e5f0f44f8e417bcc1827c348972639ef22255de77798da97eece06) (ReplayFast.packedGroup 6 0x736930286392da3468b622e18d5685980422dc803a0cb81de4b381826559afe4b09e6e31592b66548c22143922d6bfcca614192412b2dcda859a16a1d58b862d88afe6bf8eaa3ba811e864a1964b393024b092b64c293121e78d5a2b18a2a8638d564b6896634687667ec898e499906a1b790820ce9b7d268ca362b289a1865c75e1d6893e06f88e9864c7561d78ace25288ad863c756862ca362b29f4d047c7561d68b722d88a46253882a20b811e3165aff833a0662ce8b622dc8c562e18d561d593024b092b64c292da1d98d1a6e19b923088da648b861e6bf61872b39e39860c63e35b8ee666e617f38d8aad859cb622dfa16a33387561d78aea0c588b285f894a859825a4765ec33469ec185fe16a0c5a17e096a16185fcb7e2d88522334616b85a8ef67748b4185ec7561d788bd85dcd5a827617325188b185addd285a616f11183c985acaee84ba16a0cba16e8198b4d85bcaee85a8e722df8b621488cd585ad1da859c35e4656163858918e0d791c9858c3660db9169857caaa39c615b84b8e71855c9f62ab61531d5875a2958835493e0966f6523749392352d0cb424bb614f0c5832215ea14b2aa9c71851c3a61a584aa11a61432bb875e25c931b0c08e1e2ab4c8f2908c8d42dce122c2875e25c8aee0bd8aad413d04e42d52b34ac8ed23b093194acd2aa3ae92b184fc44a787613b34fa1372bba13339ba12f2aa832184ac366478612729689721d68d760a38a057ddc36e460486312f8cd5069c1a621888e948cd2323338c823a55f4b2838b217b0cac27d28995269caca2695cf73ad9cf5394cc3e7dd4e473918a6a39457672889ec14cdc36e4cd57531a2834d5d3c4925d3574b5d9974e5d284aa5d461235cb973a3ac973d847c3a20e7867d3cdc38a3cd576b0f980c15d1d7465d884025da5c6b71a83b5846c0a604961170e784862df8049844e1020ed610f0df9411590d6263b09641842cbc21139f2301f83c910fc43e7c857675d984ae129978d841cfbe3d280d9840cf4a3ef60ff317a0fb2da8cd55d9d76212c976583cc45a14a60ef2c28b023c160eb5d08ec25cc60db2ff9c95835dc163f85baf6eb83b9834cbfe0fd60a33c28e6d558d5621d995554dbd36e1aa93b568cda3255b56471b19645810d9c60ee50d32e890d17c8cbfe7b7c0a60fd5e3731d846d78cceba5c45da331c8cad6eec8ca6ee5d1701e812d71ec1e602480d971bdc6a68855271ae86b61ab95256ebd1320595a873d78165572c6c6572550f1ab950d69fc6ca1b0953969bc33e0615a5f0259a1968cc6be5a043db02583d968acc7a11b5a230269a1956fc6ba56f5a1f0af80d9686cbee0f54cbb32e8b8d67fc60271e59f70268be60f555073ae9731503c3d64ddcc2a4298fd94c9d326541940e0de934d4c9d3760d9836e4c95377511835e4dd59f30968315671dc6e11b59bf2a58a7e0c859bb2968df966ac06a1dd99a36ff8169664c05a5f858c32f88b9e82898bb01997e1629c80e435588f40c8f4d61cc6ea81e580f2939d655b6c79e24288d949bd26e5b5890a5bc526f24089165b6523331f8ccd489c0a20b181312b7ca3e2b78d3a26851a73ab9edd44dcae67c850e32058bbe020879542fca5244d48972848895287cbb62f18de91e4ca1e2428b21089c22605280491b8ca1e2ae8b2119ac29e1b8835514dcd0214d43af0208bbe2058791004e0425cd400b3b78e127458aee0049e3600a8b7e2d8803a0029da236089da3b78e127839dfe1c78e6e19a9d961d390be1588cd614684be1318522725862245c812649b999266d98720eb90e1323c25e269466b3848ede2c2801278d875e76889e62ab8b623a78cca4698c8e19aa0d5469ce123b78e6e83b8cca48c517345c92260de91a548cce123b78e6e002980e48c9269603c0124909e3548cc5621d3522b2b78ae61e64013004852248f839e0e883960029269004dda23608ede783922a004a0dd48ac0120e783960e8800a49a800a0e783a219b839648a980e66d83ae48c580f60380260e683a200d840649b841a049862268a580f0e783a219b839666f9ac26b49a6e123865248cc50648c57eb2f28bd239a57df22087da5b555fb2b98cbe39c528356c9e3258b526f49b841e10197e949bda32100980d04cc07a04c526b49a926e69a84a6629526f1238492633526b66499b61269871493d24e676849263a524f126848e62152376a198ba12999a1488c58e08ac22a1554fb70cf8c691a5c6963ed98ae12598793edc4a2836469763c99e21249a8d11ac46a12684a666a446b630848e62343af66e8652664400b0028ede38484da3a7400b14b866e00292867fc852e19b8ede3848e9e768922231f800a352928276f40133b78695002cede3848e9e0eb800a768864a11a8c8e139801111acb622d99e35004c012686864e68543af3b78e127459da23608ede78399c63b78e123a78c7e0eb859e002852e7688d8235e9e0e77f846a1878fb61368cd619b9236196864e8389a766a68da6))) (q (q (ReplayFast.packedGroup 6 0x2478902447826a0949bd63578a6236c85de4d05bd7742926249993a259981ba82f9be1593c37a4e8555714b9eed554ce02454401367c80125b0956a0d994a1542c9da7ca401367c80114baca5675d4faf0969d99266cbca2664f2b1ea81a5213cd5a2134f27029812d29cdcde30d8ac62858d1a2638a720cd46fb24587666f58b21004cf2a50b8fae54b959e0048e3a21a8d9217f86fa3bf837a1d393621b385223c946fb17f8e3a21a86fa553837a4d88526148950a5468cda55585f21a29aed3ebd42e3eb80113c9d54e5468cda5558f253ebc5e23578fae4b8d59241fc2720c54faf872a0253cac5165544f271a29b6d3b7c8ee23d87aa2584e4708c8272809971d353cca66e84d1f3298e4529cc876390401300495aa29c8c4f67c94f529cc3665cc486f43589b1004ddd2004484f2459151160c39616045a324593dd004c01216847a36f79f5514bc2320ba401314b884e21b94ea51da16a5238a722648011177c5de1e84a731af82f20a08d5e2888ab62bf9e46382915a45991523eb87a623e89020d094de535817e0cd87aa21088e921bc84e14b827a554836659ba16a5a2886e5cd89931bb800921bc6be0bc8afe7918e0a21b484f2bf852e77f8c4e213827a5548366004968a35682f21b18e0a3a2886f45691663eb834205f886e0cd87a65c7486f21088467c6970d213cc4e77f8afe14b94ea53e948e2ad8a2235682f21b18e0a3a291524568c361e994de0cd886e212e1ca26447a728e9df11e8c526512452f14b85a350b959e0de85164d8452f1e887a628c884a0d996e65a2966e14b97363b79ff23849d9e343971e2988abe1d99ed114bc5e235786be5b9827a28c886a7918e0a456915e7c78c3643090023439e3e1688c2214b95de1878d4e162971e08c9535212c7a21e9827a28c8aee80280120d9a0567d48d5a5b9966e08c971e17886ca2af8766264906a41f8c3629c8f2a44782c21f59e3d1e9d4ea52d8ab628889162c890ae30d87a65938ede7fc8e127678d0e77894dd1e9d4ea2bba0567d482327bb94dd1e8cafe21a85fe77f8c4e5938a3209e80120d98d5a5b992ea4b8968a0bc86c63828e8a456915e30d8d4e5c789662af876608ec99208e82360cd908a263884a21387a61e88d1e3458f25353caee09c8d4e7ad564f53e8d5a53a94b65238ab628889161b1a09d554e03e0d9836e4d049bb16f89b9549da721e346b31ac86aa5934dbf5498dbe55461eb29189367385ad72b58eda3848e7271c8cb63308d3276f9d1e3a5555786f95a9455ceda455549316f8e414eed3ba524835e5555aa71c08e2a0c0a02d69cc26a0c5555f0bf8321526d1820d791f1194c6526a99ad61959b1d194c6526a3864e69c465319686526b153c34f0949a0d7955d219c75a25c8a0500fc03e25e886554ed4a255a835e4f3547b51e953a0d793a955bd56e52b835e4f65fbb2859fb9879dc962eda0f9878c4d213385c9877c28a030576b1ec97696e2c7663089b89876c3a20e685c5854caee84b5e631ec80c150ac11a798a15136fc6aa50a482f20e882e36bcbbe1e643372598abe42340ef35690560cd8a7103ac0ea00080ed26ecdae26e8dbd7eeded236f46170bc9fb9045c28e04586160b95ec32859ec1875c62a7e15bd30729bd1484d212485804973cc30273c5ee704180f27b942e3096862a0b85cab1ab868672a5ba71bf9ba5874ce121c58e99873d766872c2320c55f532b883027d45f1b24e9f19871cafe211879e1fa903641590820cdc3362365cab3568abe3469ca976bddae80961c329189362cb61bf3299519781cac61d99e0586ecd0e750cad6750504b2b18d1a1d99d1a412898d86cc93e86ca1b72758b2d86cc1be33e88f1750ca3609c9d411c2c29e1c29881869d32a0da941129ccafa73f908229ca0b954dcabe80e542b1a986ae54d533f50a836a0dc933d50ad42a0e09321735ca127355e732849e71442cbb64424863322886183cc21a83c5a7f1ad9a7d75cc70675c5e3f28c9e3d81dcebe8695fe32b5a0757d2cab27d25cf73809cf57d8cbf272554b328c94b173ec5fe73e5f132ba9f111bec6fa7f843b30a79f610e1c3860ec61af0a19d6d269ca3626961ab2939d953bbcad23bb61a738286ae82e5d4f1549d4d82ecd5a3a25c5323c88ee1eea0b925bc96e7145e073469e062635143356914272950f721190f5341c58e1608d0635561a30c383497d3c7562b89f4d4abd2ae3b38ec64aa52af4ab8ed24c5619f6bb98d22229ae181ec2f681e619b0bd98712d3caee0c88aaa8669d0267c8b4d866cb7e2d88ef6148a0663358e71864cef6833618f3bc8d3e39a616b2bb9d797f7db8e4c25e632dc8b623165b8f4b08ca64905b872baa1796dfc3021b69fdd6bfc25a74159574569cde3904c8f2b88c8d654c7561d79e612b2caca736a16685a87562e18b722d891964c0930a863835e2b58d564b691da3468a4e2cb995224d892e31592b64b087666e39b863298c22490851a48b59532b2919685a930a) (ReplayFast.packedGroup 6 0x82e56833808e065a04db335785d636c5ebb2ed8c5578fde3e53a4a272b18a257adcf360258fc578fc36278f4d5309c8d51341c58e2f18d057accd1a3925eaf3528d327474d533549c0178fc5425b05dff24e9bc977ec2fe2ab513b417907526fc846415909226f913977cc36253a5de30d896c55c9dde25c95daf30383f5219cb722e18d8e2195d772e18b7e1d7a17d71dcb622dc8c55150d9f21505b0b0a385c929ccafe0bc8e0629c508312f8cd9150c54241f90826c25b8b0239f716c3c5720c5584708ca055420c86a364908253d9d963bd8a465fa94de52d850e6e2508321a90827658ef629197ea143851604d835e4fb93de6119379420dc76420886a3649efe6c397265798c665bb85f230880d61d9981b6be9f0a6065c7714990816dec9662af9b79521c7665215b8b5128c666e25b7b2119eea82e58471d980d66114a7b4228a795fad7ea1e25b0f364861e7bf8c6621a972657996ee1d98c2217f952659d9b8a3ba87425d086ca6de423b38286c682e915a4578c3608e5b0b1c78011684cd5a38286c679357d372fa0dd5ddc2fe7d5572b15e83155a4cb5a2da8c595a1c52e80e55f32088c65542c57e39d522348885854b5cb662e08cd5428c272428512f0bf8485428ca3671d9eda26950830d79401400cb5e8164f9332284853e3d7d24204f333ba86da5429e3936ec80a7ab4d4f157867d271cbb283d47d72859df5150c5420c546cf0c08e2a19e45a72ed8c562da8ccd150c2322b18e3a1c78d920048ad609c8542173861e75d87d63468f3217f94de59a8d5e1698eea2cd8b3223e86ce5b845a7357827a5ca9dda1b2915e3e390c240085a51f5c54209c871e00492d618785ce2b5823221a8d9215c85fe57c8eea2cc9a1231995266e79b921f5852204d984e10787e257347d73199b9e38e886a3368d4e4a046cf30880d627146930d794dd150c50609c92d61c7801208c8e3a21a8cda1508eea1d386e61b68f921a48d1a58694de32985e26c2469321a8e3a3369b0e6e885e23299465150c2321c7801209c9d7621a8e3a3368ac62bf90a219286ce09e912e3468542586972a59a96921a48ca61b29dda5dd8f8e45791660d790860b090c24fb8dba7bf87d65b8512f08c82721b3871e428864a150869257c46cf53e8e0276b45431b385427f950a32b190a2346961a5a1912e5ca5de332996194b5c71e004857a4b599573ba86ee1d34f933e48e0659252d709c8d0e08c85064b54693178966a1a4967957cd69280994de5caa05e59a52d71c780122b59d7a428cac62bf99564288ca658d95fe0bc92d5428d9567b0972a5a186c64284f9359a8f9257c5daf53794663e4cca67b04f8f3e38f9273f8c364699df65ca43eb27789da171a1da0fa5d9f1ec810220d5d9b06088d9539c09e04950a338090a152fd4e61d994bd4b5c6c658d92d65865d772858a32537569335796915f4c2b60af97d1733c2b665f5ca73569e0565bc4c633659573818e025a545b716d85b2281486f2b8857621b56df3618ea1436ce061859f0d428d956469508365b82b260746172bf8615404ca1628a96dd403c7b220e4e872409ebd169de3e0b084121694beb1b383021509dfa0c846933808d5a2b1827a28c8afe2598d1a77da0267b0906a30d9cce17c8ca23298c9e73f9082447914a3a18bea36a9ca61a4901240390da4288c2a1e78ce9701cae221bdc0621b5d471ee88f5718ce1239c5bd70d793f944bc6c644b489732688950fac3ea0125bc307580495c2c6da6f052d729c915a4694a273818a25230c9da230422f0be822d44bd1a63809cca2894e471b19eb1289c68a26d45df3298162224401367c80120bd85de5b094a2289965635785e25c2801217794a25b08e465a68a265958a222ad89162c890b243082f676996ce71892d5391c01217796c252882f6391965635785e244b970b08c82727d596b680996cd44bc2f676996ce44b92d77ae96b544bc5e23578a220bd9c620de912e4f390ba7af89025ac9dae2a19d45391c01217796c25288a270a78ab60de86f66209be24f3967e06e8a2624096b1289ca221a8871285d96d1177dd0a1778e4653a966e5b98a3217892d6742966e3578a254b5dd0a59b8d5e0bda08e5cc9e067ae971d391ce4682a92d60bd82727d597254b5e0aa3918a222ad827209a94de4b592da5b8837a24593ee2c881aa42a86a21bc9cfe46997295a4cd5a59e4e4774282f682a82327bb94b659785e2357a0267d596ed177c5de53a9d0a59b8d5e1788316289ce467729731177c5de0c58272537837a86693ed177c5de346831609a82522899dca3578a222ad82f653d930a4c1837a5009bea06a804a1a886f21b5819e5d096920c88e0a2a191527c689025c54a277429dca59d45df74285de7408a222a18ae2537966a298912e42e9ebe28989024fb9d465c245df7728a222ad9d0a0bd85de53d96761788d5e2989f5a44b823242e9ebe289831e24094022a19d465c545df2888ab60c5823277d976630d88fa)) (q (ReplayFast.packedGroup 6 0x9a83253cacbce0ef8cd524ec93a3ca4d4b216815934cccca132454b1528d322e38d4a1525cbf25ca00572ecaba3935ca75a689224f345830e8858124cc1be24c9be721488ed6f0c9125995bb70f9a1dd072c1ca6f05a6327e80c1684d102172422f094822d24ac85224a9fa1680c70233b584b6129a021009a61637dde626556878128c5956fc50a580425f09782d9536c9da7da507367c9071521cbca1e654730c0a11d41cc0be3e58aee6379a7241c8b1272994477bf947141cc0be6f994a1399dcbe7ae9bb639940bf02f90720dc803e3e58aee0d896861f198de69c944551cc94a80a8aa65915447531a02a2a9964625294e94a6c9d623a51c74068fd945ec6aa56f45eb3569e4d02fd9f20d8944a0d896863e580be85a85ea3088a2a53e9a1252340bf3e580be3b6a0662c48362297c03e53140bf297968628a87c63e58afe0d8837200f944647291c62bb98de69c929a30885ea1e89776536948680a89660c594d22a7879e02f917a51c40bf3848b0a361910228180be1ef854a15b857a171454b1529bb239d548724c9f8d520d4865204a5f3e58d925a187c66378a5d1acc6ba1ac568767c83625a18f962b49bee52d5b7b76389da45547a369c87a1637c2720ba51a713a8ea541cc25a8754f9741c91a63e59b7a52851a760391a541cdb7a5a891a62c4803d3e5db7a41c96cd0b0c2c23e59e2941cd8de72e91a62529e6e2b39b7a4368a3241c5cbb46998de7598a366de96b572ccbca33458df6de836672950733468ac259f8e06637831658082321a2907277d5ca700f96a1717cb6a3344dab45790c236a51a767c9c5d41bd1a641b87d571fcaa60c840b702d9c7d717db7a71785165285c5f6de836614596c1392ce061a28e49709df9680a5be70d996c16ded9f2197836253d5b3b285a01954ed9f25a151d728a9e05197d9f25a183620da871e19793425a1953a43683622b591d5673cd1a36c51d72529d663378a0a47558df0c59a720c882722a988ba22c8cc61e556870dc9df15a0c7ba6f956477e288b1570c94a337556f3469d1954ec36253154c31819cb952ccad673c51d752394de34691d50eecbb20ee547b2b5a0554f1c2328094c1f1d98c1e4f0c8fe7e453bb74788751f5cac21f5529b0dc836253051d72b08966746913e453861641e88427ff517b3579179473cac2746517f5b58c22574517b0a09fb5452cace24ba1b67b3513b24b8b2d43dc94e33750db0c0a029416ca2272c50531158c65412d4b6535890e4d0500b0978315328c6ca5914c1f44e8c1d327c766307ca162af898d26dcbca1e2482f1d99b39150c7aa24e882d03bcac61a389b500fd9f21509e3e03b803d25acd4a34c8b8d03bc36a436403f1509e3e307803e32780ee4d048d73c88f5903bc96a00f8ad67bf80ee3848eda763a0ce2cd89da28288fa3a58ce252d94d653788461e78abe1d988d643d905a3268c367ce9d3503bc03e25a9efe52d94d653e8a2a21188fe1e786ba03b9efe52d88fe2118a2a411906a7d794de2af876680e888e26382323268d0e7954c9f00f934200f896a327a16a5234c9f7bf94b67b494de2af9fe23b694fa52ca0764568c365a14c1f15090da78f49bf29189362ca496b197803e53d465f436836a197803e7bf9341197d0da0da865d1d8db2a22298e9197d0da00f934252d904a5378cde23e893e535865e45e948d197e1ba21191d647387623298c9e3288e061a186aa0bc879e2118a2a2b18afe746913e452900a415861626f90c219788da270896a3f88daa3f98c1e432476338186862b18e4e45390522238762862504b28a904a21c948d45ec30227150db00f94a1347c75a7174a731a38d1d00fc87200f49c709c9cc521cc302777469f1809c2500fc36200f43eb24d87aa291a00e87a403f00f967d08ecbca2ed882900fc8721a7823a2718ad63b68e1239b8e7217885f21738b0221a9fe27ef89da3a58c7e00f831669c955e15b95c659592a60fa469f21c886a08e869e271c32e54e469f3b68e1271c8d4a2b58e727d78e3a7bf9fbe5fa89da3a58c7e335848a0c5857e15e98de6739af66c0806a271869d08ec8722b59f5e29c823a0bc8afe0cb835e55ba1c24f18e0a1b19b7a4f0423b0cb835e55b93ba45f917a08e93c529cdf5e7bf929a4a896d25ad823a5a6487b3d58f4121cc36221c4877361870e3a9487321c96cd08ec7662af89660bc827a28c8afe356823921cc32e7508a7254e82b617c886a7bf947a5809526436967e2b187d641a896638186167b0884621d887a21c96b224f990151ec2b632996b67b08e0659f50db14795c129cc32e7508a7254e8ad67bf90da5a6947a5a041b324f81b15a0cac65ad87667ee8c2214795c5436ca32580967e1a290da51ecd1a5ad50db329a1b24364a730cb835e7509682729947a55b8a724f15ca70cb9d4228c9efe5b496b67299699750d53a21aa18a7509efe0ca9ed97b4c93e33750db2b1a09227096b221190da59f5ebf0229fc129cca721b1915a) (ReplayFast.packedGroup 6 0x888539503c4062f9809a503566310d9d81309cbe6309565f01fa16d595c0827f0564f09c9c05592c2f673b55b706d9f6d4f0d3c254d4a770ec8aaa7cc45df21185dd29aceba288890a29d96da415905e42a91622c88a6a82e4a772888d5a29d8a66454552f2b59e954f0d06a41593c151de07e77c53a32b3892e22c5267314a231453cef62cd4ed73be9e9d365e04a3174c9f34f8e6a71c8d427fe8ded1f5cd3e3848ed671c42970a596561f582f654b836232747d71f5967676a94760a5965649892660d8952e86983764e84d4709c9c011f5c7d659b8d464e88d9651d82965959262499837254b9f820c547d71f5964a36594b251d4d970a596561f5964a0df887259b4d470a596561f5964a0dd838251d94b259b47d71f59672351829659592624998d9654b83720d8966e51d825a18c9ee60b64d970a596560bda10251d837e777966d351c7d659c829659593a20dd836a51da10254b47d71f58c9f67c94751f5c296595865e54b82f636595b659a8d1a473914e41e87d608c837e59b8ad60dd93a26fb8d465978c9e59855b70a596561979ec654b4d970a596563b38eb63b2966e59e976a59c429767c947606a952e0a5836659b47cb173874d0a5e23e4e881aa54b99f251d8b127368ad66fb96725978a321f296763bda0668339fe22cd966259a852659988fa2af803e1d9896656d8c22035a1c636582951f2e23e4e88ad66fb965e736967206a952e1f2967a3cc9f0e3ba964a59aa0667f889662b08d1a5989666327884618590691f2d9f251d9cda59c8a3288f93a22b59bee5978b1206a952e09e8afe356964e00f966243695c2592966a39189662b08d1a456915e36a8c361f2908988fc1aa54b99f20d79475593ceb23ab966e736967106ad9f251d9db659b964e1ba92624999a7206a623b3aa9fc588dced241c6233294883988bcaea71f88bd5a1cbc25a160c38309d7988ac3a20e685b9889ceba5775ed32e69ed1888c30e38a870619e621f07f8165802cbee31ea009886cfce3f7912a2d190cd201c9ee27589fe278a04a11688063175aab1158c5d309cc260f558036aa87e260057b701797b50d6c7160768ea62a88aaa23d89fe0d662175b28ec65b35c8b0558c8a7228485705dc1611b62130299d15883d30a482865e4c0620b58b865e54662074ff936219794017ebc25a7eb5bff6ff817547bc2f647c91ee6f762035ae87665a761ff45f96fd052c14a0bd81dd87ec88a66a5baf12b8ba66eb5c5f2d59c5d87ddaf667b83fe69661f3126848e6224dab3568daa39161ef1598315367e1ee3698d9e6d761ef6dd8da26d861eb105840a66261db69183fe67657d338497d1875d7da5fe84925eb61c31128c5d237c79e243818223761bb0b3807a114820e53961b72e984ae62e61a30a1a1a1869dbea1e845c31848d76170513b2b39139862c9da78e5f477d19d0185fcaea74061777268aaa0ec5f037c08b8d856ca4e7b261030a1825a743c63274360f70a7988103fc28a03f9bd978ac2be78a44976db99ee1259a99837caee85660bf76f9145350cd422ed8ded82cc6d21215c3f70f90cd82acd6e3a84d272ea8d25824dd8e5b0608f21f87de1dd502b1228cd5349c98a715902a34960632328925817e04e31945af27785ae02e605b5ac970e3b097197edcb6a3175fb33b3961d37fdfb27ed447331d847102ecdfe0fd80ba28160474aba03b4a592f63b292f171bdc6e0ed465f3b2865d1a5c2ce0c5446b1a5846a12c849e61b601b379881a3194b4b0178b4a03845970518fe20638f723fa453b1658539803c3fe0ed600b0f5800e11b60072539fff2918b29527c6ea818541b252941a80a83162a9808a22c544741a9535506d5c251153530939e9539ec6f20024d230bd9da9090c2222628d020908e7a348533f86983760d8935108fc22208f53374cf941a4cd949d7fcd83e1f89b3d7f9c7ae20d5fbb2948a4a258485f21788f57edd6ca5cb8ec25cf5fb37ec96d23ae96c17eccebe3b497357ead5de5788ec65794f3b37f83f62ff88352d2e1020e1453b3f38f3a0f68b4a14e588f62387757e4cec63ab97357e3c2f20a086be0d05f8b024805207980e17dccb9a3cd9f6b1dd90223f25d332909d31324cc921215f673aa8aee34f8e6e2aa9da97d6c36e4825f3b2c382f672f5f2b09583157c6c5fe1d35f0f3baa0cd7baca5a37c4c0f0bd83511f0cc0e1f05edb3848ad23b68e6d533cd663b0915152fd4be5335ed31f88775729c1e272996c1795ca4a3b89e39793ceea1d35dc77719cf55daca4a3b89fbd4eedd524ee4dbf04097691acc6b236f510b294910978fca0e8115013288901154dca1254d47cf28b87cd35fcaee35f4a6f2438a6d781c32a82c42930a4a0bd77dcafa7ec4297284829572cdcb222c5df37d98ea1779d3ce3b0940535ac302387a11e2ba89e627c8d7235a8aae8509bb22158d3639d47031c09fa9393ce023935d8f5b48eb25b35d671ed88e9750d4fa74dceb253d5cf36f384f224a5cc7)))) (q (q (q (ReplayFast.packedGroup 6 0xbd9fbe72d8ee275d5dd34859dbb0dc9209760c3824fb521738da1024764e3738d83624824e377748b861928b7e4858e3a38d9f3a2b59db9485ddd21928b7e2e18362775921638d9f3a2b59d81775dcb676e48af1d5875e2ba88ad774d76a76ec37e4bb5d830df92f5756ce2a72fcb022b5830272f5cef17b8d5a6ce5cd70c08719473dcde4734a432c3830e72f42672908265726c75632343e30f88529715ca8e85746ab1aa96952cacace2ca5c2f2b48b29700ce821cb96d16f6d01a3fb4f7731c8f756e9dbda2959e6965ac88a63e581b12e965d224caf6211909222456db01a8175366e10a87d47eb36687e9585de267874f2f0e28bee3cb53974e5996a0af97cd4e5c2b60ac98110d4c30e38786d60d484d619e533f5859601060d6320b08181181c5d217594690b0cad2740418358c818272d951a58b9cb62c480d641c8ef681996d9060d632060a1aa58093920da9519060d632606933e58093923bd9fbe2828ad22cd9cb618e939651a941251385ce357860624ba16a517945206082c1399ce123995afb20e88321e18d1d606d63277b946660683625808ef6641c6de7c656db03596d9606c70a54656db58b803e58249af1d99905099c26626b563f1839f9d36ec08a36e563b0359cda58b960a00f962776d9519224d046224463b67c8639511c2866e9463b18e96054e3c71681e4a6f13c84ee303463b18e96025199efe0dd939118ed60676d951a79b860618e9efe0d7938d18ede6e1818b120359cda7bf803e70646072c480d65169cda00f9469035c63a0358ad21818eaa2cc9605035c0d658d8a6e3ab9631181c0d658d8a6e3af9602181863a3aa9fc62b594664e49d024e5c35e54646073aa863a2b58b368339fc61f18a6e364a06658685264a0860529bd63a58b4633211909251140d758e963e035962658042c329b9f8d035c63a81c951a03593925b6835e51940d758e863a3aaa0662cea0ce5829606586876603594660b0852631942c30b0863a3aaa0662cea0ce18c939658e9afa149928118cc6327c282d9035d63a18e8eaa2ce9606833961a819960a1d993960b0852656c8c664a080d6606539758e939618e9c02293946a81c951e0b08eaa70b9c4357d85da56c85267065c2f27789da1b996de13985c9700dfca18e53973aa82c270093960a55c0318e8eaa1789fc651956db88e863958fd63e264960158fce1218e8ad23aa963e7ef89da8199dba451563f772863a3aa9c0158edea218e47c370b87c1548e012317463b67c86394e2cac24e2463b18e952258796323ac9635548d61e548960218e8ec273b562b84f8585385ce167109001588c13e88755230b08eaa5488d3e8639c723508aaa386a02a33555237b9863b18e95225808e7a587951a5189dd218e552318e961e0b08eaa3b4962e35b95227ba96170df9465548ced234f962d18ec63a58c4bbb0179ed118ec63a0b08eaa35b961e3b396025489616546a06a1bca0aa2fc923e4909d522ee9d5a78856175808d6e0b08eaa37e9d5a546552358799f2518c36651953971b9874d4e2ca122654d2387a97ed188cd6e82a9ff63a642c30b086225da8d21491caaa7754d2334882c21899f825804d230b087d61884633022878d188ceaa1889ce60b04623188960258a924618c8ec251b8d220dc952118cd2460b0863251853830b3899e20d524758786220df960109bc6ea09b462318982c30b09d820b09f320b09ee639e862251982c27a7463b58b8ec658745ff0d583522808aaa81a45cf513828250442c33aaa0ce17f863a56c85ce7f18ad67ef8b322cd8a0a23e92820a5960658689664e0a06624b924651a9396585827e4e282c208c835e7de951d4e0ceaa833961a2b58b3258192822cd9fc6181d5b2519960a0358605492c35e4e052473579466584827e03587f1181c8fa8729cd517fc5fe49196023b4860658796da519963a1c4836254652477838eaa17f9602491946a7f1963e5888e127269c55491de0e17f960249292460dd83624e5a1a65475e0f58985fe5805c1b0d79395700dfc64cf56db5899c1a58e56430d89601589dc0258c463b5899ea218e5627589962e18796023b29631589c61e580962658ed62e3af9635589c63a5b69b7918ed61e58e96da5899e0e18e9642580563b18e960218b963d18ed6265b6863a0029ee5589c62e58e96225898eca7ec563b18b9ffa58e9fb17fecece7ecc61e5805f837ec96317ccd62e5878ec658c5ee758b961e3ae96357a7d61e0d995197a5ddca58c5df32b58b35760d60258796433b4962d58ed6263b4963958ad6423b38eb658a56db18b96d973bc37e51b5c570dc951d58fdc5658f8ed258a5c573af8ec258856db1879c5658b96023af96d9715c61e18a9602701c3625195c033b2962d5b6d51a1c5963530cc0921f880e28218c3159ec09a44a96770618f723f5567331f9f0559bc2ba01580e54ddcbe24dd4f772fb88ca0638cea4068f7559ac4122f987e22e893774dd8f35599c072715453b) (ReplayFast.packedGroup 6 0x242e16a42148677dd92951e4cad22cd435327691450cdcaca045d20a04583520cd9db649f433767c83524828b0e2238792472a1424bd83367429d6e49789de35785e27d392d20c582328098eaa3ab9d724be43371e483524828b0e85092f622399f24728a32364929680e85ee219925e357890a26392d23469b3a446911e73f9cde73d92fa0cd92be29c9aa648e498f2c3a1424bd87562b889b22908d0e38a8db277192f9242d1ca4978d5e4a585ee364a03a4bd823280982724b448671bd92091e4d20a0c39ddd0ecceca3af931d0d4d20a0ec99f204592861b5a09a1e4835200e802a04a8b122238d924b38b722d8850e1388506318886622b895e47383ca61248672c491711e4c30e61c435322388660d486d68269d6e27787923648b722d8852631647931d5875a20a821220d43530d48d0e1d5890a21987920d4888e2c3837a4fb8d1a3e647930d488662238b0e1e491c2346a142478435378788662c3888e4b3a1420d491e247090da46f890287343532198b0e8509d0a0d4888e4b3898e49692de35785e22ae905a24091e5263c8662239d0a0d492ce2ac8a22872899630d911e42b8a623a190da495486704591b20dea19a45d4793343875624243b3482811626392724118116482898e49c83522238a224b387560a182f63239eaa6f8927a1a8817e2ac886649d879229a90b24a390c242d83b24a299ce49448674828a562238d921c28865263cfaa26351e743692b9263c6fe81e9eaa2634fab1bfa07a7aa8fa9477d1de75243532238d920458eaa3b4835249c92b27cb91df2809d910d4c88e3ae8ec604583524a28e7a4a343532238eba3b191de0d4931d477ceaa75c4ed766fa14138fc37e47c488f223920a4798ad638f92a64c08ed64794e3f045928647994b20d891d9223ce3e045922e49f888e51191c9223ce3e477922e4638376223522f22391de4c09dd646594460dd91d9223d30222391e738f92ed477ce3e4c081167a39dd649f50470df91b138fd0864119e8e482836638f517f0d991c1411d0467d69195421c1164a15047045928646594467744f9b850919d2d0c6ee38d433738a8b0a1d789720c09fd9099c3724aa41170cd930267c82662d082662b2811522bd2b6308922d1b8d2da3469309193c37a48042670998ad67409209099d20a04599f214381160999d5628086f21938a6e3a8464f0cd8b622dc8c5a045826642d86e21bc9d5619280462e19d0a155871e1d5802a00e8eaa4118126825895e22b8f9a4219b826b6864e6d05087004917d411e19a04546e32df8b6285f8ccd099ddca099465388995e9099c116742864a0118b8615582f62c38b7e25c8b6275d8aea333826630385061359fde19442671ba8115047c6ea62041170cd92a609981161b8811e0dd904648091ca1c28a5621950474a9833609981161b8920a0cd826629192a604783761c28866476411f0cd8266045811d1b8c36a047d19604792ed045c2664a9833604586e23ea8a562199e693eac37e42146e31b88a224a98ed209983364b3907241191de3ea8e864b04fab3ea9e1e7a74fab42a9cfe81d90ae7378ed22ac956e0df8fa9477c11a7eb9429473c91246541174a982660cd837e473811647651cf1c29e69421c38245a48672c382867aa8716219427709d956d3ead1a247890b6479490b28e8fa9045ca56045942909dc5be6ce42674a9833609d890a09992f272691dd099c90a1d58c8e4a9827609992ee4b3833628a8a224218e860df837246fa17e468508742a9cfe81d837e479837242d91a128ad3023b492ed242d2da4ad82764a982661b890124b38a2a3b48ab22428b2242a9cfe81d908642d9311421d2a676e8a2b09d92ed1b8c3364c0426709d83364a992ce09992b64c092ee4c292da2428ed27d28d1a47390ad099c3364b387564ad93024bb930a2428ed22ae86e242b9cde7468d0e09988db0df91d909dd2a66de980e0bd83364b38af61d592b64c093121e78a2a3afa076356915e4589166430905e80a92c221188fe236817e1c29be20a5827636c9086343896626892d9603db7a2c492a60cd920a4c093123af803e4b08362476980e0da91956dec3364a99db67b49b7a8835ed34a9833676da20e3b69d8a27684ee4515ea345a836a46851df0df91dd7a7c37e4705e6b0dc838245b498f2639181787ca3a7d349a7269857e2685e0f0de9295263c37a46d433726399f20cd9dd30de91d906add0a06a46fb28386f9263c98e4bb50471d5875e2baa1710cdc33641192a56e1c1b66f8504741191968669209485e1666e1504738f898e0d985164634e3f67c91d911ae14611a4e373b9a0a9263c336223dcda4a943370cd9dd238d99f2783433738d91da77483362c0a1260a54337774921648292ce0cd836a787433738182f22bd884622383364569cf67f18ee24c4488f1d58c8e4b646172b189661d98a12185904641a888e38f898d774ddd24bb5e230da918d787d19660392c1783dcb64785dd72928b0e25c8ad6)) (q (ReplayFast.packedGroup 6 0x556d55a7b9dee680f85223365ee75569b6e558852280f5de3139a1f5558d5625cc555b49d955a1428cd9556db6e5569de25585ed30d8959d7adcb963095de31429275558deb6587555b53b9de25684857558955919dc856055a0b219d5ecf63499c21249a757adcca65be5e9f53d8ca65315e7b3219fa179cd6ce32996a1799d69a1d996a1787d9e663d84926a45def31e8096471cbee0f591c63395dd73b2973173bc79e4fa4897343889509dcd5e090411331089420449af9090cac209d407301c8241714c8e6714461b35d86191c4cb9676844fb1c484f91decb9a1de49b304f89b170ec216820556f2b0956d16bc9ea16b4cc7331a091673c6e670e43533b6835161cc05a61c538322299cd411c05e41142773b282754ddc4124dd42d30b49381327c62e32742432ea824155bceca55b567b3ab9ced14ec40a14e540f05196793a2cb9e5034e173858e6902fc71e02f4af74d2865e4c849c32708af5389c75a1d795c133bce2633b49c32708e89774c71a1ac9b25753dd4e1c0dcbe1c05dc704d983d76ece826385d933b3940138bce2e7c05d771579a0175cc46a0355d6f23a8115550dc2a33441a304581a12bdcaf67e6428b6d099da1019a4503cc28a03c82e554fd53e1d99541272c8b622e87822725d5724b9ecd5a0c1d65a0430f0c386fe80b5d53076a1a1752e0362655d1f2ed9661331e0ea3b38eb65cd4cbb3318cb955dc76655d55fb2b98e1257e8e7239b8cb27aba0bd746c79e23f9e710cdc7160cd8306045883d0cdc7160cd81da280835571ecea271e8ea5743d14632d9dbd463d18e0df91691f0e04e1f05cbf33e81167475cb37549f7d72bca5237a4b2b2528b29726ca8a8625c7b3848f0d046ca56046854170ec60e72b4a1f2879231708cede25646772a88aa619d5bb72a1988b2a88e6d170c6de17055c323d811550fcd6e3a9461b0a3861a878514f2b4914d50ed43e50e50f743d95c267784b262255c312a84ae63b50f76459a0a1299b55428da7243d95c24284b8300980362968a5204a4b672e08b663345baf79e97d96e0d86665f84a26595b7b60f99ee1079b616b6d8fa6db84a26a65ac32a3867d18dc6367e15aa70258be68225a8727589da3055a03387867d30cc05e30c415b2a18a8e056596369c83c95fdcaee85348e71d6875e23981155f2cc9239c5483495882951fc6268054df3520947d20fc1c220f4acb7588df129dca760ac82b65fd4a775f282be65845cb2118ac90d4c35276244fb361829e1728a7613e835557dc03e57855674de891e574544335b8e99194d5e2194800a7ea41af2d58b6a06b543f50f8766510410704182d9533cb2e2cd8a4a3c053cb1ad94cd4d7c92e2b38b354cdcac23808eb617b8d5a3469e666ce52774cd935e49d837a0d7956549dd3360dd935d26cc4ae26c460749d860657d50632bb906125ac96a7979c710a1c286743535f4cd93ca0df83624d753cb4f283664d659cf2e8806a1dd58df2f384c659788a263759534858f41637c4c63c59bf6112883961ccb9e10797e1612c09610080e1603cb5683e57b710495bd599c142100849211b55bf0149eb550aca3e1e5531f15f83154becbc287052f72f0844a31652d32b988b14b3c1168298cfd4afd8225fe865a6014e273888e2674781ad4a2d28a5fb52bb12495bd4acc02204b52af07997ed4a2d28a69252978389ac14a3dcb2336528b107998949fddee0a54d071638e5a341527b5b496ce3ab96c9467cebe467527717b860651352733d7a21d497da863fa525b27a89ce0b952570209485494cb9e1018c2b2f98c2948ec40271b50871f890852a0ca9e2a0832148bc09a0f34927100805a0aea10680346731dd867224952173d581693ddc1ee3dd51e72fb9a22478d1c633a51cf23291c36888fd63dc818d46fc9225b551b35cf919f3ad9739048ca560489ce111bcc7a6979c2211b517f01482020384f77026813e3dd517763d99e612b9b651dec7e21de4d2701c8d2516bca0216b517338a9a01447c0666eb50870179f71290c076290505b0149c79177cac617745ff1bc85fd03ec0fa6ed50472e8a08d1becab61be4fab1309c393e6cc7e74e4f9703197b536ccbaa5994ca38658115323d952045454b2b98549318ca166374b0f25c9d752b2cabe7bd4a731ae8ca121bc27221b4a6b1b7843d298caea2b88799290cbb27f3838526cc9b244ca1b526cc06622181ee05b41cf255a186257414f0e78306053a11600e81ce20f490b24093e9053c39e0078042053883d177c906177488f19495e10b7ca5604382dd0ecc8ba257878622f435b0618f663d441bb1b581ba826433733e8359045c3b204592164219f5222381160cd99f2421890a4b389b284a8d1a45f49b384a8a223b189b24ae91c23a190b24308a622fa925926ce1ca5d989020d991bd0cdc3364bb498f00f92bd0ecd2a6263890a045888e0ec865e4bd43b32429086045888e72f8e2a0ec8f960da865e467498f2238d9224292ae04590720dc9f75) (ReplayFast.packedGroup 6 0x653813e11683ae6cf806a2e892266f8816a3d69026574957e1df83720cf9e666c985221cf8a6a36642372208b9a66a418b60f98fa0498b1206282366d8832a6d4896208581e20c5994e024851e7af9b3d147c64a60f87e2147464b0c5996e15fa135147d83e63e979e5e899ee2bd8b4a12284923369a9a35f8aee7d58aaa722432b63e818a08d9b6260f864a22094220ca9b3d11cc14204f941e6a6423760f80520498b122ed88625989a9a696814202582366d48962254821607888c6653818e3da8f56588848a124980e4be99ed08dcbb62189a9a60f8126080823624588824f79b3e43599ee2bd8492573851e581423760f82022ed966269680962189a9a050838e014816a3d68f524098f4608d9b3e26d832b0ca9fc108dd83e1d487de1dc8f121dd80e203782362ea8af6660857e6dd418b60f98fa0498b126db949607884726d4895208588c60c5994e215818a2229b3e09c9525062db6204f983e0248052049816a3d68f524098f463d98bba0629b3e0d990d66de9059215c12660f9496085994e2c4895223188562228dba6cf485704f983e02481e2014816a3d48f6606344736db888611c9b62192c7e65b54473049926e23e9b6e11c864a12284ae12899ee6a692fa1358156759464b221812652581e2014817a3d68c9640990466cf90d62ef99ee5988ba621598b911cdb6e221864a11c96d61f7960a6cf84ae43599ed11cdb6e221812652581e2014848a11c817a12e8f5a67b8c964098ba662e90461009b3e6968bbe59854972c489626d4820222193e150ec8862209b6e5959b3d509c1ea65353bf221888a6d4922f2039b3d428db725999a592bdd83e67b9b7a1008bb65989a5921ccdc602e44736a69b6e122814213284724358fea6cf8f5e22296d911fc4f665343bf0ae82490c3c59a48b419b6a684a263e412711f88724ef847e1bd847e4ef9e8e4288af6231848a0cb8302192830e1bf9d52076847a2a29cd26539a9a0a6a0320519cc63f98fea3258f720668002024809a60f9a5a10f81266d883be71299ed508c88622096b9507c4d665353bf4ef847e14290a14efc47e428850667c9275428d79e5e88d7e4285347157831537cd94e07a98f9169c48a14a447f16982f6777847d28dc22e012447f16982f628d8af66fa81164b983160c89f564289a72094804a067815b11f815928dc5a60bd8a361429f564284a3728d93f25b081da7db837653a4a3728d82f67d585224284a3728d8af72569b525be93f2241970d28dc2f652748571009a5917aca8a84b45a716999f228d8af672d85a667c8a362bd885617a8df20d8934537cd4260d78df25a793d137cc03e41c93bd17ad4227748ad2762a0ce2cc941e28297ea6cf8df250e949617b85ea6bd54975609576565543b54f954517ac6ae38285ea1808c69508cad28338b325fa9f01215c5a667c8a362bd8856508836216999f228d8af621594e253290725a954232bd94222155427525803e529542350893470da934641c94b94d1d34600f9339508d4e252548575078ad23848e727b68bc60d4a0ce2cc90ea5fa8e666cf9b622158c6a0dd851e4d8541f2b4a0ce2cc97ea5074af756794ea0d896c128dc5a65089cb616994222bd99f228d540b4eb99ed4f9c49263e4df3561959a1d9957928ddea67ef8a365499b3e453942614593e637c835e502861e80681366d89ff24f7540b7a99af60af850e7714df37a99fbe28d95266cf914e27789da5e797a237c86c66c9873e6bd84de143a05e696943a1039b614f9d4be0d7940a00f93e5509d14e7ef89de2769ea65e797a2143a05e7cb542367c851680f46131b786121d353371399a592bdc992169d9f22bd93361699ee5428ccda5589b6d169dea67ef9cda27690a25c99b6e33685a648c94221468bce57d542333685a61469ef5287cd6e7ee8a1d2bdd3362bd955a65a959d507db3e50894261d9941d65acb3a83395266cf957e72a996a6db5cab2b59e562ce85a66d8851231a49bb34689b9556d55a2bd90720d894ba53a555b2bd9f1a5b04af74cd92765328af62b59e56881837650b4af70d8836a2bd976a4d154cb49da0ce5329ea65499f01532d4ca538e0ce2b59ea65499e566cf803e88054cb525835e4ef53375569eea72aa0ce7c694ca7ef8a4a56b959256995aa4cd942d532d0720d894bb2cea0ce7ef95262929b3e52e94ca1d994e17c6cb3a83395265a79b3e41c88555aedb6e26d9b3d5a7cb3a8339fbe5498a4a6cf969e5a987665ae53571ab93557c0c8566cf46ab7c69f021aa96d17cbcc6a6d85f1b55a95ae1ab954d7c0c6ba1b1967d72adeea556a0ce2b59e3a2929f1a7c0956a56b95aa569954e72a95917c0c03e5b2836253c55f76d8813631a9b7a57d5ef787f9b617bad55a7bd90a32ce90a214885263369eea6db5ef755697266db850633657278339ea65499b3e7bd9f1a5c987667c096ed7c6d4c655f835e4f85f0332997261d986397bde0ce1469ea67badcda5498c666cf9b6265aa1fd))) (q (q (ReplayFast.packedGroup 6 0x63e8052135994e079813e21b40171339a5a025838a02c886a2f0844a63e83ca6fd80520219b3e6608752135994e079813e05a8f5a3c890260059a223fd82221029b766b285626bd4a4301b88e36db99ee1c4c4ae63e406f6dc9b6e02c886a01b9b621c490e643b8fde40988e2290983e2989a5a2b69a9a68a814263e4adb111981a12e8bd62f695b26dd9b3e1038ff66bd85726604a631339a9a3f88855290db7202c886a1c490f23d790e63f38a423cd9a59290c0b221a84ce6a698fa050805205d48e32389b7128ed8fa26dc06671648e302c886a1c490ee32599ee71398f901bdb6e6dc80b221a806e2f0844a63e88e260f981a6a6814268a8fea3d7817605c806201a81e26609b3e15f90e22058ada74c8135238d8fa6dc80b221a8052238844a2f08c7213384ba69683ca56c9bf60e28bee021840a6cf99826bd87522e885761569b7626cdaca242cff63409f2501bdb6e02c886a67b98fa019806e238da9a05088d705d82cf3d48fde78d406f67b80b26dc9b6e235983e63e8066116886a1339a5a135994e04f8f7605d9b523d6821a2088c9604da1b687d82ce01b9981235d9ee2e998fa23888d669648e301680b221a84026648fbe3d78a41235d9ee138994e04f81e6447486f68888d605a42130278211113c82211341330b38131218c05204f99527e2481f15a9ac9202ce3a11292fa4bd83ca6fd87c63648d3e0219b3e6dd8d26660464b04b809e50945a32e8a1f9147e112038447f3d180dd0efc822147432b168818b24791bd049c90a4f840b311f9b3e02c8bca0ca881e11f9b3e0ca83ae6d8818a1f198fa67b81261249a9a135994e1338e8a696412711f9b3e0ca83ae6d8818a2039b5202c92562b880821d581262e798fa01984720ef8f5a32597e21019a5a0e680a675f43bf059891e05d432b11f9b3e0ca9b8a02398fa60f805202c8bca13183ca593842611083bd0cac47e6cf80b206299ee63e983e0148bca1f1864a0ca82026d488e22028b9e6d8464b67b84922189a990cad8fa11c99ee01481663d68f523d18fde0ca994e138984a696432b2189a9a67b98fa7e28fe2100864902cc47e6cf818a1f198fa6db80b220383ae4ef9b622e5832a6e28bda606965e6a6848a09c87fb0508c766608cae0189c0d0cadb626db9b5263e99ee1fe9a5a0ca88551fec4064948fc286d432b12b80662e581ee26c832a101864b4cd9b7102cdb6e062847e6cf98fa1929b8a28e8bda023983e01480b212283ca109844235183bf09c83be6969af615a99823de853a6b240b311f9b3e63e818a1928bda0238a626e2839660f87561f181262c4886e6d4880a6d88b961fe994e70e9b724dd9a5a02c827270447fb11f9b3e6e298fa01487fa588486f11f9b3e63e818a1929b8a60f8052080888605e87fb3d68f820efc97e21b82726bd83be660464b67b84ae60f80521f181262c4864a6d4880a6d89b7a61c8fbe3d796226539c3a6309b71192d9ee12b8ba660f80525e797a208088860ca817a6dc8f5a32597e20fe9b7a1009de22ef910e2fc9a5a16b8dc61fe447f26d864a11f9b6e2d2cbce207c4c6597447f26d864a111818a1f198fa4ef847e6d488222079b622d2848a128965e6a68bd635484ce6dd96f6696898a66085726bd8dee1038d9e5754b4b4e0902e43c8ba20498b122d2871204f9b7270e994d11fc47e12284a28429a9a6d884d6653823704f823511fd38240b90f22e88b4a768814204f9b7211f9a9926dd8fa062864a26d9b6e67b81262c4979e5e88472366848a1249a9a32284d6724994e6d882366d4821a2008c2a256423707b8235366d8fa062864a26d9b6e11c99ee2ec806a1f181262c4979e5e88b4a2209b520868802208895a6d88c2a6a68d9a6dc8dba6538df24978fe136ecdba10184e26964dbb31e99c60e14d9b70e84e66539a5a101a21a3ec838530ac4be4208d7e1369bd23e44b4b01a9bfe1dd49b767b806a1f193be4e084ae40b903243c8f6205e8176050813e6a6994e26d82066d449b720884f66d887126dc464b26d864a26d983e63e806a06287c66db8ba2222938240b90324378f62290848a1289a9a1339a5a2d29b621048c292d2cbc22bdc44a6584a6b0218315290c1fe05e49b760f98fa01a818a1f199ee2ec89b66db84722909b5223884926a684d621884ce6538bb669681e66d89b7a56f48e311c88e26d8987249c8fbd238c4720498b125e797a22ed88626a688e20598f5a32599920fe84021059a5a6bd9c862ff85ae371a04d238c1e2079895a65388e213890a1290c20222099a926dd9ee60f806a222938212b8a4240c84023d89a5a5888857138994d084c21204b444f2fc844e79d45a316893e11dcca8671f46971a5813508dc7da08d432b05e9c0a768418b06298fa0498b121479b5249b943a0ca91be6db93e211c820e0c5864a01e99ee7f09b3e2ec99aa1f69b621168bb6749880623c451f08689610cac18a63e83160ca9b625f79b3e09c9f090cac12622191be4f8820e) (ReplayFast.packedGroup 5 0x2fc917e1f181ce6aa9af50eed9ee0b380b221a88a26cf98fa2ec844e6a6849226d913266442cf00580b221a9b6e0ee9b622e598fa0b388560fe881e60f84e6696840e6bd864a22d8bda6fd981a15c848a1fe9a99192c016207983e0b3807e21583fa02c9b6e63e886a08684f2136994e6a6813e1289e363fa8f5e6fe817201a922e19248570059b6e0ee9b6263e84e66968be61399a5a13c994e1369a9a31d84a270f481f0ee9b6201b9a5a02c98fa014886a207994e04f81e605a8f5a3c88f35207c4f200543bb6db801602c8bf263e82ce4be83ba00584da6a684a205080b221a805223542cf02c98fa6db886a67b84ae1139a9a05082ce26d444f13680150eed83e113881622d41cf025820a687406f139801702c886a6dc801601b8b4a60f81ce6d883ba696841263e847201490866979b3e3f288a23d59b52080816911fc052079886d0eec1ce6d8801601b8b4a60f84c602c886a1099bf663e9b3e7fc84722e699aa0798855073c01601b8b4a60f8bce1319b7202c886a11298fa0f29bf611c80520219b3e66087520739a9a0e38c7a0ee9a5a2fb809611f8fca697840a6bd85761569b766b28baa242447f0e387524088f1a3fd82222079b750eec06e00584c62f3844a0f28086660801a2d2983e63e805211c80b221a84e27219662834994e18287c602481ea6bd816a0ae847e3d641cf01b80161318bce11283ca00798fa2d2983e02c886a13584ce3ea8f926539a5a2b98e1e78581ea39b8c6615d87c66bd840a218406f67b806e073994e13593ad073d9ee0739b620ee9a5a1019b7202c886a6888fca3d598fa11c806672343bb67b83ba01b49b3054a029073c06e67b81ce4eb48e32ec807610080961f79f6a68641cf02c99ee01b83ba6969b7221a84d6653809a63e847201981ea05a8f5a3d48f223d99a2206383fa87d840223188ca60f9b52086882280681cd0eec4ce4eb419b02481f6063417702c886a61c819a3ef406f67b9b7202c886a05d806d066cf5e28e417700599ee6dc80b221a84d665384ce696809a63e847201981763d68f523d9819a6cf88a26d488ca07b818d066cc960ee406f63e9a9a11c8c7a70589b5005db7202c9b6e01b8016066848a6db8c7221a88e2111a10a59784ce6fd9b622e48bd66969b3e2f884d66dd838a1d4994e0268a421039af615c855a26c9981290c38a2f88c726868c263f290c64268d1232a401701b848a6dc9b6e290819a60f80b221a84ce69680166d88412)) (q (ReplayFast.packedGroup 3 0xb3805a1318bce31f8cd201b9b622d2983e02c886a63e847201484e6696809605d88a26d482021f9816a21e80e105dc0b221a80160b3805a1318b4a60f8bce31f8cd201b9b6263e84726cf9ff22e681fe66a406f2fc8809016c0160b380b221a99ee01683fa01b983e1399a5a1019b6274987c62059b3e11380762ec87766a690323d898fa12489b501bd9ee1009335016d9ee0b3801602c886a016983e1139a9a63e806612489b63d68c965f883862e79b3e6d8845a2059d25016d9ee00582ce02c886a016806e69680960ee9b521139a9a63e849226d81763d69b623d18bb6) (ReplayFast.packedGroup 1 0x5b041772f88bee69240b31d695c101bcbee4789a5d016c2ba08f401700582ce31f805a2d284c62f3983e334806e6d880b2104933502cc016))))) (ReplayFast.packedGroup 0 0x73cb1e))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,34291942078),(4,15410374416960),(5,67174460),(15,8812358572575),(22,9714810557305348),(27,3912760045882889),(28,4370911592198165),(44,31996872334),(45,8670640303840903),(46,2273100658525699920039),(47,9981535748639),(52,11548799724179985),(53,45154860),(58,9293627408785417),(59,6849983639559897645),(60,14868143219335),(62,13629179370631),(63,27026076295),(65,12664957903493),(68,300148331319048715717692695690),(69,105667),(70,3826349694823768708),(71,50675350),(72,8177095811617433),(73,7262018776375824),(76,7049610108670598),(77,13766483845257),(78,4439367835581750919),(82,14177053777542),(83,6697835649908356),(85,27295045803),(86,29707541643),(93,15965227896380),(96,30244141100),(98,14045642269201),(102,9505357214520329),(104,7259132839403140),(105,14321486209675),(106,50675254),(107,4620674419600751778),(108,15489718362759),(110,14250884808337),(112,6836922119429764),(114,7296518382493316),(115,15418966450752),(132,7367300248048260),(137,3500503850672786564),(138,16655125669525),(139,93843),(141,7226434788877),(142,8354461990884038),(144,2256065243031828024),(147,6836921314907270),(151,28636689032),(153,8739150377304607),(155,14663337460895),(157,2256062972603166775),(161,33461973652),(162,4186670233060145193),(164,1922197201079376878724),(165,93238),(176,66437791),(180,2263912680934764524181),(182,24736245896),(183,13833189533829),(184,29035410070),(186,129684),(193,49888915),(194,21380014731),(195,10348542382067215),(196,4511425704498656907),(197,148),(202,14045654598225),(205,34268069508),(208,10066995192540174),(210,21381065870),(211,7894102416891962),(212,34291965153),(213,25543126158),(214,9466659827618822),(235,31326309001),(236,2180758780709490466949),(237,20079519484420),(239,16041757743241),(242,15691170269828),(243,20210784423430),(244,10351841726713381),(245,20217226874374),(246,10351222039006729),(247,20217230544390),(248,13218746551952),(250,4187377981426866377),(251,8389854532038313),(253,15829951401606),(271,31320526473),(281,4602378477791957157),(282,31720032301),(283,2001149307240846345),(285,20492646372874),(287,1025164800434560570377),(289,16105367230090),(293,4620001234596689965),(318,34273848991),(327,923635650297814322180),(331,129557),(333,10774465837557287),(334,13690644608068105),(335,6696721345174053),(336,1996074709655453241476),(337,157513921144741622433232223254),(338,2338024973927742795426),(341,16655125669522),(352,48318100),(357,2002345645007969798),(360,3840053625231882),(361,25813917741),(363,8107686178672279),(365,4006810751191576243),(366,13081444705446),(367,195449),(368,17137101792406),(370,1948551218833166868),(371,3284683118814965783),(375,11689812091492881),(378,251),(383,17626462240398),(385,4473986226239861292),(388,34425111223),(389,610339731838715503605279),(390,33468274329),(392,2365785690005681306786),(396,295422652519701086927598612),(397,13285581990033),(398,30244114476),(403,7894720860140049),(404,4475465418103915048),(407,16808968735),(410,25952075406),(411,25550480554),(412,923799119578130554884),(413,3700107408772781706),(420,14588952198673),(421,13768769740937),(423,16930540704391),(426,17480565734463),(428,8949636802314815),(435,34275423914),(440,17345813475957),(445,49114783),(446,4511584128113225),(448,8988952414484130),(450,93855),(452,9016009993247269),(472,7331833062660668),(476,203),(477,11406618723912196),(478,11406963394220548),(479,11406619798702596),(482,15696548434117),(483,14595962014340),(484,34426176208),(485,15696547383940),(486,15696548432516),(488,34008024198),(489,66431689),(496,1163855207281272557227670),(498,34410429497),(499,293118359199224309131521044),(500,1951427610150745149837846),(501,66976505),(506,1550128205238847148428356),(508,558200063828146558086152),(509,7047339814490758),(513,31332601481),(516,22860613667),(523,4402417356131045948),(524,15970888681608),(527,6838846670840964),(530,23376993233476),(531,310085877799219447712748094),(535,16386830994574),(536,1371630312441518601),(537,7894725453447199),(540,603147494940973182381281447),(541,34291178679),(547,8953903049671208),(548,577126495305366597022732),(549,4421872182921302540),(555,13770111906409),(557,31730014916),(560,14937676148390),(566,26212352577),(567,1015996634260212034577),(568,2002453400643193353),(569,62496963),(570,14321487285390),(571,16383207117966),(572,16383207115918),(573,16383071587470),(585,923365399136472928774),(586,31998188233),(588,31998188177),(590,27835835019),(602,4620603775853364386),(603,8670639898856598),(611,4042416295539687455),(612,66976449),(613,11970670340647444),(614,16315023723157),(615,32936921749),(616,32808217284),(617,30254925989),(618,127701),(619,4618590962878550540),(620,53827211),(622,6867998037942250040),(623,17622442811081),(624,1000377853881888057104563226),(625,59091610),(626,1144993555721692127790242),(628,17209454057099),(647,2365785796659521099920),(649,13378874284209709),(650,17072546185793),(653,6838365628992644),(663,3680294132850376216),(666,84613),(667,122527),(668,6768205724679711),(669,6485626675287065),(670,295536007888346133676176406),(672,211),(690,1211226843013882478948514),(695,34022468292),(701,31332587685),(707,4584538968477758618),(712,12393708111573072),(714,17622441761425),(715,30256771280),(716,34418833609),(717,34418833616),(718,34418823825),(719,11566118388264),(720,34290916545),(722,62212745),(723,34008302225),(724,7011619336587609122),(729,33885083811),(736,17140317757577),(750,22279223282185),(762,50689719),(771,49888910),(775,2183831177381321289),(780,2165426927223971337),(781,213845),(784,4367733621030212258),(785,4620604802744283298),(787,66123800),(792,1182775522678407211540),(793,33347178664),(794,8739490763428382),(803,31734471363),(804,17273598334602),(807,9024618753512098),(808,59082385),(814,4367838968524921506),(817,17488628777089),(822,33885100204),(823,59091664),(827,9024753373904034),(833,4638442456233363604),(834,17212950832818),(839,7085755747341444),(840,2996169743513440806),(841,4371124198607381),(844,17413587686564),(845,4566420599288202402),(848,17625668504248),(850,14110350187659),(851,8808968439280789),(858,17419512683195),(863,4620602948528993964),(869,2153160793249573589142),(874,1182883714622579308063),(875,16040145816196),(876,22280832846357),(879,13835337014407),(891,17625670340792),(895,17488091906177),(901,17626207217324),(905,62490254),(907,300138674135202012910626620570),(909,17556949271230),(911,6874167928699929),(913,13449243308357151),(914,6849983638758520365),(915,6849983777409644604),(916,4494115958587740834),(921,4620675452684843208),(922,34426185964),(926,34291942047),(929,12393708110519885),(931,13449173917031486),(933,17626477227246),(934,17626477227198),(935,17626477223102),(936,17626476174526),(937,17557085609150),(949,66422459),(951,4295322396969738382),(955,34022474448),(965,28506688165),(967,7498148007314492438),(968,203559),(969,7048441742037636),(970,16317976498853),(971,7335878853892539431),(972,17553723327163),(973,39487557129),(974,1995876162727504056454),(977,203529),(978,207625),(981,201485),(983,207629),(985,199439),(988,207631),(989,3912966606691853),(991,201493),(993,20217230544935),(995,8316176096614425),(996,16311525660298),(997,26349670917),(998,17349448422060),(999,4511953607518947994),(1000,211743),(1002,33885083301),(1003,50672264),(1005,4474619270875348495),(1009,5316783586016496644),(1011,199463),(1015,199467),(1016,20493313791503),(1021,22280833894933),(1022,201523),(1023,16243342474285),(1024,32677140652),(1025,204601),(1026,109209),(1027,8177645701632135),(1028,15421669438041),(1029,204605),(1030,208751),(1032,201541),(1033,203589),(1034,16317982808109),(1035,207685),(1036,208709),(1038,261619953289292855430646852),(1039,215881),(1040,8739901734449167),(1041,22279761463817),(1042,7261744984531480),(1043,181069),(1044,33347178681),(1045,211791),(1046,9291426235685385),(1047,217935),(1048,34021169339),(1051,4477021452532756),(1052,13213634720287),(1054,219989),(1055,213),(1056,33885100203),(1057,7225763712521),(1058,7588219999861902358),(1059,7516303143849202714),(1060,7444245549811274778),(1061,6867784797507851290),(1062,7083676930625537058),(1063,17626478009534),(1065,208745),(1069,34291943071),(1070,220001),(1071,4494186185598529672),(1072,215929),(1074,7155734524663464994),(1075,10492233063878159),(1076,14647842317),(1077,27432946341),(1078,105147),(1080,31328406153),(1082,16455824414892),(1085,16248978067501),(1088,6838365632402564),(1089,34418830032),(1090,9024342274187465),(1091,17074569463976),(1092,34022746348),(1093,4439367835568378503),(1096,2310120247737570400922),(1097,13081444705449),(1098,10351220562611727),(1099,16105367230107),(1101,612804715951486085588665498),(1102,30255718093),(1104,605636534121101682309176),(1105,17626478013678),(1106,32002907853),(1107,34016174273),(1108,605636479971047367548990),(1109,17557488255678),(1116,9024753373902498),(1117,8390120394225709),(1118,4582213068229726239),(1123,7894720084738576),(1127,17350628015681),(1129,17557085609103),(1132,8954181138575425),(1136,1025200829231714276358),(1137,4440872982695430),(1139,1025254872427242722310),(1141,1182847685960446284344),(1143,34288006815),(1145,3912760045882895),(1147,6766068979761182),(1156,2327141174671534258206),(1157,13832683062039556),(1159,34426714860),(1160,8601641915870372),(1162,17416687291012),(1164,4620675383697983692),(1165,14316511207469),(1166,2003119356790968836),(1169,33752987833),(1170,3284682143588957721),(1171,8176613294420616),(1174,28368253576),(1177,8775229331034760),(1178,12254926890029),(1181,15418974089360),(1182,8954181155095104),(1183,59060790),(1184,8739491302920748),(1186,4185192348230111782),(1187,4547983230514599084),(1189,4186037739807864891),(1190,14940098106510),(1195,2995179355451432461),(1196,7048439057683078),(1198,6765372366408205),(1199,3429010235613804040),(1203,2365496931657792978082),(1204,17413998744772),(1205,31863167139),(1208,41461790),(1210,52784793),(1222,8916931445363899),(1223,125605),(1225,7892865466310696),(1231,13217264878124),(1233,94899),(1236,3970004594207298694),(1237,1718398549105181473808),(1239,34418826957),(1243,2346092744527199895056),(1248,22279759104525),(1250,11971292036370964),(1251,66928273),(1253,12664283625497),(1256,15489719178436),(1262,4602202074095644322),(1264,3876132708717076),(1265,2688657583746099768),(1266,1173569424516829970999),(1273,9016003412645413),(1282,9018903611078701),(1283,1838984329988415503),(1285,9541847003204100),(1286,30256765585),(1290,8776605868591748),(1295,17557086395582),(1296,17626477228734),(1297,49102489),(1304,11840176543775),(1308,65631907),(1309,9024754719489166),(1310,59078292),(1311,17626208522433),(1312,1121344577336142238944393),(1313,16315023723140),(1314,17475185998945),(1316,6795940444041697372),(1318,6874167941038105),(1319,27833745050),(1324,59078297),(1328,29039080084),(1331,8954178075467968),(1334,33200091784),(1337,5921439236297348),(1345,8881872276617337),(1346,8918857740798613),(1347,2345768479916733255710),(1352,9024616615481512),(1353,28507738309),(1355,59063956),(1357,23376050819604),(1358,58753567),(1360,2328567203056293861530),(1362,7754814358917828),(1364,605636534014242895994942),(1365,8910455272938057),(1367,112779),(1368,8881882354735712),(1369,7189176131035688),(1371,13378667591008827),(1389,41759377),(1394,2346201177255962234911),(1398,16455287541928),(1404,17073757835401),(1406,9024756732232866),(1413,8600679573182632),(1416,9432437393461764),(1417,30244100126),(1418,4403726887793809570),(1422,7930528442400812),(1423,14869359047304),(1424,13217236532761),(1425,3970641080187719812),(1426,55918233),(1434,7504533933577),(1435,4758338403678032390),(1436,17350254254764),(1437,10381453501928454),(1438,6777890861017760281),(1440,30253357703),(1441,2291601445794934246038),(1444,33347719848),(1463,17626474052791),(1474,17626474054331),(1482,125625),(1489,7857544456337449),(1490,31733925933),(1491,15332508194341),(1492,2069391583973744081453),(1497,4406374609231892),(1498,66974433),(1501,129675),(1517,3699312110344713),(1522,2365749202912829068938),(1524,9024756743525032),(1533,67238585),(1536,1921998196476869644842),(1539,31870261420),(1553,57767445),(1568,49888918),(1570,17626207205579),(1571,9330740770671108),(1577,14389802781321),(1591,4277026867214125733),(1601,67207863),(1620,9329083434669060),(1621,34284602040),(1624,30646816933),(1640,11440145759998980),(1646,9024343482921113),(1647,223),(1651,17549418652825),(1660,153),(1661,20217629527567),(1663,16930540704406),(1664,17411173078170),(1668,1163494918183321801921668),(1672,20218434833935),(1674,20493313791498),(1676,2346201817042747686455),(1687,20218434833929),(1688,8701967509033095),(1691,9504111942439942),(1692,133),(1695,6768202503454263),(1697,16386434642598),(1705,970258039749507813892),(1706,16042568028345),(1712,17209580414122),(1717,8989431160199842),(1718,9023439901849645),(1726,1097585026607238968054920),(1727,65367705),(1730,8668436978551961),(1731,94885),(1742,6777926045398510136),(1759,34276210354),(1760,8315214003984916),(1761,41757841),(1762,28507736741),(1763,14044990863981),(1769,8177095001846408),(1770,4566173758381447842),(1771,2996169749554024996),(1772,4566173758384342178),(1773,34426185931),(1774,12885122160547343),(1775,34418825929),(1776,7260500635446289),(1777,15489718391438),(1778,16383207117454),(1779,27836912270),(1781,4547519636010188313),(1782,188203),(1783,13353362459780),(1784,41757838),(1785,16383207119502),(1786,41755271),(1787,30256763537),(1788,217929),(1789,26486067365),(1792,17480550768191),(1793,11840168155167),(1797,18499777877514),(1798,4473632454073138713),(1799,201515),(1800,4295322534408691854),(1801,31733162189),(1802,8354875116201114),(1803,17626202222800),(1804,4439367835568381575),(1805,9024618899032796),(1808,1172930283235279708896793),(1809,17349448419500),(1812,4294759441364491396),(1813,34426181787),(1815,33885114028),(1816,17626478008540),(1817,8178677569393288),(1818,20285677914628),(1819,2003119425784651268),(1820,34426189044),(1821,33347178691),(1822,4602414281189851326),(1824,8989158842413240),(1825,33348244135),(1826,2310120247737564354731),(1828,16317984118956),(1829,17074301029544),(1830,34425663201),(1831,34426681015),(1832,34274623129),(1833,7895069034315793),(1835,9024343486091465),(1836,2365785690349556040866),(1837,66450145),(1838,6849983639568040508),(1839,17556010027170),(1840,17137095488148),(1842,196477),(1843,8313696806793753),(1845,8950050333473947),(1846,65389249),(1847,213885),(1848,8177645703238280),(1849,67236577),(1850,13449243308617247),(1851,14175558733328),(1852,54368969),(1853,26267918565943),(1854,29175936695),(1855,211839),(1856,112799),(1857,33468265108),(1858,50687647),(1859,1211282345517047767194274),(1860,2365785584796439774370),(1861,7048439326118534),(1862,3665026476184084),(1863,31870783655),(1864,16317849112744),(1865,16455825723560),(1866,17626208790753),(1867,16455825725612),(1869,8876924474278424),(1870,17349179200172),(1871,27836909713),(1872,8954168253661720),(1873,16383071558791),(1874,605636533943530016765972),(1875,8988952682919586),(1877,16385488820934),(1878,34284603067),(1879,34426156729),(1880,8777913827689634),(1882,34022468244),(1883,14320815146638),(1884,16240926607489),(1885,8914521555547285),(1886,112827),(1888,14587881891905),(1889,48312968),(1891,8954173622370880),(1892,8876374710583824),(1893,34016178369),(1894,6019629290723229201),(1895,8177644760814215),(1897,66401428),(1898,66401433),(1899,2051487103507484191878),(1900,64072345),(1901,115359),(1902,6693912584157196),(1903,8989020060222626),(1904,7444104398663094806),(1906,129695),(1907,66418324),(1909,8881872275030081),(1910,13449243309403679),(1911,115354),(1913,8950044011315728),(1914,13837351070865),(1915,4440864526978569),(1916,67224272),(1917,1182883853432964804127),(1918,8811378329097355),(1919,16383071298190),(1920,13353360888966),(1921,28639315078),(1922,9024618767175896),(1923,7894725432455697),(1924,17625670316183),(1926,34418833561),(1927,8385584908761133),(1928,7894718998413855),(1929,32797451427),(1930,3027142627266276913689),(1931,2365369486836025825865),(1932,8739897837666894),(1934,34418833624),(1935,23380216818196),(1936,17625667169945),(1937,26268053304887),(1938,17626208514231),(1939,17553716247736),(1940,620167079206041196209210530),(1941,34290909916),(1942,34021169307),(1943,8918925657080994),(1944,7083486392946823),(1946,13421542163009),(1947,59087561),(1948,8880506338050093),(1950,8390198668926665),(1951,406647532196763038366969139780),(1952,8174200027107852),(1953,109210),(1954,66940575),(1955,49102481),(1956,1792258112351080090756),(1957,23127193644),(1958,128660),(1959,8880500969331224),(1960,6871830673523224),(1961,67224265),(1962,49888921),(1963,8989433856361634),(1964,3507191623460580272700),(1965,4229629176991238),(1966,17074301029576),(1968,2310249455769659924),(1969,109215),(1970,59093200),(1971,6485628802854957),(1972,15414394389017),(1973,27955367951),(1974,34291968225),(1975,15829951401609),(1976,6836922120737924),(1979,4510276845343252),(1980,6019629290724015633),(1982,7226149638835332),(1983,59085457),(1985,17350253728940),(1987,34284612289),(1988,27971127435),(1989,2365749485080650286242),(1991,1182883750152150728217),(1992,15691170269833),(1994,78469),(1997,17280321821380),(1999,9059734420046016),(2000,30256767177),(2001,34426684063),(2002,24206461151824),(2004,109243),(2005,129690),(2007,66437845),(2008,17074570515112),(2009,34022437505),(2011,41759374),(2014,53821076),(2015,17626477228782),(2018,9293627406424585),(2019,19661703626254),(2020,17484845742713),(2021,16247379040923),(2025,8706511870202504),(2026,8883534305493544),(2027,44380808),(2029,16180409634984),(2030,17140329846928),(2031,67224280),(2033,67224217),(2036,15829951401605),(2037,13975077886396932),(2040,34418826897),(2041,8178677567555720),(2042,8989158838207160),(2043,17626477227201),(2047,17622442811593),(2048,2310249382204698132),(2049,17622442807953),(2050,5378642594998538279),(2052,34426180325),(2053,17626208522424),(2054,16040818209448),(2055,2310319755110411801),(2056,34426185876),(2057,2310249386641485844),(2058,105114),(2060,20486200251919),(2063,15414409109600),(2064,1913047708652016644),(2065,8883534312603777),(2066,8213862748890262),(2067,4439755275993715350),(2068,4545197467452587033),(2069,57767572),(2070,8952251372601934),(2072,6056748940984852495),(2073,34418825873),(2075,8954167179932176),(2076,34284602015),(2078,49888913),(2085,15969947823752),(2086,25550470798),(2087,605636407174237379394619),(2088,2347302953352272394432),(2090,17626476960958),(2091,6849983638758520891),(2093,17074032593096),(2096,49903274),(2097,4620674419198098594),(2098,7188076619407896),(2099,67224277),(2100,16036109831814),(2101,18500448966159),(2102,17074300997799),(2103,67238636),(2105,9019859906361356),(2107,34560130752),(2108,16039740004489),(2109,49901215),(2111,4277626100917557416),(2112,65355417),(2114,31317904009),(2115,3104046132817582110),(2116,18224093612548),(2117,3356741605425482884),(2118,5922471102452356),(2119,33603536538),(2120,8954181163483768),(2124,34426185948),(2125,67238644),(2126,67238649),(2130,34426185883),(2132,129787),(2133,8811239545844887),(2134,59089049),(2136,15419375165471),(2138,129723),(2141,34426678943),(2142,31733160643),(2143,105119),(2144,17556947698329),(2147,34022480065),(2148,34016176833),(2150,50675345),(2151,8317005546682424),(2153,17412108402321),(2154,34016166553),(2155,25953123993),(2156,17553723334289),(2158,24869412489),(2159,6062586482432542),(2162,21),(2164,17626478013599),(2165,5992631518648840),(2166,3752846776486359593),(2167,6977933679333511),(2169,8742042120313000),(2170,5851883828957705),(2171,91813),(2172,8174058293451307),(2177,8883525440799248),(2178,8737565267231276),(2180,7048441743351945),(2181,8883530000286272),(2184,34274628767),(2186,25549696675),(2187,61971140),(2188,8776879538801800),(2189,6765380030988831)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25929,get4 s25929 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25929 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x234c7d65f4433318396b223488ce0cc476b685998a4ae989d0ccd6c22c58b1a2bc80ca2ed8c1a3898c9a0268bee467975e61e97da666805204f8c7a3588e7e1c58ce60cc956a43f90fa0d98f463d580de05a876a40e4d635b08bb67638dfe3758d62383cae684c4d633358c8271c43334a8929e5b48ce61c391721c590fe0a5967e55a90ca3588282383833229e519f10097fa4ae97ad24ccbb624c9dfe83f517764a991e1249859445da526d68406679460f23296b10b5c0a60b2860e0b59dad3cec01a3ce4e8b3a291b143bc0c632550c76f69bb9428cc724714fc32809a613d8c20a6d14e8b3678df363a81e664e4d9f08081f661640a30289115366c6522234a430258a41344d0263fd4c97431985a07c97ad194c6ee1944c9334883be3a54c4b62798d210297ad309c8f62574bbf43b989d28fca3e2948f152d0cd6e7df8b0b13b8e99242d7065a88ec25be481f2a39f951b9c21a3c446236919ae61039b41171c8be708452349c8135146c6e63618c49032c01614680ca1098521032c0ca145801614680ca18885c62078879171c5162ef40cb005851a188881e171887a13384e6137850603292720358c962b8487b331876313984de82a45c7188881e14680162ef864a1718aea1398b09171c62220780161928bbe14685c613984de138850651d8761148c4ce37c451b188890a146887a14885266c38316021857e0f289b72f08ded21ec51a18889b6242862221e8506489487b146890a188887a2d08d6e0c5857e309873e312c5ea3a64c277fa8dee2948bc25764b43188887a136851a366881e242801630982cd21ec90a0058622146881e36685066c38b420358ba60b38c4a058a19e21e989e103a10a63b4c4b5c196fa3ac970121ec162867887a102989d309c5066c380d64288fc2309840a8428ae35fe983212897ad146c90a188801614685221499b0e6fd881e7ea874e88b864a1b985c667c829686785da344451b24286220058ae2146844a11080d6207847236785c62ba9d0211c8c9267c8c49367c16263c98ee8398ca65ce4ae30058622207890a2b884da7ea8d9e309c5060359b0e6fd919e428840e3f047632569bf61d84ae3242850e2428622005881e1928ae22ba8b0b1bb85063a79bf67cd4ae32428016188881e19284727ea85c62b88b0a00586ee1418ea20359b0e6fd89da28081628679686627840e63b49b711284423a2490b18880162ef89b68378cc63098d6e0e584ee24249b70058bbe188881e26d46230058df2136801637c86223d884d282a85068378cc53d8c01637c84d282a80d645d8f623a097368378cc614592725224c770de94f9188c0162ef86228378649188c0161418df21348c761884ec74d08e370db942d344d4f653a8ec653c4c930aa837a80f40cb14384de38d92722e980ca0b34c4b53ca03e3b194f5188d70a32440b331286222e1875e72f80b130fc4f213aa0a9188cc3e312862213b9cb1032c0ca3449d3653a527b8769ae549cc63e1d3526f1898d2146fd1be60a525f4b9929e3b0930d348d25e3489a35497d25e100a1ea670525f5f683fe604525769499e61009835494d3064b98ece4a7522f7db871a13f52276fda22d434c6263a5ce964349aea0ff99dd478d91e100992546fd9da1009a4546cd82a5eb81ee5f04f1b3c69835467db5645fda8a12898ed44cd11e6cb87e6609511f1f687de60b510f22190ee07b90f364f840664750ef61e840663b50d34348e95439d0e667797da10899c1439d0e6105841a60b50e76ba841e60450d3103840667050c707a81fe5f04e8b4c78ded1d8c7626d18e8a63c4c773a7815231d50a36859a4e62790d26904fc369d98d26bb90d26b84fbf07997d93c4cf124a24f83650985a12b991d3d8d9d26c78f5b12b98e106bc70e13781ae0fd4f133c4840610497d93c6d7fa3f897c13c4d9de60b84026924eb76cb98261049a413a5da4a662841a68d4c933248e9d3a2c8826cc4df31329d71379db4667684ae63a488762781ee64947631d8888621f98e5242ce9a33b8bc22f5890a37b4dc74fc9d924f34dbb1909275367cbc24434d9b26a9b89354dee26f84d474098db1344d4fa032940532bd2a64c48ec24bb4cab3ac837a53d4c9701fa11931dca8a0c84c2b57195de3b395e5309d2a64c28ece4bb4bbf37f921e202c80a2e4cb925cb8ece5ce45c75bf96fa3b1970111fd102171417b04f847d05cc172001817902bc1de02b9c312e9d4062e5d4023ac93f12e4ced27754ae32798a9a3a54adb4f394063ad9401298c6ee82a42cf57982ce5774a4301480e11c3c70e5b74a3b27589da3059d1128dd27a46791b23b2974126dccc617a9f7d242c5727a648d75f48dfd21ed7ae60c888a609487327588f521bdfc67a98135215cd367588dfa2758c15207dc5639a857e769480b88596c102bc0ae07747fb4fc93fe3ae9405192e1227e495065d0447350093f23b193fd113c9d637a43bb3f7a0090e1c3f228d42cf3ac95e908fcbfe3798871) (ReplayFast.packedGroup 6 0x3280722ed90ea142850618b84c631f84f232480aa2429279113c0ca01c8dfe145888e7d887fa13c844e0b2c2ca07a8bbd052c2f673540ab1d6875e75b407302a80ca01c8c8a12f814a264970a121815280a9081052c07202a84d227c40ab02a814a1458cc502ac07203284be32280aa052864a1488cd1113cb4a325414b01c80ca12f88f502ac07203284d638984be02a8c8a0e7852a37f8cc618b814a1108452113414b3508149113cb8238980ca1178e8a0b88cbe228844e6ec9d623769fe630587b6257467715d857280845634438289148c62635044c32bb9319052c85637b40ab01c80ca02a84c22ed8af502ac952145807202a895203284d63898bb632284be334845a0e784d20528b822e38c3a148414b01c80ca12f80aa11684d21358c8a72488066f989522ed8cd2319888e1fe88161c392d221686761588b1a49e88260528e825cd4953032895212f8071242c90a331891e33a4953032807233188f732288d37d5a16a44b40ab02a80ca2ed8072322839e12f84d67248cd23898b822e38e5230e8bfa234895222688f6145895d254c07214584d649b8e8a4de48d301c839e0328c8a02a84be2ed8cd22e084d63898e5204c8c2634840ab37f80ca01c8c8a12f84d6724850e02a8c662518a6102ace8a08787f901cc07214389e501cc0ca02a88d22f380723319f7e2aa8d6e80a9231234e13a01c476b1318bce0f28d3e021a0211c3cae662292d1188ca2a4a9407328e851628e807208588e603280aa2f3839637f84ea831407302a8a3a1458e260328b4a1318bce0e58dfe202870e45c8e3a451851227689fa1198d7a0f29bf61da88d232c885e008808620d8eb61558952188857619182aa7a08caa6d3997601c9abd188cc4a1888cab44788825b54a3b27980aa14380ca2d284c62f3839637f880a427914613a8d7a3608e266ec8a3a3a282cd298cc961fe49e703280aa131813b2f3996102ac0aa14480aa143813a13a89e627ce0aa4278809279c13a13a80aa14080d614386437879c0214f444f32c8cbe6ec9d621138c1518bdde64fc42e37088a3a2a1864104ec2e213f8e2602a850e032862e1f5871649480b236e8139190caa270d462f02a85020b8850e331862e49d8a621909e4266e922e27989f235a8d7d298c45a7eb462f02a82e21438cc618b8a612e0cd2a3854a636f88d3e78442e313f80aa1438dfe1c5880a45189da28082e128eccd63219c210b8c2e249d42cf4f393fe3b493f104ecd6e1178d4237e8b8228e40ab02a851602a813a3668a620b38caa18f9dca4c94cab02a813a3668a62183c60e0b34b9367798ee1249a8914fc53e674460f1d386ea7d9932504ec0aa14580aa04e90d204e80aa189860d24ccba632a8c75183cd2202a80ca1d38932183927924cc4ea201482769499e60ff9af1183cb1e4fc81fa24c413b02a813a3c48e961cf882613f413b02a80ca7258b6a04e850674e413b03280aa5f4813a57c8c6614180d68799e1e48d892a1fe814a5c388ca24c873e1834b1b6b79a3e0ff99d124cc74e13a8206616414b2449e325c6413b4958d221cf860e5d19c962fd8c6614184fe035a1e624a92368069f562a7813a05248f353c8eba53e460f2c787fa5cd820676e41cf3309d0d02ac0aa13a8b1a073876a02a860e0838d223398f11183c4ea4278dfe1da80ca14a8cca18388f23248b923c4a1ba0ba48f31cb9b15183c0ca3308cca32d88fa239860e24c88f233acdfe497890a2468aee5b98c3a2c5cd367c541cf02a84ea0738b162c6ccc682a88092c5c76a2c588f1073c50a08580d607392352c5c4ea4278dfe1da80ca14a8cca2c58b1a2e4cc263244b1b3648e3a6c591be6d2927a3a0a1ba0eb8dd65aa997675a9b2a6d396be1d98d252c5d3ce5b08933247890923ccf123a5882786e83150b2d0f264940ab032876a02a975a649975664a994664791e231e83fe10197c264b993e23c8c667258dfe209a04a1c382ca19148f3375994a2eb985a1248142019a0411dacc2a04c87d60ccd5c65778ed2578413357195de3b095e902ac76a0cc8f123a59116086828a2328b1e5c3831677f88f202a81310ccc76a14280d60cc8e2603289322c5821a48d9e1e2328b192c5cd220328bb61428ce64948cc63348b162e44ce72348dfe309cdd684d4b1b816970e2348ece5c5476b38980ca14a876a2ef81ea183c60e3308dc51dac0ca14a848a3898bb6183876a2018ce62c648072ed88063094ce707b888663d98ae2fb88ca31e8fe26f68ce91dac0ca389852a2ed8c96183cdc64fc91927439de50ccc3323c4860e08681ce0a2460f2ef81ea4f343330cc860e07a98f5183c0ca0cc81e214a81e22ed876a201860e309c3be208889a309460f23c860e2c6c1ea63a476b0788e8a2c6876a3ef98792c6d2ae627476b5b0848a2fb84025fe8f1a31e8fee4068ce633a8e7e2319d8e33289590ccd3ce0cc99e66a492ba63d433303293ce142893203584fe204860e48da0f234883321da4b172da9cb1)) (q (ReplayFast.packedGroup 6 0x4d19b7d235c01253145c33568e023ab8d1a5249b390a3c28e170486321895ad00cc0324ac48633ae95a51dec86256a426309888920b641d70758779224c07e01e858d218ceb256b47bb2518c651dec7ba03e43a30e89e25140c6ea14046531de94c513dc706119d1de13da22110ec65253c41af11981ad0a4c1e6218423f10e823d02ac0aa0a440b33ab80b104eceae04e456325e8561223c05258848873bc947d16bc9f616b487b85e89c9215c4126a9483f6379b89209c09624941c3076811607048075a58eba5a3477b24094d5151c62619240733aa80710a0ca120a08d662598afa15187630a089660bc8a121e7908a29e8fa62339f8d1d6c75a0df87611d6c75a52a470335b870234b9d4d1d8c37a4f5475b0e093491cbd4ee0dd93f9177d04e17746e731980d618e928278b46b31c58cfa0769475016cca622440570158059185c84623f861519dd5a656a8eae56b45bf3468ac26ce85be82b44731ac8471194d4f63ab94f90efc3be53d43330cc94f1190cca655f461325288b504cc9ba04c460f7b8988117fcb5a82d45db54095ca56e45ab16a97b207a97c516ac1fe07c985d11cc47268c965914ad3da06bc1ae4d6447329c847113dc4f682645030c1883d11cda7e54a44671ae9355113d46a19794110b8c2e253c443f0d895ad0efd42e19794f10bac3be0ba942d0efc3620da93410ccc36256942eb0d883764d842e3297942d0b5d5aa00f97010b2d29a44e41af1b193a904eca163468ac275241332b09eb102ccac23468a164504017005807301c84e202c40cb44c860d02cc072139839a0b2843238980a606b813a3318072139839a0b2843238980a606b813a37f80720b2843204e84e638980b204c839a032852a3328cc232d9d620b582e22949e5237a8c1234e94810b8c07204c82ca10c80a674582e90b5c39a1398e2675885010b2c13a01c84e6137813227c8c9618b413b01c84e60e6850e389813a02981ae0328b4a14180d613384de04c853e7878e8250197361d38a820b382d631d413b04e81320b28c9611c42cb04e843e01c413b2648506035850e01c84e613384de04c80ca04ea1d614f9e1e3a090ee50140b30ef80ca2ed80722ff81320e68c5e7258a521398e260b8852a21e8cb602c9baa758844e2c5897616a82c90b8c0ca0ef80722ff9c960cc80ca0b883be01c8bfe725843f1d881323258ba50b8c07203283be2ff9c960b88333184843d0b8c0721398bfe0ef80ca2ed8c5e14181320e68e267258b826ec82e26f2833203584ce3a2923610dc1264fc43bf10d80710b2ca7e02e41330b2807204c851613789f104cc51633181320b2807213784ce14280d619d864104cc2ca1448072032851637f8cc60ef8131113c39a2ff8c5e294872d0efe01614280d613384de3508bfe3178a520cc9ece787853e1ca8e82792965a83485da03f94ad0ccca522d283ca6fd9e4a3ce42cf5d8974e5db42cb13980710a2c05e1de40b37588d3611340730ef807203282ca02c82ce494880a30a8332371846614a84c633e8cf22d084f24438116388828a32e8a1d119c2ca0b392520ef80ca01c8c7e2ed8bf233e84ee4b343330cc80b20b282ce30a880a0ef80720328c7e33e8cf22d084ee1428a8a2a8875a1b9928d0ccc2ce03280721428f990b3c0ca01c83be0b280b238484660b388d60cc97f63a5446731f84c61198b09140dfba78242cf1f583bd02cc3be0b282ce2028c3e0b282ce20280ca01c80b21448dc63a2845a1148dee140967102cc2ca0b3880a49483be03280721448cfa14080b2257967220942cf0ef8e120b280720328cfa33c87d614484f213684ee14082ce3a6875a03589da27e8d8635e853e20185fe48d8e8a22184527b3872a1669bc259445ff045895a25788a26ec88360e8845249a9ece1649261158caee0be8aad0b2c3be032807231f89921bb8cfa33c875a143851613c85063e68cd20b285fe194856211c45ff145850e032a18244285fe04d8f124c942cb0ef8992032850601c96723e684f2145850e1bb8cfa33c875a257882619482ca11c482735b9cad1d6cc7e0e58bce4b3472f34d8ac90efc07213c872e0ef80721438512140862e209875a1148c951d6ccc6035862e13b84da0328c7e3508dee43a8e621d6888e0e58b4a2158e8a33d895d223c0ca350862e31f853e7b3872a72992362578cf649788573318cae2c548270ef850e144862e201c45a325472f37f850e0ef460f6d0982a1f89b29148cb3e577444f7978d0a6ea43bf01c84f21488516032844e0ef852201c8c7e1cb90d2183863e29b9325183c0ca01c844e0ef852231f872e434860d1d6ca5273c875a37e476b62798ee5eb9086639475b35c8cfd1cbcbce131947e33445230ef844e01c80ca331876a14881323c4821a0a2850a2c780d613684ee14f872e5b0470f6a28492677452304c852a18b84c60b243bf11380ca01c8c7e2ed8bf274984f233f9cf21ea90ea3338506142862e04c85223758c960ef9bb623a4523) (ReplayFast.packedGroup 6 0x487931109dd9f209d830a4a988da4bb427709d832a2df8b621418cd600a85260f2822d0c2cca209dc44e0c299f209d91b645a9db60e091c9113c30a67c82767a891b50c2c30a2b59e560c28ad60458b0611382f672d9d7a2c3444f09d949a0dd836245b433b04587561d78aea552430b09d99f20c2918e460430b09d8376783427773699f247692ee0de919509be16245b864e46841c745b81c647c422f23580d5074c1161d5875e4e841c3070916e071c38248041c379a9e2106ec73a01c418300a80462e281c27db41330cf940d041caa62a3894222c40d7132846a004c13200481ba67c9465004c0d667c81320048516580837e0dc91ae46a946a50484f67a29ec68699452181944e586827658c401367c801204c946e0df851658040d767c801258d81324cf86261c786ee29740ab0bd949e045826d004cb420c5826a06081061bd99f20c08012580813228380d60df838246b91aa513932a1ad8d666fa9e96780a02a2e3830a067945a23e890202a945d041d9f20418012580a10e04c4183041801258081320df8382060951651495b64e1418338299f204c801258083820df81062838ab246b91aa504932a0bd9a7208ba02a5139b8651693ca27f9ee224088fa069945d041c0121d8960103cc8921174013004818203c81320d9810503cc1c64ba80f1071c1825188131060c0f2742951903cc0d60a5818242a9cfe07180f2776a19a54640f303ca16a58c41c706090aa73f829603c830204c80d607183660db9dda2e99329071d51a03ca1ae519813206ec37a4e4418303c90da04c81820de939204c81820d980f22838132035951a58281ba074418303c8012060946604c8a0e25f80d6581939243681c658281d33a19611071df2a046418304c836e546a1ae51940f314595fe0a58d6604c8a0e2ac80d61b0a09e03c89124e440f34e481320de80f267c945d03cc1322ac8a0e35980d61b0a09e247837a0db801203c8aea0419bce48f9242546946607481c64d4410767c945503cd9f25164013004823203c951a03581327bba17e58240f304c8182004c01258b81322838ab203580f258289161d986fa2c88d0e42c903e041951a0ce9466296863e79f433b0d98131041c1322ac80d6283801258b80f258289162c890aa25982f606a9cc2359946609f9dc2527961103cc0f27de951903cd24248f81320d9836e5199392296863e04180f27be40130c58132004951a060c25a51840137a58d9239f81322c48e3a3bf8182546801208c906e26e86a21f2401304c8b121c780d60049f7a582418334681322c4871e03580125828aea36487c6283818208ca05657f83660db8daa519939218d9281060cd1a3568a0e2ac89662bc9e3e41b8c625d9833a1f4906904cc0d65878182173960218e844e2d08d1a2b0831608c81323568c62308850e56c444f0c5961e1739602736844e0969469113d61e1739602736844e547835e2fe961e173963a5804bfb5878b3e4e445cf173876367c9c051b9ccf675545cf589961d113ddb658743070c181c2303413358d961e173960204c8ee276da20a06041335878ad6740844e1739602587818203586e61d8951e2d085ee04c9512357a002090823251e951504cc1822d080d672795161a18e0604c9af618095b230886391d8d76a58746e711385ce590444f173960258786e667c8ad60609e5611346e767c8ad606084f685d9452513a0ce795961a51a860609d45cf58781822fe8e067c3961a2b08eea77c863a81c9cda67c80d614686e650485ce51a944e2bf803e0bc86be357945a819892e4ca876251746e75878eea146a07273686e630485e217c951256c85264924c13710951d1b9d61e3ba9ea67c3961a18ea07273680d6304951e309960e54987666c0861e1b94c278199c19304d61e3ba851a81c80d6304951200f95ee8199249304d61e0609f0e5868eea7ef89da2b580d680082320c78aaa7fb4bfb5878ad63cc95fd08bda726fa829e08b9e912efcd1a8074a5f29796012e9ddaa58c4b8f2ae95512e0dbea7814b4341f96192cfcad650644971258b3e683849e66c4b3f12384aa6ad4b3364b993e36899492c6c90e5a64b1710498692c2cb0a61484b26484b0b12a84a66184a7729d8f8e12793952bddb9a12c9b51235c4da1358e2506fc8d653c415b056955d068c1be0684acb3778d95279d5a6279972d0cac75674f8115062c18a0ca93f12adceaa4828969272cad24538b32255486327287fa0d788625674a7f772936129bde5a7d5418b0628a6d29ec35e10e4a6388a8a6129cc30219e4a6f5b9891a5be4a630e19a11297cee61d34a3b53e906e5374a1b80f8ec60d98a19285ca164e94a2b67c94e9287d9f24d04103040900d249e06e4ff48df2ad8ab25bd47631d888dd242c35e55348ff23f890a24948ff4d288fe53b4a1b0de9361285c35e54c4a1356993fe27cc35e53c49e70d994f1272c8f253a49bb3568eae80949532868995249dbd6568490b0d9a05123fc36e50c48f7))) (q (q (ReplayFast.packedGroup 6 0x54d43432bf8ef63e89cfe42483423a3884205f8ce207147cf259827a3568afe23e892e85a93ea4ec879e7708e0a0bc86c64228f1e44690363e9915e0d08e8e233908e1fa87f236987ce0ac89861fb47f378a8db51fac9821fa465f1458a7e45388fa3bd9ea68648ad614180121979d0255f959255c86ff0589f567158896852465f76589de86a827e047942d09fdd962779cda09f811e569427f7729d963bd914e24b88fa2829ea68649cda56b959255c958e356896603399060a5827e1fc850e31a41bb14187428638886189865e6039521067c50e213415b01c9a9902fcd4234f86ae71c402b67c831609a802a4b98516140a03d00ad9f253a802a00496c24b983620dd959e4fc83166fa87ca067815900ad6c206e96c21bf959e00a80be5cb402b00a891e6bf94e9247d6c27b486ff1c2802b5b0896a567802a1bf968900ac96a56782f60a5848a5b092e61a08072247938e5cda02a00a9e465be971e4569f562af9cde5cc9562393491f5b099f224746ff1bf9eaa81e891f24794e925ad6c20d88a2902fc36a02f93f1247c3764fc491334c8011241d84655349031d78df5239c36255c48df68f98226c49b1a59a9b1d236c1520c848d73bca0d922bcf925f248933199bbe87948736bb8da26d5486715f8bd67c882d9213c5060c5826a15f83ca2f38a6d0eecfce0ee48371029a5d20bc0726db402b00a8b81201c02a29841cb00a81c9140c02a14047d300a93b90e1c02a0e147cb00a9e0111fc02a11f47a300a8d511dec02a38b411300a81111d9c02a57e41cf00a81cd1d8c02a25a475f00a9d611d5c02a33b474300a8c9d1cec02a869454b00a85491c4c02a7ab46fb00a87a11b8c02a6b546c300a91011adc02a44d422700a82251acc02a31046af00a9e5d197c02a311424f00a824d193c02a76f464300a9bdd012c02a012463f5e687425dc463b14180121d286370c29a9a63284a666c462302c861f0ad8139183de467328a25181c4b2672998e10297e5173c4aa173981e0ff97f1173c4161009a39132c4ca12a97be10598d9132d7a661a840a61d4497201968909bc26e379444f6e59a661039b0509bc26e12a84b262144376738efd045c50604580110fac02a183433b62684a6661426714184d2099432b66b84a6631430b0c2848e4f9430b67b849a625427709d99ee62584b2683427709d87126db427712a84a6646426f68184a6643426733680d5095c64256a422f1f897b504ccbe604c41d31de83667504127049843624189125be41275c3812624796f1071dfbe21c89c9060c9da27e88362288839046ce2a51c41171d18495011c4a6669404300a9dde0c582566f7403b16e829500ad07e09d822e00a81c63b2930100ac26e04581820109fe27f1802a00e8ad626f812a2d88b7209d8c5608b8b860468d561d59b9e6139b921f88606461404301081822d8811a2df81d2333404309d80420999c75010c1823238b6204583ea4ad8182323822e1c7811a09d8f024b08eaa756804208b92861a18b8609d8b620468d561d592da09b882d010c1822c4811a09d802a011804200e93164b1803e76d921108bc1c609b822e0c292c2060811a0458b7e2d88ace323892e3348506533430b06081d20c2822e0608b8609d8b620468d562df929233385063ba9b8e6e8430b08b8eaa4b0844e060422f21a8b62046802a2df8cce4a9850608b426706081161d789366f184f2239418309992a6071832a4bb830a09d811a099a0462e18b6235581161d58b7e3338f0e4c092da09b92c2288865e6e49ba221f8b2248290b21ac8182430931259e91d90cac27600a875e2ba833a59188fa09b930209d811a099a0464bb830a2888b2242b8c3673792a64c292da4ad956e4e298464a1430b0468ab22ae92dd099c5062df8b620468cd2099426f04682761b89301071c11a4c241c305889ad046c1c60708b1209b811a0c28276045832a4aa918200f835e4a491b624ba1590cac1c6070811a0c2836a2c48276045919a00f918a24b83628569169071ddca48241c309b811a77281c609b811a219811a77281c109bc11a772832a07499f209b432b1418b7e2d88cd6099c50600a8b6208bc22e14383c9046cb4e0ca8ed62bb9dca132830a045802a187811a1889e1a17382662379dca132830a09d920e47c91ea48691fa47d901238286ae213462309d8ca23c2461f0ca9dca0c28ca247685ce0998e3d181c37646e44cb13289920c2811600a90b6181832a173826647c91fe47e837e468811a55591f5099c27641c8265181ce120458b0625c875e2bb8aae42d84ca264802a00e81c221991ed173c2764bc898e48044cb0458cfa0d4430b3aa827604587562df8b8a2dc8b620c293024b09d3e465844e4bb8eba4c490b60db8ab5113d35e045430b21a830a3aa81164bb92da2b489be4ad87662d88b7209d8c564c08eaa045875600a803a7f89fc6465812a47680ce6108da622b981618783764a9430b3aa82762df8b622c486224c085063ae8cd6) (ReplayFast.packedGroup 6 0x24ea19a50b9dda4569cde26a862669c8a2639085425238d0e03d87ca012854e16245df39f803e3ac8b121c781be177a19a50b45df3598eb22ae8e021b2915228389aa53740ab39f803e4d08e3639f803e83294c64d08eb20c0801247480aa52794de53585de7d246ff0da80ed1bec36e1b8c5164d046c714590711aec1da04942b713f85be0ad448b12288ad1a4c48a224465f122886518fc48a71145071228b65004c50600446331229c5d188c48a234461f1229d2d17cc48a55845cb1229541073c1ce00445c3122980d16fc48a722452f1229d39142c48a4a3414f122814d131c48a3e443e312283e112fc48a72444bb12290e9121c48a58a44831229f0511ec48a400443f12292d510ec48a87943cb1b880110d0c48a8424333122a0f10bcc48a84542ef12296150b8c48a6fd415712281550b5c4c600442c312e80110adc4be00442af12283c90a0c48a336427f1228485070c48a33441b311e801104ec48200440ef00f802a01680ee3aa9ce676d95a655a8ebe56b40ef3aa80ee5b49fc60d894f903bc0ee4f38ada3af9cb64ff40ef3aa9ce62cf9efe8339fe228d8ad63aa8b3623e9dde0c59c5608c8c9a03b8ebe5bf96ea5c885ca5c440ef5a8969a5ac85ca5ad405b00f802a0168a4a04e99f22b58b3e7bf9cb67b2893e03b96d25a8969a5b396b276d8ac63809dde75e83160bb86aa08c81b241a953626a96b503bc13a72d81c253e94f603b86ba72d94f62cf94c62b18e022929eca24f94d62b59dde75e82ee52381b244f8a2609ec50a00441c30709db610f41c304e9cb60d880ee76d95a903bcafa2929eca24f9cb62cf8ad63809db67779d7a563957e0bb954e211868614280ed06cdcfe27040ef2b18012336a1be03b9786425413b4f3811f67c9db60ba405b00f802a016811e67c93ce4d083620b09361047c05a00a803e2b49bee2cf811e5b2973e5ba96fe2be813a5699dde85a83160bb968e08c8e0a0d894f2856900a24f97225c489662af863104ed2fe1ce411f77290720479f5e564411f2cf957e2b49bee55c92061be877206c958e0c5851208c8c6a746405b00f802a3c0805a500973a8199db60b5405b3c0805a04e811e41c9db656b413b5b299f276d8331047c13a41c811d04ecd5a2cea06641c813a76d957255a957e17b91d504ee0ce76d9591016cf024f394064ff99f2356934217b93fe881a0ce54b93c64fb403f00a851673680d201694062498a1e500802a73693fe2b5803e3378b2e4fb80b23568d1a38085060049f1e0a59cfa4ec868a18785bd00fc02a500803e79b93de73693fe3568ad6141801224b93ea1e79db64d8813a07093b20c0a05608c89c64fb850e80985f24de41c328c868a1b1977a09e413b28c850600486de1b482964ec9df6178868a18f403f00a9cda4ff93e200f80b376d9361016c0d200a9cda0168eaa7f1843a76d835e19d405b034802a01680b2047d9f276d942d02cdcda070850602c8cda2b5801276d95aa09595ae55f8e020479d7a553868a73382b609c9ec2564411f2b185c24b840b37369e6e02c96ea55c96ee06a952e1788232800907e5b840b32b58506004811e24b827e76d95aa56b958e35680b241f95922598ac2346828204e868a75e954d0a0ca2e141801208c82ae8159dc2553913e39240b33568ad6141801241f959280980b208c868a815954d09fdcda070411f736811e070ddb6569411f2b58b2e27781c23378506004811e56b959209f829673e954e1a2862109fc5e22ef890680041c304795a9016c35e00a805a85680d273694f253e81c253d405b034835e313802a034805a0d781c267c94f9070c31608c907e0968a3a1b286c60a58bea523405b736973a5cf805a5a394b227c405b3809cda23e850600482f20d794f240297222598ac207096ea25089365bf97120588059070dcda4029722141801249f8ac229386c63809cea0a0915a5c49cde44e8a265bf40d300a9cda145a1aa7728a1200a851685a9dca86a80d24ec890a52340d300a9cda3bda1924539d960349dca23e8a0a86a834209f81c20b894fa537942e24b8e46535915a458879e30d905e7668a6614b427f00a80d20d08516864914e7659dca282a1aa50193424fb9362259827b3568afa00a803e09e8e464f8915e24b9cee42241c300a80d20d0835e3bd9ea68648ad6141801209f9d02549957e07095910d0cef67a9a1aa2b585164f794b60d79d0255c40d300a8ef67a9a1aa1978342034835e52d40d300a8342197a19286a869200a8342197a1aa73689f20d0865e0d7865e0d087ce1fa9d962828ef614b90766fc80d245388fa3bd85061bf80111fad05645388fa86a8a662af835e531892e7bc94d51f3c34219790361f38abe0d780d30d0914e86a94c624b94d6034850e51247cf41a9d962828ef614bc52e343a13514be1ca2654343197914e7658a0a2738ef67a9a19286a9cda14585062c094064d093fe4fb93de356827a25987ce35f93e24ec8abe38282f21b1834241a852e)) (q (ReplayFast.packedGroup 6 0x63440ff03f824d0a6d9fa63f84a66c7428f6bb84a2634418b2bb83168549509028c8fa0499bca062407b0a6874601e80a21458c0e85f86b9028c29a02840af5598029028d9f21458a1901ec51667c807a3bd9dca286407b0288012143854202b99f201e85161d2828285f8aea0a688fe4c986ce3a540af028850e0048bb602b810f29a82ad02bc3f2028828e143810e67c807a14587461d28012830923620688220fd8ef27729f567259f6210e8a9e2a582fe2fd84fe24a80ad0fdc28285f932623f834e1a28d210fcc0a20048307322862214b428f14380123199d223bc8631043c0123bd8efa18c9c95028d9f201e874a04383f20a380121438a6a0ab8bc21138b5e2d68b560e587460c199be14583161598a1a16e8eea3be8ad62c99dde3639d7a2a782fe190827e02880ba0fd849a1c19a261039a790d2daee1039a4d043c012143828e043850e21385161d280127a784360e58012140834a021807e29d44370a68a190fdc68e63643f30a3851614383f20a683964c98a6a14043f387b850e004874a177825a162428f0a680d613585161d199f20a3433727a89e225e8465029c9d627780c101ec4ce01e80d60cd8fae004850e0cd874a17782620ab8b56213829a01e84ce14580a50cdc29a13e428f3038a19029c0a67b78a5653085660a3429b2c486c9043c2e288b40bb6d598321089aed029cf2601f80d501ec39a02e80a6004810e01e82810a3c28e10d407b0c5807a80a410f02e80a60e683167d5807b01e864102ec4e21d180ba2ff8c0e04340bb1d1850e138829a0cd839a0439c863778dc20c5a02a2a78a960bf80ba0fc87c9043c10e1388c96133850e14587461d280120fd85431be83150fdc53e439934e0cf91750cdc10e1388c96133850e14587461d280120a085c23bc884e39688d60a6853e439934e578833e2cc42e739585c9043c50e145810e19aa2120c5410f0fd8c1a0cd850e1d28012295810e6e9924e0b988a2170410f0cd810e1d280fe0e680121ce828239785411cecaea15043f70cd839a143874a00483f629580fe1ce9c862358bfe83482820b99d0620888167c4824d1cec74a133850e00480460b88b4a49343f7133801274783f619a46fb2f380860ab466b0cd874a76143f72d280450b9d25a0b994da58f89f602e43370cd86fa13e429b19a83560a683f51b3c68a75e834d13ec51628684e21d18c0d0cdc4ce14385161d1874a0048eea00286321b3839a0cd84fa7f446cf23f86ce5d447071c198be12c9ab11c1c49e12699151bfcea27268e9d1becb1200f40472e4a1f201146e366598aa1299a751b5cbc612e46cb3ba803d054c15277746bf615985212398591a3d7be10298a11a0d8aa123987519cc30a632465f18c9eb9181dcb63198ad218146533228621132c4ca34846076fb8a4676585a5011c04662f45cf2c28f81132c4ca1738605075c1d6093460f0e8890104ec05e04e45df15d865d150c6420c8451b1908aad044ca4604444870e884850e1c39a0e144f72a29ac111ac39e2da8b7a3228879119c0c201243eb22e815611a43bf6f28032714416f081816d0dbc7da01a8b9a22086710dac1a600a436722991210d2c4d61348c0d0a7c02a06fc36602a41b73878a7106acbce07041a70df80a904ecb9a1f8885502ac13a00494a206d8ad600a81aa02a94fa069938e50b41b70699d0250b413b069942e76d81a650b813a474873a02a94fa069942e04e8e7a06d94a104ec0aa53e81a650b871606f94a204e81a650b80aa53e9e8a119a17e0a5948e0a09e9e1a99b1d06fc13a069942e02a94fa1c7a07201ca17e06f413b069942e02a94fa04e829e53d868a1a3948e52886d6119429f04e81a650b80aa53e8e7a528868213d948d06dd3420e0802904ec1a650b813a77294f504ec01252881a650b80aa53e91d21a1948e888870604e9a720fa41a706d94a254e81b652881a60cb80aa53e8ad679583bd06fc2827a781be3b9882d06dc6e20db802a0a781b60a580aa53e8eea14641b706d94f202a94fa0db802a0a78eea00481a653d8ad67c39fbe5378f322768d1a523868a1af86ee7938e9a4919b2106dc29e0db9cda00a41a702a94fa06987d653c94a206d8ce20d293420daa23600a436b02a94fa1f594f22bb8eda7b69f5e8019fe28198d0e53794b65358c1e531434b069829f0da94a106dc0aa53e81a652883720d48029069c0aa26494f902ac0aa52881a650b8e7e06d8b121bf41b702a94a2069953a50b41a706e81a65239e8e02a81aa52841a769c80aa52881ba3b0a17e0bd91d206d834a1e889fe0a78296791916642e9e8653783827d2934223e81a619441b706e80aa52881b606a41bb76d802906ac3824d040ab39f80aa53d81aa47485423bc81b9150c03e2c4871e23c81bd02ac0aa06ace7e00fa17e1be942d02ac51639f803e02a81aa3b140ab5318e7e00f8eb2004854202a860e523454339f803e3ac8b121c781be38e80127a794c62ae8e0247485de194891652d8a52) (ReplayFast.packedGroup 6 0x36890e01b403f2c482d200f4067232819900cd94267898f2035820e00c983202481e604f84d21339b1e0d09a4d00cc06603599e2003882211684ce04d803257c83da0db9a4e0aa8d920cc809a2fb81b2134861a6c785566b1859e0f78fd240184066bb83fe17e4407116800e1a5406703599e26d5840603584ce019436f003807a21b882d019d9e26d58b9e63c80661ba420f0e7994263c813e338800e6d181ee232820e60c84966d5836e6cc80821149aee10686f669384320efc3be4dc4453020800e11483be4fa4497083983265098f26d181ee232806604f84ce693809a1bd83fe0639aee3da8f561259b322208169125c81643885021ae420f6509b4663c81ee04f9b46083840218b420f65086f618b400f003849660c4133024833e59d8f35003c21a6d1800e04c80d6083994263c813e07886fe69386f61369b651bfc13213380d5003c00e6d5813203599e2101c40618bc4ce69343af1f788826239f89003d8f204c99e201980d6083994204f81e213684d26d99b1e12598320869b460cf88ca0038f6a3d5816a21a88820eb4497083994204c80d61339a4e02684d26c784da6d999e263c813e07883431008496697423702691c104cc13260ca1ca65f808608d820e65081e209e85120ab857e15c82e22f09b6a21c9b3230c9b5504cc236083994263c813e078821a6d1862e69386f66d984da6a3827a13b83426c781326d546f702691cd18bc21a6d1844663c820e65081e213386fe1399a8e6d59b6618b88ca0b8836e6cc423709e86f660c821a6d183fa63c820e65083420b89b5608d9b311bdc6f66d583fa1bf46ef693840a1bb46ff2f0810e09e46f70318c1a6c380b91bbdb0e6bb46eb71b9a4d1b8c2be84480d91b7c7c614743af0eb9b311b5c37e1b3d9f202a46cb67c829d083c4d663c820e60c81e2035827a14484e20b89a4e6cc822e16e9b551afd0d66e285de25b46bb441882d1a6e0662b49d2a1b583811a3c362563468b16983e21808d062309e3914ec9ee1588d1d015c53a3de80551a1c2ae15c89b51a0c73e16146731d6872e5b1449f1279ab612c98c9127c49a127991919acf9e521462f4318fe1065c19620245df2769fa5070cc8a07043db2d78b6e31741973318eaa17a9441064c3da4f3400f064800e06545bb2f0810d162cdde28145836e29e6e3c540a323e88b6028457b835888d14fca862ba9c2114cc452169452b54394fd0b4ceea0b4452311585a50c6c6420c645033789051129c4da50f8f0d0a7c0aa00a829e0df9569125cfd63dc9a6d123d76a03b40ff03f853d119da9e5ff87e26a843f709685810f6cb1a5ac43b731f864d0e4c1ca75180490e0ceda71841af06b936e14a43735ef84aa5e9422b0e0837e08a434f10784065fc433b13580d50a6c29a0ce84b212a987d0cecf5a67441c70719ecd0c9dbae10784065fb430b6639a0a10497e50a3c30a0a384a212c9a750a3d8aa127828d0c2da7a636849a6bb42d36559b0e0b499561cf86fe13680d50b4c00a2b39e3a27686ee3a68aaa77742670d880a908ac37267c93220bd8aba380822a1a1a02a4cc86f67d4932e4fb8a0e83293c908ac37267c93220bda02a67c82664cb9cf645990ba08a83724c882f67a193ee7d28a0e380915a7379cba30d8aba4ce887e21242670dc99f21c2932108ace7e08a862e2c48e7e03b422b08a8626093822a099884e02fa18d099c22a0938eaa34f83a21d0424f08a9cda2e5422b39f87fa2c480ed034cbc212140bf02f8b1226480d102fc99202f41c7093849a1b840bf02f8d3e67c8e5a0028cb20048516188800a2ba9d02004886205640ff140999e129848d02fc00a01e8e0d002c0120028c8a188828101dde9a2bb9dce0c98a9e16f400b01e80120c5800a15fa1360a0400b1dc831601e80120a0843e7d582fa8528bc612e800a14589ca071826a072400b004828201e9f568528bc60c59dca170843e125815a00299f21498076011846602f8c5901dc02a1488b1e48d821a15e83f5002c01201e815a0a09f5685283160bf9dca10f802a2c79236258895a1ea800a28682d203f400b004828201e9f568528bc612e832a00284961dc815a0c5899e15b926a40a8c6e00a8b1e48d9c22138833a2fb896238e85c21c7882201d84a65f5822a1d38456119422b00482827d582fe10f800a0c5873e1b880fe0af80a901dc39261b98b65ea875201d8bb210083b63ec8fba3f38b5240583da14c8699002c00a01e80120c287720c585161bb86ea1b486de13b826613a847a08a81c649a8496195834d002c07a004830a0c5874e83085021458282772800a157926a196834e2c480d1140c53e126848d13ec4fa124849a65744fb65984a6656448f14f98b2123987d0cade1e0ca849a13e415b0c2867266c84a605644fb1239891125c07a00544673759c950d3c4967d9834d113c07a1d3443701190e60fdc3f6106848e1b843f70fd849a09384225e943f71b884225f543f35d488fd07ec1fa08186bd093c682)))) (q (q (q (ReplayFast.packedGroup 6 0x58fae2a099be2f3800a2ba80ae004412b06780c1044c9b213140c3028800a2ba801203088da13140c301e80c218d801102bc0ae17240c3028800a030802a04499f22ba9d02074411367c851601e80a200280c27d180720fc8011028c12a67c811200480a21cf9b0e01c8316035826a05385160fc412b145844e02899f2044802a24c80a201c99f204480121bc83f1028c01201e851614380f213684d605582760b880a204a8af6644412b14f85c5044c07a83740fb09d801103cc49e6b640c306780bf03080be03540c30098d3e03c80c238340f300987d6244860a85f81660c09d7677340c32b999be2a080d6395813685f89120098d3e163826a0358cb232f83a21d785863958a821f599be1f280c24368165030cd3e0e8880615285b20e184ee1ef858a3054027009a17e2cf86c9009c0d624480260308e5a1699dca49d9db2096862a34140c3009891205685a637f8e121d9817249da1d21c58a023a784f20d5402703580f2226892e24485a62a080c218d9db62c499be7f184c2009816602a80ee05186aa18080fe07184ea1cd85ee4109175009c9120309fc61699bbe2b99eda399876600d839a009812a5ca845d03cc792030ddb63b6891203081660c08ae666f80d639589122a08eda03081660c485a603c81763968cbe32c8366847867a680923613a84de1538552044877a06480fa1489a862cb40fb24485a6071858e1f287be03e904a17485ee28540c324485a603c8a8205d80d63958e5a32c99be2b983e218083a2163858615280c204dc85a77e40c336285a604d84ea16c87ca1ef80c211683ed04dc4fe1a781dd03cc1763b680d63958e5a32c891233f8b763028c022fc85a613b81362a9885a19e816618099fe03c86c104dc9123b684ee13c80d63958136228923629c80fe07e81ad04dc0d639599be2b989122a08aae05d8eda13b8cb233f8c062fc8c023028e5a04d92d20418b26281819a29c8165066c5a61809b0a1a282a21fd845d05dd14a24b885213c82c905cc62a0fd416f176917a14a416711c871a03f414702a835e76d956904dcade2688f0904be1d607d917502ece1202e40eb0bf8d49031d176875829223298ae627814608d40bb3b6869a0d440af0bd83f1027d9f2099407f02690a1010d89e1289a15001cad20e040030009b6613b800500cc07a3c0400f76d9365001db1e001800e00c8042001800e143937900cc0324f340430108b12001848e00380064ff807e00483fa01099f2003800602a809e1799aee1918ad62c480026d980ee0e094023b283626db93623a4a0f5027c00e001807e00493cd01fc3fa0108b12001800e03b82d2169404320b807a0009b66010803213b9b1d00cc0060009b6613c84e613699426939a8e0cf809a05180320618f6e3da8f2270790ce80c8b461a983dd010c00600393cd00cc0026d9800e13c99421369a8e05184e6693809a16983fa001940e0618be63db9b563c885220c39aed001c006650800213c9b65001c1ea63c40030019b4600080420829831000c07e0008032003842602b407f6938002003807e02780af03a85a5027c0066d1804260c80321129b561f9807e5ed98f101fc04260c80063d840630ae806d010c00200c800e01840030019b4663c820601080021389a4d000c032027983201f804263c80066d1800200382c21119a8e53983ba3d48172856886a02b409f0279a4e00c82c202e9a8d027c4e2010d8f20019b460008032338800e650813e23281ee08d9a4e0109832024859604d40430e5807e10a83bd001c03200380420b0800660c8063111836e169400700c80421338396031800601e8a6a20b9fbe27589de13580c21909ddd001c03201084ce69380960b0800200385a6110844a6bb9b560af84d613488366509b1e3f581f204c8f4a00180d9010da8e0109832018809e010983231e800e03a85a663c80520509c1605940eb0008032003807a213882e6db824e0b4937d02ec00211b814263c409f00c804260c8002110844a1099aee05d9a4e0af80960f58fd63d2806202a80da03a825e01787c63c59b31018c1fe63c404300c844663c800e0db85a601f80020e5978a5e3831615f9b6a0189942084809e539a1ba0898a56208880201082c621c9f56281882e7cf95e1018c14200c8fe207a8fea3d7812d000c03200383fa018994202e836e16998f20b0813e6a38fe23fa8f5e0009b4607a812f059817201a886a6299b31000cfe23fa8f5e04f88ca07b8166000859502ec03202e812e04dc2c26a3412f00c806265080ba60c857a63c40bb0fe9b0e0438bc202e406300c806260c84e21bb406313898f200c81360fe800e0db85a60b09a8e0509b4601f809e04b9a2a3fa8f5e018834a6d588166cc806a220816d018e1ba65f8062081816504dd8f20fe8032003836e16982c26a3814213880320fe800e0db85a60b09a8e027807e04b880e6cc88226d587c60d29a2a15da1ba3f99b6a351997d00cc33a00c406f6978fd63d28c7a02580e6) (ReplayFast.packedGroup 6 0x18c2e2110844a28f8061040d8f612b99e5022c1020228315040c01e41f8102045811a6e2879a36b8bd244490623848aee74080d643d84ce0c984d2144816e0a6411b2bb894670941173c587961e380be2d68621040d07e00781023c5878e2cf801605980d62cf84d217a82d1040c01e0009efe005821205999f20408a522518aea1e088ba207885a0c7825204583960b8844a6be41172ba83ea0468701040c34a0a8401f41f801d018c0160849c82059404f373845d009c7561f58eda1938291007cbca0098f161e5878a007804e02288a222a889e0188c8a054406f1408015018c15648d80be87587e618c850a18f80466aa85fe030832a74781c60fe8062031806e0ae84fa61940c76858492627406f01b98ae659820200388262eb9a963728dd22ca8015018d95e6668062662402700988a20d540b707f800d00dc04a0299af900cd8126349a365ed9ae9009c35673c835600c82fe0c084c60be87862f28026139863e02f83961908d1e20f84f202940270d580320be82fe22a83521e18bca0098b1200d83960ab8642347926604d814d00dc0320bf830213182fa2a58a9e2f288aa0d4802e1e1886a1f180be48da1d60ca850608481fa1908d1e0658d6e88c8de250f80b607184de04ba1ea03140332f288aa0d4802e06b40272f2835622a8352009802f2a68a922aa82e5009c0320d588aa0d481ae1e18bca2a78a960bf82fa0bd802614186423479e6e562821207e819635b943e08980b6137a1dd009ca962a7878622788aa009802e4b2832d00cc35622a83521e180320458e5600b803602f839604040370e784d619080363e7977e5e488ca5d540375e09796232975900bce5632c878622788aa00b803604d80be135827e0c084ce0cda15679841371ec8e561e18bca0ab842620f926627680a646981f5045c78622788aa2f2850a14181c209d821207e8c820658d6e06b8a9e0bf82fa1908d1e02d883e45d9236232832900cc8aa0d487862278bca2cf8a46003826a009850a14181c23208032040c64206b40330fe81020f9844a3149236875832a00c820239f98ae77b989d009cb3e09a8a462c08cb23958eee04583620cb84c204d8102131844a009436327889761ac88390d5c99a0c543537ff80150d3cb2a70b82810d2c5f20df9e9d0d0c5c2317433b2b48e5e005432f2bb85190aac4c216f42878018015099cbb62519029097da8a1f89a8104ed8e604e98ed095d93e1f89935089c2260d894d1093d97a6cb898a6d740bb078829e2c480ba03b42437a782560d882a108ad1e25f041a760d9b361f89b59064d7ee69087e269240cb20c80ca05541530709dce09f411f1f88155003c00e1b340b34c79111003c00e77282aa0478a19003c00e0998241003c24202c802a069822a0938192728964a096828600381524ec422b093819206e837e08a80aa840964a003815251193b502cc32e02c424f09382421b59e8a03b424f09799f20ce80a9064c6ce09382aa0d8819276d93690cec37e76d939d0ccc6d600a43132918155099c09e4d8411f0478241003c31200399f202a836209943134fd86d6099430f12e9e7a12f40070019eda2f18eda45583b6427430b2918829002c00a14c402700280250b4c00a129429f002829d0b2c00a82842c7002847105bc00a05b414b00281490b0c00a1aa42a30029e710a4c00a71e4277002a0ed09ac00a169426700293d1097c00a4e6424f00293d5090c00a4f3423700296b1089c00a5ab42130028f0d083c00a5b3420b0029501081c00a50d41fb0028f0507dc00a3c241ef0029569077c00a19141d300296c906cc00a5ad41af2a099be3e7419f6a19c65066d0f63c4819a12a834d066cf1243d830a12c8b165e941972949429064c00a19c417700296a105cdcbe0f19221059c00a3c18015055c16667c80aa2398155059ddb667c836a055415b1ed86e5055c00a5a6415335785d60909d81053c00a3c38015051c88a1f898ed028cde2028411700283960e7802503ec00a59f40af002929d00fc00a00f9dca1b240a38048dd630e86ae39b407b0dd80a900fd9f2002819633187160a7400b1458009004c59a1649a2d002c07a045800a00f8aee00480a2054848900fc00a757803d002c0ae00280a200f862623d864902bc0ae0048276055800b04580122b59fc605180fa002811375e811103ec0ae03e414773682d2051411700f80ae053800a02f81160b49cda7f1814618e4117053800a2ba80ae02f803e02883028158d4e38a854602b814e00280be2ba80a20c0803e8158d4e045855e19b40c32d69fb500fc03e03041170288e3202b8012199866204584821a0415702890da002414f02b80d5030c0c2028412b5fb9812103982d02bc50e213801201e814e29a8542043831603c8bd615c825a159868611380ae04a80a2051ddb6051414f6c384d211341472498a7a19d412b0b486da02840c31b4844d02bc4f675e40a303080a22f380ae0049a7214982ad02bc12a02880c201e8b4a)) (q (ReplayFast.packedGroup 6 0x18880bd00cc00e00498e6006987a2ec80020078f9605589462538016147841e10598ee6348de210e40237b5800d000c01e004801a3e58002035802200c826e1f780421358d9e014404300080d60178202411902641987de21fa062136810100cc012006800200880d60078f9600c806a0788216173809204f84ae22284d201099d101ac0d600381e6017c4d61734053173809261e80d600084ce136989e040840200ecfc66974033000801200680222e8801e3e5803208585ce61e80d600084ce136989e48e810100cc01a00e80d5008d8e612b99d5006c0220e9807e326801a12d8ff241e801e01a989e025838a00498e601787522f3826a0fe844a11098ee634876a3cd87e22f98b9a21a8fca3f58fda40a90223d290a631b828a039966e30b909a2af8d16254402301f801a007806a6278012078803204e401b01f801e01a801a00880331128541008c012032802202d82160954023008826a110826a0fe800e058815e00c9a426499a4a68d8b9a13c84d613a8bba6949a1668f901e40b8be231e8fde437847630b865a3689a2e15a9a5500cc26a0fe800e057809600c811a64f9aea6a284f213a9b5a31e9a5e3f28fd67078f4a11d966e4a5856665e4033025826a0fe800e058815e3cd90863f28fd605099366b89c1e3d29a8213c84ea59b9b366c4997231e856611d865a6ae4023078821664d993e08b9925006c01e014807e01a801205f81e6003801a03280760268156253a096251801607d814e170847a39680da00c9dea0089a4a6958da26f889e5036cbce0e5844215c82ae1f482de077402307980525ed8021026c012007807e01a8192026802303680226ba40db02482be10280da3cf8fce68883ce6d6859a13b9b1901dc01e0798012006813e024805201f8bce01a8076055819202680226ba82be10280da3cf8fce3d99a220f5818e6d68bde2318c7e18f87d633f409b02487e210499f63f58f4a03682b20af997215c9ae101dc01e079800e004801a032807e2538946005828239690be008c442150401b00781e6003807605f807e01a821e112801a1ee8439006cbce11282ae008801a66f86fa2a0809a74980c20d084fe06a894a34f801685f8de22b282ee0b685b20a9409b2f3844a0ab802200699be2a0894e20687fe09989460058c7e0a08e5a3708de213f833a034826281385b670a83460a940733aa80721a48a4a0d3407701f8faa14486fa66f807501fc06a0078012000809a04380ca04b801604d819202581321f8814601f98ee078821664f813e134812a237840a0cf9aea061857215d8f6e65e8d126d74133007806a004810e000809a032812e005813606498e66cb8132050413704d98e66909b2e05081e25ed413701f81e208581364e090323d3815264f99261048a41054c13e168413763b966a627407f09a84da135813663d985a627809201f4137135800e04681e659a992504bc01204380ca026812e055894e00e412f043809a01a801e004819204b98e604d814300381e6135993504dc0126cb98e6032801e04cc1e2085993604f81321349b1104bc06a004810e06489a6032809a000801e1f8814663b811a085861264f96f604a840a6ba857215d824d04ac012136817a069411b00381e6135993d043c44a16e409b000801e004809a0c585ea88b82be15f91120969e9d026db0e0a3406b01a84ce10984de3ff8002007809a2f09b0e0a382be1c9917e10899f2081409b109810d022c7de5058065015c13e0509929007c01e2b8a1d601597ee01ac4261504057015801e5fe838e2b8a1d62f3801260987525eb809a601811a60e8baa340806a5f386fa15c84860fe9812032982e0858be65f0912a3f28ffa426846214d406b60e8d0200498262ea8bce1d4806a088808a262886a09184ba3e2983631e8f2d046c01e4c7a1d5026c01e87ba1d5022c012609983a078814201a99a23fd40575eb801e5fe81428758012609800e09a81620fe844a109844260b97ee6048be602297c213c84ea60d982231e859a3e18fca707902211d80564af408b003806305f8c95015c56615a97ce3fd9839007c0560c197ae13597c204f982e018826a13381e213497ee608809a2f9833e0618f6e3c8801e0f78f1204a859e1569805018c51200e402f2f38faa00b82a9015c03a14480125eb800212b97da09a84d267c818a88ba07a09040430cf835a05a401f13599f65f04013004801e01080d641f8581010c08a00ec00e1358c95004c08a09a801e00080120358ae21098442010828e018857e15a9b820159a6a12898cd004c08a09a800e007800200584ce13484da135812e046803a00481e602498f6627807f31c83fa01f91e639f88c607d895e3648c527ad98ed004c08a09a801e17399321108062004992d00ec08a09a801e00097ae60884ae5f684420189812004c56a004803904bcd9e5eb98365fb8f765f0411b37c9829018c01600781160188211045ce6a0b8808e2f68442112922a39d8e1238681f6065860d) (ReplayFast.packedGroup 6 0xe81f500dc10606090be8258d0a11f81f636f8172469402f12e839225689562c99d9d009c8a252140172d28396001801200594863c5853a009401b66f8aa6321866a3ca889a005c8320058155002c006387856600640071dc85ea194802e00280060048aee39c8e7602c974a09b856201184da13384d2135832222f839e0bf830209f8036020880e0e4895d00dc03607d8ea627e8fc221783b20124037372804d00bc512002c6522bb8e7609a84d613484ce007862206280420a685ce0cf821a000872208284ca0668dd65a4400776d800609a9cb67bf977685a860613484d6131818a0a685ce3ed90f5001c51213584d20038b022bb800600280360108a8200b818900ddf560c5805e796857e17381ea07c8035002caee1948e71001c3fa111800a0018043004865209b40070e7800676d9f5685a83160179e5a15b80320a640370dc8001005c00200580421269801005db42642849a6ab401300d80520158b02005826a23e8012214815a5a0806202f8a820f183c219086b5018c4da13588ed004c0120558036003805667c80aa243823676d868d015c0120558036003892200a4053004815600d800e24699f2003807a05d403700799f202e40170e5839e02f4013004805623e8aee01883962a080520238bda00999be1ec87ae190801621686b5009c0522f6808e09a842611284460e58aee499883a291831615f82520458cb200d84f213a819e00981f61d8403700d80ea1368065018c05623e8061019c39e177883a30586ae274401301588fa004806302f8aee11a8621015c05600388fa01980621e99b8a0438831019caee0c89a720be8056003806223e821e13580d610f81a1018c10a03d97767d5a16a0be86420bc839610f80d5015c1e223e8aee0159f420494057078826a23e87aa0188056295812208e830d018c8fa0188065015c062015843e01a84ea07681b603f8a1a00182c101ac7aa2bb9bca23a84ba1878cfa2a88bca2f1823a0c28a520b240670788056035406313584da6f240571ea8b0609a8052111844a1af89de738405309a84461128831011c95a13584da3b7404364097ba6428832047403b0298fc237d40331a882c6449816d008dace60287e26b4401f4e3a07a0bd9dde772803e85f81fa09e84d20a080f1006c30219f40171f28319004caea004877222c40132ba9c2614482e20b54003007801a008803200e991e079800e087803a0068052666838e008801e00c991e079800e04f809200499d61d480023e58042011822e2e687e2662815613984de251894e0ca80fe0a0801631e8be20cf8e5a06199ea3db90263d190ca36c80e2340995e10d855e66d4043008801e00c801a00e991e079800e144805204f809200080123e580560ca804207182be0188f3e41680de87a87c674740630248fce3d98836061998a0cf84de03f40430008bb6008801e00c801a00e991e079800e144804210f828210e83420ce80a1015cbb631f82665764053000805e0008c8a008801e00c801a00e991e079800e04f80126758f9603299da14b87de220833a05584da0a199e6396806667a8f6e2ea9fd500ec032000803a014805e0874053015805200e8032008801e004801a3e5800e05081e613384d21368bb2649992e64c994671a83d1015c03a00c80220078012015800e09a81420798162115842e649908664f4057000803a015805f32286220a088a6044405700c821d014c00200e8c8a00c802200780120068f960fe84020ea826a13384da3488f1208a9a4269484be04f886a010808a6914043251894a01b403b008849200c8002006801e45d8a820b381e6003803a0fe841e10584021c39a7603184e67478bfe7219dfe16b823e2948de235d80161f0834d00ec0220078032006917612480126a08bb23e5803a07182be844905900ec00200e886a170801a008801e00c917607984920049a822ec8f96024851e1f1825e2ed9aa900ec02200780320069176079800e12480126a08bb23e583ae48d8092015800200e9a764858f4203887c609785022ed8456005894a0d0403b07982be654905900cc022000801e004801a3e584d613884f213a832a03f8032085800e09a83fa00e84920319a826978bb271a403b0fe816205788123e599d6666998a1d48c7a0258bee4219a5e1c38fca3f48fd61158f7e70790224018f4a0718476166865a66d803a1f180ce010909a1df85f617e872a3648d16502865e39699e9010cbaa1db99ea15b824a13e403b1dd966e2ea995e15b99e900cc01a00084d613c832a138802200780123e580ca48d8bb6080800e14480725028032675998a1f7803a3488de210e8c5a02f863100ec09600e403312480c66a088822384023008985a138801e006987a6278402025802261680126398bb23e584f263d8bee71a83d5008c062007809200498e6006987a2ec8f9600880320fe86de0fe80922ec81561f898ee11586e263440330068012639800200780321f187e263b8bb674880c20d08632))) (q (ReplayFast.packedGroup 4 0x75e80f9003ceaa2b59e3a2cda0ce0c4801e00381b208d861605d400f252800d007c93e003401b007800d002c09e001c01600081ee56a80220a5800600a976a67c95a60028eca357801a0039efe2cf815655f91d64b840072c48005008c01a00380227bf8005008c156009801a00380162b58b3e55f831617a823286c8876563907e33893c2564401b1b3837607b40170018b1267c801603b4003000802e00699f206f80ed006caee00680ae0018eda0089ed900bd9f2005c1e200540231c48021006c09e000c1ee0cc920600680020f240270cc81ed006d5ae0098eaa00f9ce6006402767c80aa07b83760df8059008c0020739c61004c6c6003400b0a580aa17485e207440030028002007800767c829d000c00a001800202f801248d895a09a80d610f9f5677283160bf81d6286401b5698ebe07b400b00299f276d801700380aa0ba835e07b400b67c9db602e40030c585ea002808615f8a820e580060048aee39d8e6e66f8566094827215c8b4a1be8bce03480020fe8512109801a2ab832e0bf82f6005802600b8036055803a3b68032010804613a8466008849a19598d61cc80f9011c2fe0ad8fc211f8149010c00e13b84f216a403b25783920728cfa) (ReplayFast.packedGroup 1 0x60068001001c00267c80aa0de81b9000d9f20a7800a005976a0008006074820e00b80120038ad6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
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
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2451:=zu 47 0 [45,63,15] (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  intro h16 h56 h70 h78 h87 h88 h90 h94 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25929 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z992,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z992,Z992⟩,⟨Z1870,(zp false [3,20,39] [] 0 0 (by decide)),Z1870,Z1870⟩,bk113.2.1.1.2.2.1⟩,⟨⟨Z177,(m.conC 3 (by decide)),Z177,Z177⟩,⟨(R u88 (R u87 Z1228 87) 88),(zp true [14,19,31] [] 0 0 (by decide)),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2051,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,bk49.2.2.2.1.1⟩,⟨⟨Z366,(zp true [14,47] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R u90 Z1441 90),(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,39,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1613 87),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [27,33,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u88 Z1026 88),(zp true [11,19,41] [] 0 0 (by decide)),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1890,(zp false [3,33,51] [] 0 0 (by decide)),Z1890,Z1890⟩,(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 61 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u90 Z1281 90),(zp true [14,28,37] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2086,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2086,Z2086⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨(R Z483 u26 26),(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1459,(zp true [21,61,62] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨bk107.2.1.2.1.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨Z750,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z750,Z750⟩,⟨Z1658,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120),Z1658,Z1658⟩,⟨bk49.1.1.1.2.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1076,(zp true [11,28,37] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1956,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z1956,Z1956⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z309,(zp true [7,31] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [14,37,59] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2172,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2172,Z2172⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1521,(zp true [28,31,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R u16 Z797 16),(zp true [7,21,26] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1769,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z1769,Z1769⟩,⟨bk113.1.1.2.2.2.1,(zp false [30,39,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 48 0 (by decide)),Z139,Z139⟩,⟨Z1128,(zp true [11,37,47] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨(R Z1995 u70 70),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨(R u87 Z340 87),(zp true [11,41] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1409,(zp true [19,31,41] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨Z589,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z589,Z589⟩,⟨Z1585,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1585,Z1585⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨(R u90 Z923 90),(zp true [7,31,38] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1833,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1833,Z1833⟩,bk113.1.2.1.2.2.1,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 29 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z999,(zp true [11,14,21] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1877,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z1877,Z1877⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z183,(zb 57 4 (by decide)),Z183,Z183⟩,⟨(R u88 (R u87 Z1233 87) 88),(zp true [14,21,26] [] 0 0 (by decide)),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2058,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),Z2058,Z2058⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨Z386,(zp true [14,61] [16] 1 0 (by decide)),Z386,Z386⟩,⟨Z1446,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1446,Z1446⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1617,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1617,Z1617⟩,⟨Z2435,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 37 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u88 Z1032 88),(zp true [11,21,28] [] 0 0 (by decide)),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u90 Z1287 90),(zp true [14,28,62] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2096 u120 120),(zp false [6,51,57] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [26,28] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1468,(zp true [26,31,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R Z774 u80 80),(zp true [7,14,21] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u49 Z2505 49),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 42 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1101,(zp true [11,31,35] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1967,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z1967,Z1967⟩,bk113.2.1.2.2.2.2⟩,⟨⟨(R Z324 u23 23),(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1361,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1361,Z1361⟩,⟨Z2177,(zp false [17,20,24] [] 0 0 (by decide)),Z2177,Z2177⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,37] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1780,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1780,Z1780⟩,⟨Z2522,(zp false [33,57,63] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 48 5 (by decide)),Z160,Z160⟩,⟨(R u88 (R u87 Z1176 87) 88),(zp true [11,38,47] [] 0 0 (by decide)),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2015,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z2015,Z2015⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120)⟩,⟨⟨Z344,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z344,Z344⟩,⟨Z1419,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z607,(zp true [41,47] [32] 0 1 (by decide)),Z607,Z607⟩,⟨(R u87 Z1600 87),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.2.2.1.1.2,(zp false [24,30,51] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨(R Z958 u23 23),(zp true [7,31,59] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1843,(zp false [3,9,53] [] 0 0 (by decide)),Z1843,Z1843⟩,bk113.2.1.1.1.1,(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1009,(zp true [11,14,37] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1882,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1882,Z1882⟩,(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨Z187,(zb 59 2 (by decide)),Z187,Z187⟩,⟨(R u88 Z1241 88),(zp true [14,21,62] [] 0 0 (by decide)),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2067,(zp false [6,17,53] [] 0 0 (by decide)),Z2067,Z2067⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [19,26] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1451 90),(zp true [21,47,59] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.2.1.2.2.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(zp true [7,11,14] [] 0 0 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u16 Z1628 16),(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2456,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z2456,Z2456⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 39 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1051,(zp true [11,21,47] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zl 51 1 [50,49,59,35,19] (by decide))⟩,⟨⟨Z263,(zb 62 3 (by decide)),Z263,Z263⟩,⟨(R u90 Z1337 90),(zp true [14,31,41] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2101 u120 120),(zp false [9,20,27] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,bk43.2.2.1.2.2.2⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1505,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1505,Z1505⟩,⟨bk45.1.2.2.2.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1731,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 44 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1105,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1105,Z1105⟩,⟨Z1981,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨(R u87 Z329 87),(zp true [11,14] [32] 0 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1383,(zp true [14,47,61] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2202,(zp false [17,20,39] [] 0 0 (by decide)),Z2202,Z2202⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1572,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1572,Z1572⟩,⟨bk109.1.2.1.2.1,(zp false [20,30,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.2,(zp false [53,57,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 51 5 (by decide)),Z164,Z164⟩,⟨(R u88 (R u87 Z1180 87) 88),(zp true [11,41,59] [] 0 0 (by decide)),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2032,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z2032,Z2032⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z353,(zp true [11,61] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1423,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1423,Z1423⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 59 1 [63,51,27] (by decide))⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [47,55] [16] 0 0 (by decide)) u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1604,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zu 63 1 [62,59,47] (by decide))⟩,⟨⟨(R u87 Z967 87),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1853,(zp false [3,17,33] [] 0 0 (by decide)),Z1853,Z1853⟩,bk49.2.1.2.1.2.1,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u88 Z1021 88),(zp true [11,14,61] [] 0 0 (by decide)),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1886,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1886,Z1886⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨Z191,(zb 59 5 (by decide)),Z191,Z191⟩,⟨Z1267,(zp true [14,26,59] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2079,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2079,Z2079⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90)⟩,⟨⟨Z459,(zp true [21,28] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u90 Z1455 90),(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk43.2.2.1.1.1,(zp false [18,24,51] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u16 Z726 16),(zp true [7,11,28] [] 0 0 (by decide)),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u16 Z1637 16),(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2484 u80 80),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1067,(zp true [11,26,47] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1946,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z1946,Z1946⟩,bk49.2.2.1.1.2.2⟩,⟨⟨(R Z271 u14 14),(zp true [7,19] [32] 0 1 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u90 Z1347 90),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [28,31] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1514 u94 94),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.1.2.2.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z787 16),(zp true [7,19,38] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1753,(R (zp false [27,29] [40] 0 0 (by decide)) u94 94),Z1753,Z1753⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 47 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1115,(zp true [11,35,41] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R Z1991 u70 70),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(zu 53 1 [52,61,37] (by decide))⟩,⟨⟨Z333,(zp true [11,28] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1398,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1398,Z1398⟩,⟨Z2206,(zp false [17,20,63] [] 0 0 (by decide)),Z2206,Z2206⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R u16 Z576 16),(zp true [31,62] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1578,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1578,Z1578⟩,⟨bk45.2.2.1.1.2.1,(zp false [20,51,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨Z906,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z906,Z906⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk49.1.2.1.1.2.2,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 53 4 (by decide)),Z172,Z172⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2047,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z2047,Z2047⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87)⟩,⟨⟨(R u16 Z358 16),(zp true [14,31] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1433,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1433,Z1433⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,30,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [47,59] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1608,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨(R u87 Z979 87),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1862,(zp false [3,18,53] [] 0 0 (by decide)),Z1862,Z1862⟩,bk113.2.1.2.1.2.2,(zb 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 27 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z993,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z993,Z993⟩,⟨Z1873,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z1873,Z1873⟩,bk113.2.1.1.2.1⟩,⟨⟨Z178,(zb 54 5 (by decide)),Z178,Z178⟩,⟨(R u88 (R u87 Z1229 87) 88),(zp true [14,19,47] [] 0 0 (by decide)),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2053,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z2053,Z2053⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u90 Z1442 90),(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2241 107),(zp false [17,39,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk45.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1614,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1614,Z1614⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [27,39,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u88 Z1027 88),(zp true [11,19,47] [] 0 0 (by decide)),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨bk45.1.1.2.2.1,(zp false [3,33,63] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 7 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u90 Z1283 90),(zp true [14,28,41] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2088,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2088,Z2088⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [21,59] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1464,(zp true [26,28,31] [] 0 0 (by decide)),Z1464,Z1464⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨Z762,(zp true [7,11,59] [] 0 0 (by decide)),Z762,Z762⟩,⟨(R u88 Z1660 88),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 42 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1093,(zp true [11,28,41] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1959,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z1959,Z1959⟩,bk113.2.2.1.1.2.1⟩,⟨⟨(R Z321 u23 23),(zp true [7,35] [32] 0 1 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [14,37,62] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2173,(zp false [17,18,20] [] 0 0 (by decide)),Z2173,Z2173⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1523,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1523,Z1523⟩,⟨bk109.1.2.2.2.1,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,21,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1770,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z1770,Z1770⟩,⟨bk113.1.2.1.1.2.2,(zp false [33,51,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 48 1 (by decide)),Z141,Z141⟩,⟨(R u88 Z1134 88),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1996,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z1996,Z1996⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z341,(zp true [11,47] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1410,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1410,Z1410⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,27,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 59 1 [58,51,27] (by decide))⟩,⟨⟨Z593,(zp true [37,61] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1588,(zp true [31,47,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨(R u90 Z924 90),(zp true [7,31,41] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1837,(zp false [3,6,30] [] 0 0 (by decide)),Z1837,Z1837⟩,bk113.1.2.2.2.2.1,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 29 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(zp true [11,14,28] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1879,(zp false [3,27,33] [] 0 0 (by decide)),Z1879,Z1879⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z184,(m.conC 2 (by decide)),Z184,Z184⟩,⟨(R u88 (R u87 Z1235 87) 88),(zp true [14,21,28] [] 0 0 (by decide)),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2060,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R u88 Z389 88),(zp true [14,61] [32] 0 1 (by decide)),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1447,(zp true [21,38,59] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(zp true [59,61] [32] 0 1 (by decide)),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R u87 Z1618 87),(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u16 Z2451 16),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u16 Z2451 16),(R u16 Z2451 16)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 38 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u88 Z1033 88),(zp true [11,21,35] [] 0 0 (by decide)),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 6 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1306,(zp true [14,31,35] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R Z2098 u120 120),(zp false [6,53,57] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R u78 Z496 78),(zp true [26,37] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1471,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1471,Z1471⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R Z775 u80 80),(zp true [7,14,28] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 44 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1102,(zp true [11,31,37] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1969,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),Z1969,Z1969⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R Z325 u23 23),(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1362,(zp true [14,41,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2178,(zp false [17,20,27] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 59 0 [58,57,63] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1541 u26 26),(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.2.1.1.1.2,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,21,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1781,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z1781,Z1781⟩,⟨bk49.1.2.1.2.2.2,(zp false [39,51,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 51 0 (by decide)),Z161,Z161⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2017,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120)⟩,⟨⟨(R u87 Z345 87),(R (R (zp true [11,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1420,(zp true [19,37,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 59 1 [57,51,27] (by decide))⟩,⟨⟨Z611,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z611,Z611⟩,⟨Z1601,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [24,30,53] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨(R Z959 u23 23),(zp true [7,31,61] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1847,(zp false [3,17,20] [] 0 0 (by decide)),Z1847,Z1847⟩,bk113.1.2.2.2.2.2,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u88 Z1016 88),(zp true [11,14,41] [] 0 0 (by decide)),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1883,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1883,Z1883⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56)⟩,⟨⟨Z188,(m.conC 8 (by decide)),Z188,Z188⟩,⟨(R u88 Z1244 88),(zp true [14,26,28] [] 0 0 (by decide)),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R Z2072 u56 56),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [19,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u90 Z1452 90),(zp true [21,47,61] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,20,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [7,11,19] [] 0 0 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u16 Z1631 16),(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2478,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z2478,Z2478⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 39 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1063 u23 23),(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1939,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),Z1939,Z1939⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨(R Z268 u14 14),(zb 62 4 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u90 Z1341 90),(zp true [14,31,47] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1507,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1507,Z1507⟩,⟨bk45.1.2.2.2.1,(zp false [18,39,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u16 Z784 16),(zp true [7,14,59] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1742,(zp false [17,53] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1112,(zp true [11,31,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1983,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z1983,Z1983⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨Z330,(zp true [11,19] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1385,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1385,Z1385⟩,⟨Z2203,(zp false [17,20,51] [] 0 0 (by decide)),Z2203,Z2203⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨Z559,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z559,Z559⟩,⟨Z1573,(zp true [31,37,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.1.1.2,(zp false [20,30,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z883,(zp true [7,26,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨bk43.1.1.2.2.1.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,bk49.1.2.2.1.2.1,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 53 0 (by decide)),Z165,Z165⟩,⟨(R u88 (R u87 Z1181 87) 88),(zp true [11,41,62] [] 0 0 (by decide)),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2043,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z2043,Z2043⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z354,(zp true [11,62] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1430,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1430,Z1430⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 59 1 [51,43,27] (by decide))⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1605,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1605,Z1605⟩,⟨bk109.2.1.2.1.2,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨(R u87 Z968 87),(zp true [7,37,62] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1856,(zp false [3,17,53] [] 0 0 (by decide)),Z1856,Z1856⟩,bk49.2.1.1.2.2.2,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u88 Z1022 88),(zp true [11,19,31] [] 0 0 (by decide)),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1887,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z1887,Z1887⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨Z192,(m.conC 0 (by decide)),Z192,Z192⟩,⟨(R Z1276 u26 26),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2080,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2080,Z2080⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨Z463,(zp true [21,28] [32] 0 1 (by decide)),Z463,Z463⟩,⟨Z1456,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1456,Z1456⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨(R u16 Z729 16),(zp true [7,11,31] [] 0 0 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1638,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1638,Z1638⟩,⟨(R Z2485 u80 80),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1068 u23 23),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1949,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z1949,Z1949⟩,bk49.2.1.2.2.2.2⟩,⟨⟨(R Z272 u14 14),(zp true [7,28] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u90 Z1348 90),(zp true [14,35,59] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z512,(zp true [28,35] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R Z1515 u94 94),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z794 16),(zp true [7,19,47] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1754,(zp false [27,53] [40] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.1.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 6 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1121 u24 24),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1992 u70 70),(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨(R u87 Z334 87),(zp true [11,31] [32] 0 1 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1399,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1399,Z1399⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1579,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1579,Z1579⟩,⟨bk45.2.2.1.1.1,(zp false [20,53,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨(R Z907 u26 26),(zp true [7,28,62] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,bk113.1.2.2.1.1,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 54 0 (by decide)),Z174,Z174⟩,⟨(R u87 Z1190 87),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2048,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2048,Z2048⟩,(R u87 (zu 54 1 [50,38,22] (by decide)) 87)⟩,⟨⟨Z360,(zp true [14,35] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R Z1434 u26 26),(zp true [21,26,59] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [47,61] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1610,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1610,Z1610⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 63 1 [61,47,31] (by decide))⟩,⟨⟨Z986,(zp true [7,47,59] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1863,(zp false [3,20,27] [] 0 0 (by decide)),Z1863,Z1863⟩,bk113.2.1.2.2.1,(zb 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 28 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z997,(zp true [7,59,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1875,(zp false [3,24,30] [] 0 0 (by decide)),Z1875,Z1875⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z180,(m.conC 9 (by decide)),Z180,Z180⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2054,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2054,Z2054⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u90 Z1443 90),(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2242,(zp false [17,51,53] [] 0 0 (by decide)),Z2242,Z2242⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u87 Z1615 87),(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [27,53,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 63 1 [62,59,55,47,31] (by decide)) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 37 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1028 88),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨bk45.1.1.2.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 61 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u90 Z1284 90),(zp true [14,28,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2090,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z2090,Z2090⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [21,59] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1466,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1466,Z1466⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z772 u80 80),(zp true [7,11,61] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1669 88),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 42 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1095,(zp true [11,28,47] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1962,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z1962,Z1962⟩,bk113.2.2.1.1.1⟩,⟨⟨Z322,(zp true [7,37] [32] 0 1 (by decide)),Z322,Z322⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [14,38,47] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2175,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,61] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1528,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1528,Z1528⟩,⟨bk109.2.1.1.1.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,21,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1778,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1778,Z1778⟩,⟨bk113.1.1.1.1.1,(zp false [33,51,63] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 9 5 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 48 2 (by decide)),Z158,Z158⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [11,37,59] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2006,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z2006,Z2006⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨(R u87 Z342 87),(zp true [11,47] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1411,(zp true [19,31,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(zp false [17,27,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨Z599,(zp true [38,47] [16] 1 0 (by decide)),Z599,Z599⟩,⟨Z1591,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1591,Z1591⟩,⟨bk109.2.2.1.1.1,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zu 63 0 [61,59,31] (by decide))⟩,⟨⟨Z932,(zp true [7,31,47] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1840,(zp false [3,9,20] [] 0 0 (by decide)),Z1840,Z1840⟩,bk113.1.2.2.2.1,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1004,(zp true [11,14,31] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1880,(zp false [3,27,51] [] 0 0 (by decide)),Z1880,Z1880⟩,(m.sepC 51 (by decide))⟩,⟨⟨Z185,(zb 59 0 (by decide)),Z185,Z185⟩,⟨(R u88 Z1238 88),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2062,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),Z2062,Z2062⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R u88 Z398 88),(zp true [14,62] [32] 0 1 (by decide)),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1449,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1449,Z1449⟩,⟨bk43.2.1.2.1.1,(zp false [18,20,30] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk109.2.2.2.1.1⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [59,62] [32] 0 1 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1621,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1621,Z1621⟩,⟨(R u16 Z2454 16),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u16 Z2454 16),(R u16 Z2454 16)⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u88 Z1034 88),(zp true [11,21,37] [] 0 0 (by decide)),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120)⟩,⟨⟨(R Z244 u70 70),(zb 62 1 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u90 Z1335 90),(zp true [14,31,37] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2099 u120 120),(zp false [9,17,20] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [26,41] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1477,(zp true [26,31,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.2.1.1.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z776,(zp true [7,14,31] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1103,(zp true [11,31,38] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1972,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),Z1972,Z1972⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R Z326 u23 23),(zp true [7,59] [32] 0 1 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1365,(zp true [14,41,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2179,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2179,Z2179⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk109.1.2.2.1.1,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,26,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1782,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.1,(zp false [39,53,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 51 2 (by decide)),Z162,Z162⟩,⟨(R u88 (R u87 Z1178 87) 88),(zp true [11,41,47] [] 0 0 (by decide)),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2018,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2018,Z2018⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120)⟩,⟨⟨(R u87 Z346 87),(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1421,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1421,Z1421⟩,⟨bk107.2.1.1.1.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 59 1 [57,43,27] (by decide))⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1602,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1602,Z1602⟩,⟨bk109.2.1.2.2.1,(zp false [24,39,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 63 1 [62,61,47] (by decide))⟩,⟨⟨Z960,(zp true [7,31,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1849,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1849,Z1849⟩,bk113.1.2.1.2.1,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1018,(zp true [11,14,47] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1884,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1884,Z1884⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56)⟩,⟨⟨Z189,(zb 59 3 (by decide)),Z189,Z189⟩,⟨(R (R u88 Z1253 88) u120 120),(zp true [14,26,31] [] 0 0 (by decide)),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z2076,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1453 90),(zp true [21,47,62] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk43.2.1.1.2.2.2,(zp false [18,24,27] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk109.2.2.2.2.1⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(zp true [7,11,21] [] 0 0 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1632,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1632,Z1632⟩,⟨Z2482,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z2482,Z2482⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1064 u23 23),(zp true [11,21,59] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1943,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z1943,Z1943⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨(R Z269 u14 14),(zp true [7,11] [32] 0 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1342 90),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [26,59] [16] 1 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1509,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1509,Z1509⟩,⟨bk45.2.1.1.1.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z785 16),(zp true [7,14,61] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1743,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1743,Z1743⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 47 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1113,(zp true [11,31,61] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1986,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z1986,Z1986⟩,(R (zl 53 0 [52,55,49,61,37] (by decide)) u56 56)⟩,⟨⟨Z331,(zp true [11,21] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1388,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1388,Z1388⟩,⟨Z2204,(zp false [17,20,53] [] 0 0 (by decide)),Z2204,Z2204⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨Z565,(zp true [31,59] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1575,(zp true [31,37,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.2.1.1,(zp false [20,33,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z896,(zp true [7,28,31] [] 0 0 (by decide)),Z896,Z896⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk49.1.2.2.2.2.2,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 53 1 (by decide)),Z166,Z166⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2044,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z2044,Z2044⟩,(R (R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨(R u16 Z355 16),(zp true [14,28] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1431,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1431,Z1431⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [47,55] [32] 0 0 (by decide)) u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u87 Z1606 87),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨Z970,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z970,Z970⟩,⟨Z1858,(zp false [3,18,24] [] 0 0 (by decide)),Z1858,Z1858⟩,bk49.2.1.1.1.2.2,(zb 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 35 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1024,(zp true [11,19,35] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1888,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z1888,Z1888⟩,(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨Z193,(m.conC 1 (by decide)),Z193,Z193⟩,⟨(R Z1278 u26 26),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2082,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2082,Z2082⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨Z474,(zp true [21,47] [32] 0 1 (by decide)),Z474,Z474⟩,⟨Z1457,(zp true [21,59,61] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,27,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u16 Z730 16),(zp true [7,11,37] [] 0 0 (by decide)),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u16 Z1641 16),(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2486 u80 80),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1070 87),(zp true [11,28,31] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1953,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),Z1953,Z1953⟩,bk49.2.2.1.2.1⟩,⟨⟨(R Z273 u14 14),(zp true [7,31] [16] 0 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u90 Z1349 90),(zp true [14,35,62] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.1.1,(zp true [28,41] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1516 u94 94),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),(zp false [20,27,53] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1755,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),Z1755,Z1755⟩,⟨bk113.1.2.1.1.1,(zp false [30,33,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 47 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u88 Z1122 88),(zp true [11,35,59] [] 0 0 (by decide)),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1993 u70 70),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨Z335,(zp true [11,35] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1407,(zp true [19,28,31] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk43.2.1.1.1.1,(zp false [17,24,30] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨Z579,(zp true [37,41] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1582,(zp true [31,41,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨(R Z908 u26 26),(zp true [7,31,35] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk113.1.2.2.1.2.1,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 54 1 (by decide)),Z175,Z175⟩,⟨(R u87 Z1193 87),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94),Z2049,Z2049⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨(R u16 Z362 16),(zp true [14,37] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1437 u26 26),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [47,62] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1611,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1611,Z1611⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [27,33,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨Z989,(zp true [7,47,61] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1866,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1866,Z1866⟩,bk113.2.1.2.1.2.1,(zb 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 29 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z998,(zp true [11,14,19] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1876,(zp false [3,24,51] [] 0 0 (by decide)),Z1876,Z1876⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z182,(zb 57 3 (by decide)),Z182,Z182⟩,⟨(R u88 (R u87 Z1232 87) 88),(zp true [14,19,62] [] 0 0 (by decide)),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2056,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2056,Z2056⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u88 Z385 88),(zp true [14,59] [32] 0 1 (by decide)),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1445,(zp true [21,37,59] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,53,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk45.2.2.1.2.2.2⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u87 Z1616 87),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [27,57,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u120 120)⟩⟩,⟨⟨⟨Z35,(zb 37 3 (by decide)),Z35,Z35⟩,⟨Z1031,(zp true [11,21,26] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk45.1.1.2.2.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 61 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u90 Z1286 90),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2093,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2093,Z2093⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨(R u78 Z486 78),(zp true [26,28] [16] 1 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1467,(zp true [26,28,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨(R Z773 u80 80),(zp true [7,14,19] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 42 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1100,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1100,Z1100⟩,⟨Z1964,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z1964,Z1964⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R Z323 u23 23),(zp true [7,47] [32] 0 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2176,(zp false [17,18,53] [] 0 0 (by decide)),Z2176,Z2176⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [28,62] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1534,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1534,Z1534⟩,⟨bk109.1.2.2.1.2,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,21,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1779,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1779,Z1779⟩,⟨(R u113 Z2521 113),(zp false [33,53,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 48 4 (by decide)),Z159,Z159⟩,⟨(R u88 (R u87 Z1175 87) 88),(zp true [11,37,62] [] 0 0 (by decide)),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2012,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),Z2012,Z2012⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120)⟩,⟨⟨(R u87 Z343 87),(R (R (zp true [11,55] [16] 0 0 (by decide)) u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1413,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1413,Z1413⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,27,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 59 1 [57,63,27] (by decide))⟩,⟨⟨Z605,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z605,Z605⟩,⟨Z1599,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1599,Z1599⟩,⟨bk109.2.1.2.2.2.2,(zp false [24,30,33] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zu 63 0 [61,47,31] (by decide))⟩,⟨⟨(R Z957 u23 23),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1841,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1841,Z1841⟩,bk113.1.2.2.1.2.2,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1005,(zp true [11,14,35] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1881,(zp false [3,27,53] [] 0 0 (by decide)),Z1881,Z1881⟩,(zu 51 0 [50,59,35] (by decide))⟩,⟨⟨Z186,(zb 59 1 (by decide)),Z186,Z186⟩,⟨(R u88 Z1239 88),(zp true [14,21,59] [] 0 0 (by decide)),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2064,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2064,Z2064⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [19,26] [16] 1 0 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u90 Z1450 90),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,20,33] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [61,62] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1625,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1625,Z1625⟩,⟨(R u16 Z2455 16),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1039,(zp true [11,21,38] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨Z250,(zb 62 2 (by decide)),Z250,Z250⟩,⟨(R u90 Z1336 90),(zp true [14,31,38] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2100 u120 120),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u78 Z498 78),(zp true [26,47] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1490,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1490,Z1490⟩,⟨Z2294,(zp false [18,33,51] [] 0 0 (by decide)),Z2294,Z2294⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨(R u16 Z782 16),(zp true [7,14,47] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 44 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1104,(zp true [11,31,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1975,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),Z1975,Z1975⟩,(zu 53 0 [52,61,37] (by decide))⟩,⟨⟨Z328,(zp true [7,61] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1371,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1371,Z1371⟩,⟨Z2201,(zp false [17,20,30] [] 0 0 (by decide)),Z2201,Z2201⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [31,35,59] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.2.1,(zp false [20,30,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,26,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.1,(zp false [51,57,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 51 4 (by decide)),Z163,Z163⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2021,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z2021,Z2021⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120)⟩,⟨⟨Z348,(zp true [11,59] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1422,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1422,Z1422⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨(R Z613 u80 80),(zp true [41,61] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u87 Z1603 87),(zp true [35,41,47] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨(R Z962 u23 23),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1850,(zp false [3,17,30] [] 0 0 (by decide)),Z1850,Z1850⟩,(m.sepC 50 (by decide)),(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u88 Z1020 88),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1885,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1885,Z1885⟩,(zl 51 0 [50,49,59,35,19] (by decide))⟩,⟨⟨Z190,(zb 59 4 (by decide)),Z190,Z190⟩,⟨Z1254,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1254,Z1254⟩,⟨Z2077,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2077,Z2077⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨Z455,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),Z455,Z455⟩,⟨(R u90 Z1454 90),(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z724,(zp true [7,11,26] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u16 Z1635 16),(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R Z2483 u80 80),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1065 u23 23),(zp true [11,21,62] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1944,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1944,Z1944⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z270,(zp true [7,14] [32] 0 1 (by decide)),Z270,Z270⟩,⟨(R u90 Z1343 90),(zp true [14,31,62] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,27,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R u78 Z503 78),(zp true [26,59] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1513 u94 94),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.1.2.2.1.1,(zp false [20,24,51] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z786 16),(zp true [7,14,62] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1745,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1745,Z1745⟩,⟨bk113.1.1.2.2.1,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 47 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1114,(zp true [11,31,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1990,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Z1990,Z1990⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨(R u87 Z332 87),(zp true [11,21] [32] 0 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1394,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1394,Z1394⟩,⟨Z2205,(zp false [17,20,54] [] 0 0 (by decide)),Z2205,Z2205⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z568,(zp true [31,61] [32] 0 1 (by decide)),Z568,Z568⟩,⟨Z1576,(zp true [31,38,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u109 Z2328 109),(zp false [20,39,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨(R Z905 u26 26),(zp true [7,28,47] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk49.1.2.2.2.2.1,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 53 2 (by decide)),Z167,Z167⟩,⟨(R u88 (R u87 Z1183 87) 88),(zp true [11,47,61] [] 0 0 (by decide)),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2046,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Z2046,Z2046⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨Z357,(zp true [14,31] [16] 1 0 (by decide)),Z357,Z357⟩,⟨Z1432,(zp true [21,26,37] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨Z618,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z618,Z618⟩,⟨(R u87 Z1607 87),(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zu 63 1 [61,59,47] (by decide))⟩,⟨⟨Z971,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z971,Z971⟩,⟨Z1859,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1859,Z1859⟩,bk49.2.1.1.1.2.1,(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1025,(zp true [11,19,37] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1889,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z1889,Z1889⟩,(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 61 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1279 u26 26),(zp true [14,28,35] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2084,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2084,Z2084⟩,(R u90 (zu 57 1 [59,61,25] (by decide)) 90)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1458,(zp true [21,59,62] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R u16 Z732 16),(zp true [7,11,47] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u88 Z1656 88),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 41 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u87 Z1071 87),(zp true [11,28,35] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1955,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,bk113.2.2.1.2.1⟩,⟨⟨Z300,(zp true [7,31] [32] 0 0 (by decide)),Z300,Z300⟩,⟨(R u90 Z1353 90),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [28,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1517 u94 94),(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u16 Z796 16),(zp true [7,19,62] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1756,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1756,Z1756⟩,⟨bk113.1.1.2.2.2.2,(zp false [30,33,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 10 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u88 Z1125 88),(zp true [11,35,62] [] 0 0 (by decide)),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1994 u70 70),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨(R u87 Z336 87),(zp true [11,37] [32] 0 1 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1408,(zp true [19,28,62] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,24,51] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨(R u16 Z582 16),(zp true [37,47] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1584,(zp true [31,41,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.1.2.2.1,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨(R u90 Z920 90),(zp true [7,31,37] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨bk107.1.2.1.1.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,bk113.1.2.1.2.2.2,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 54 2 (by decide)),Z176,Z176⟩,⟨(R u87 Z1200 87),(zp true [14,19,28] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2050,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨(R u16 Z364 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u90 Z1440 90),(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1612 87),(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [27,33,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (zl 63 1 [62,61,59,55,47] (by decide)) u120 120)⟩,⟨⟨Z991,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z991,Z991⟩,⟨Z1869,(zp false [3,20,30] [] 0 0 (by decide)),Z1869,Z1869⟩,bk113.2.1.2.1.1,(zb 24 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
