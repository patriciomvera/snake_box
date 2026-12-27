import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s32195 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522845) (lf 90119) (lf 90119)) (node (lf 1008911880453030032) (lf 864778000074522648) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262142083443769540) (lf 1004380791624548364) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 8707908114877520871436) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 352293) (lf 864791194616905758) (lf 352293) (lf 352293)) (node (lf 44535523123217) (lf 1071979317867429924) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135039063399416036) (lf 140748629737510) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 26939175854093) (lf 954870333990141982) (lf 26939175854093) (lf 26939175854093)) (node (lf 8929061900174174208146) (lf 123157786034272) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777875) (lf 6493893499862860808200) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 8707800041680603316260) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 1080976073842098252) (lf 10268893331) (lf 10268893331)) (node (lf 12819325087) (lf 1144030866067931220) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 8559928838321111941132) (lf 15101305045) (lf 15101305045)) (node (lf 141304224653533) (lf 8707908152260916215888) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 1026913085091496068) (lf 954862087250280472) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928820162629) (lf 140751649472524) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 140748226936846) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 11879669927) (lf 138551351296030) (lf 11879669927) (lf 11879669927)) (node (lf 123709085573325) (lf 1044957720505810986) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194319) (lf 140749300826160) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520417992841) (lf 12886376611) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819292339) (lf 954875283268862028) (lf 12819292339) (lf 12819292339)) (node (lf 6510288981) (lf 6125057697579801018376) (lf 6510288981) (lf 6510288981)) (node (lf 16980549845) (lf 8707908129171172032550) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893321) (lf 810734804009205776) (lf 10268893321) (lf 10268893321)) (node (lf 141300197630113) (lf 1008918479602712652) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517712) (lf 1044923083876270092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099733975230))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 927847086555775000) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960662733) (lf 950356288330924052) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241481) (lf 765699907515662356) (lf 15638241481) (lf 15638241481))) (node (node (lf 630797) (lf 878294295977984016) (lf 630797) (lf 630797)) (node (lf 855780697633505422) (lf 1008905283852566568) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085524113) (lf 1004417078864248894) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722499121) (lf 1099008062188847212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674566190327676371080) (lf 1080963973643788342) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953493657) (lf 105565600006198) (lf 12953493657) (lf 12953493657)) (node (lf 761931) (lf 6494019600652427411464) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 8560226092389193351210) (lf 17114783987) (lf 17114783987))) (node (node (lf 837756402512576650) (lf 138550545874960) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377247941) (lf 1144046259633373296) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 6494001588452941152268) (lf 942183) (lf 942183)) (lf 141304224686305))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 6715371534432717832222) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929465358) (lf 127557510103144) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1153035863748902932) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431691) (lf 107215269855256) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686353) (lf 8265042157312772997160) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610181) (lf 5239505895649074839560) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856689) (lf 1153014974101405732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516071190675) (lf 113262785462350) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998078618) (lf 8855446061760190873654) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056415) (lf 8560145008904202862600) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 1153035865627951152) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843072142) (lf 138551351181328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503777927) (lf 1135023668155023438) (lf 15503777927) (lf 15503777927)) (node (lf 1597603) (lf 7674638245168773726220) (lf 1597603) (lf 1597603)) (lf 3326217)))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 864783497632743448) (lf 417827) (lf 417827)) (node (lf 8560262142083443769480) (lf 950349690724188172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 8781713105571002810380) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370117) (lf 3342697) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315218445) (lf 927843788423544862) (lf 7315218445) (lf 7315218445)) (node (lf 53331750395977) (lf 1004399485067329574) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399366860) (lf 1044928582776586282) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 44533509398543) (lf 138551552622622) (lf 44533509398543) (lf 44533509398543)) (node (lf 16443154611) (lf 109964049154120) (lf 16443154611) (lf 16443154611)) (node (lf 1777815) (lf 720657313366704136) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 1153049058962374692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 1080980471888609364) (lf 10671546515) (lf 10671546515)) (node (lf 17114325175) (lf 138554572750960) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 6493920523659648335884) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606975708) (lf 9003074071839315427408) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409359877) (lf 3195187) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 1144013271600185368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344237589254090412032012) (lf 122606285078542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129453998121) (lf 8707601871202370748430) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 12819243175) (lf 7822338308443889827870) (lf 12819243175) (lf 12819243175)) (node (lf 132505178595529) (lf 1071979318270083114) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 1062953976402378814) (lf 16040911055) (lf 16040911055))) (node (node (lf 114910844559503) (lf 113262785364046) (lf 114910844559503) (lf 114910844559503)) (node (lf 16577388711) (lf 1008919578309034062) (lf 16577388711) (lf 16577388711)) (node (lf 6510288921) (lf 7674584199774221926408) (lf 6510288921) (lf 6510288921)) (node (lf 16443416757) (lf 7231916403891613597738) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780617) (lf 864783497095872528) (lf 10805780617) (lf 10805780617)) (node (lf 1630403) (lf 1008919579114340430) (lf 1630403) (lf 1630403)) (node (lf 123709890961569) (lf 140748226920460) (lf 123709890961569) (lf 123709890961569)) (lf 17249067261))) (node (node (node (lf 13221798021) (lf 3457353) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 138551351246872) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793800333) (lf 116009483894820) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145129) (lf 1071944682177413140) (lf 16175145129) (lf 16175145129))) (node (node (lf 918813498284261508) (lf 105564056190992) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176731336846) (lf 8855256902879259574312) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8265082710607389065360) (lf 140752455188542) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312604388730732592) (lf 6494001601647080685604) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7674638256168252833928) (lf 13087801530) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482905) (lf 138550948839478) (lf 1482905) (lf 1482905)) (node (lf 1007699) (lf 8707628889501600137224) (lf 1007699) (lf 1007699)) (node (lf 17249001705) (lf 1153049059365027882) (lf 17249001705) (lf 17249001705))) (node (node (lf 10551960965571011592206) (lf 105565599694864) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172896167502018) (lf 8265060189303468556360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 6494019602851450667020) (lf 1925349) (lf 1925349)) (lf 17248952513))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447385737) (lf 7822176178857304195102) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 130856850292846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 765702107344224292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671497359) (lf 1008913529116033048) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 8265096200508301541416) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 6124949611188743929864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314385) (lf 8560081973902582349860) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 117110136316053) (lf 123158390112352) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 113262584086606) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 8707800026287440527368) (lf 1728667) (lf 1728667)) (node (lf 16980598971) (lf 8781713125362212110384) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863954585) (lf 7822320286348798918672) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120437257) (lf 116009215262728) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 9002803818478277361676) (lf 7047258181) (lf 7047258181)) (lf 3522833)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 7822176175558769311768) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 950356287794053132) (lf 13893214411) (lf 13893214411)) (node (lf 7047274535) (lf 8781316789903305113614) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 3375473) (lf 110512261177481) (lf 110512261177481)) (node (lf 401421) (lf 138550948642846) (lf 401421) (lf 401421)) (node (lf 53331750395921) (lf 950356289807319082) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735787) (lf 801737501433020464) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44533509398537) (lf 107215269986344) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443154597) (lf 123158188687456) (lf 16443154597) (lf 16443154597)) (node (lf 1827015) (lf 747685508200841224) (lf 1827015) (lf 1827015)) (node (lf 1675403390463279188) (lf 1153052357497307172) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1253401) (lf 1144037463741677664) (lf 1253401) (lf 1253401)) (node (lf 12953575585) (lf 927851487286640712) (lf 12953575585) (lf 12953575585)) (node (lf 1040479) (lf 1153002877862707212) (lf 1040479) (lf 1040479)) (node (lf 2089087) (lf 1153051262549065832) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 15503515783) (lf 8855256894083166552088) (lf 15503515783) (lf 15503515783)) (node (lf 114912724082885) (lf 950356287928270862) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 1153018271159943182) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 16040583345) (lf 1135023664933797918) (lf 16040583345) (lf 16040583345)) (node (lf 132505178595473) (lf 950367285326413872) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946281) (lf 140750643003460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97317584773261) (lf 139651064430718) (lf 97317584773261) (lf 97317584773261)) (node (lf 12282405017) (lf 138552693653588) (lf 12282405017) (lf 12282405017)) (node (lf 1777877) (lf 1153011673687425032) (lf 1777877) (lf 1777877)) (node (lf 134705544077493) (lf 8781442906086034505770) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 253979) (lf 102266662158352) (lf 253979) (lf 253979)) (node (lf 97926681079912863791333380) (lf 1008922877649223764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 7010501415318493364236) (lf 141302345441441) (lf 141302345441441)) (lf 17249067233))) (node (node (node (lf 2617368583) (lf 3457357) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 1135019266484568088) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 116009886548010) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 1153011674492731412) (lf 1925227) (lf 1925227))) (node (node (lf 112159850864772) (lf 1080971122617221136) (lf 112159850864772) (lf 112159850864772)) (node (lf 7583703081) (lf 918839888374759464) (lf 7583703081) (lf 7583703081)) (node (lf 8855446076609772716176) (lf 1062972121565462608) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107185) (lf 8781397866791225835556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403094675) (lf 123158390063200) (lf 10403094675) (lf 10403094675)) (node (lf 864791196094234776) (lf 1008911881861857334) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 1007643) (lf 7231916385199915925512) (lf 1007643) (lf 1007643)) (node (lf 2105589) (lf 8707718983484380266544) (lf 2105589) (lf 2105589))) (node (node (lf 86441664369572064459407374) (lf 138550948528144) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172895966150788) (lf 8855365006862502707272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 8560054939110678544396) (lf 1925351) (lf 1925351)) (lf 3162371))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 102266662273054) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 1004396186398179364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 1044925284241702948) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113810124955787) (lf 878294296917508126) (lf 113810124955787) (lf 113810124955787)) (node (lf 102816619602099) (lf 105565331554358) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002017000365523092) (lf 7674476113383164837896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107210014928) (lf 1153018272636338212) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 954862087250813074) (lf 139651064529022) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 140200686117051) (lf 16913006778) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956932425629850) (lf 8707908112678497615880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16846315707) (lf 7674728344649111994430) (lf 16846315707) (lf 16846315707))) (node (node (lf 123705863905425) (lf 8265060158517142978576) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135164195684672269221896) (lf 950352988990685192) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 8560172032700990390284) (lf 7852564549) (lf 7852564549)) (lf 3408153)))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 125906229469349) (lf 102266662223896) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 1004417075508805644) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 936836692953399310) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 892965) (lf 927847086958428190) (lf 892965) (lf 892965)) (node (lf 62127843385361) (lf 950367284923760682) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058063) (lf 1044931881311469616) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 79724190736521) (lf 1080971124227833896) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 927851486481334344) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 1044923083607834632) (lf 1630359) (lf 1630359)) (node (lf 16443662517) (lf 8560081975002093977638) (lf 16443662517) (lf 16443662517))) (node (node (lf 1261056275853262856) (lf 837753103238496272) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 141300197744801) (lf 138551888445512) (lf 141300197744801) (lf 141300197744801)) (node (lf 2089183) (lf 801728703997820940) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 138550948593688) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1071979316391034894) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257833) (lf 1153035863346249742) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 16040419495) (lf 819754099502661672) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353741) (lf 1062972119417978928) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913457) (lf 140751448309840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114909770817673) (lf 918841538581725238) (lf 114909770817673) (lf 114909770817673)) (node (lf 12282306713) (lf 1144037462735044704) (lf 12282306713) (lf 12282306713)) (node (lf 15101272217) (lf 8560036922513145774088) (lf 15101272217) (lf 15101272217)) (node (lf 2023667) (lf 1153025969620500522) (lf 2023667) (lf 2023667))) (node (node (lf 10671579275) (lf 927840488949137424) (lf 10671579275) (lf 10671579275)) (node (lf 125907840344261) (lf 1080987068757049440) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191840) (lf 8707601870102859120652) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 141304358772929))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 11342766217) (lf 9371900836136794882072) (lf 11342766217) (lf 11342766217)) (node (lf 8707854109071898083468) (lf 122608298491966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846266603) (lf 1153018271562596372) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789811215) (lf 107214464548888) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653521) (lf 1080969474960392232) (lf 11879653521) (lf 11879653521)) (node (lf 1728707) (lf 1099008065611399276) (lf 1728707) (lf 1728707)) (node (lf 141303419363505) (lf 7674611236765148987428) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7748434236364146507923) (lf 139651064479870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 8855355989767643299894) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 1153018270757289992) (lf 1810635) (lf 1810635)) (node (lf 2105577) (lf 1153029268558086192) (lf 2105577) (lf 2105577))) (node (node (lf 105014166282383) (lf 927847086018904080) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503794375) (lf 8855365009061525962828) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 1153014972490792972) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944578863022218) (lf 954862087652933662) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434573) (lf 1004417077119418404) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 792724804620124198) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892837519) (lf 107214867251230) (lf 13892837519) (lf 13892837519)) (node (lf 133602810945683) (lf 1080963978207559734) (lf 133602810945683) (lf 133602810945683)) (node (lf 974919) (lf 720654014831771656) (lf 974919) (lf 974919)) (node (lf 9445818464106941382832) (lf 8560172045895129923620) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 140200686117023) (lf 1080977172749746254) (lf 140200686117023) (lf 140200686117023)) (node (lf 794717) (lf 6051171644292049518604) (lf 794717) (lf 794717)) (node (lf 141304224768237) (lf 8707800059272789360708) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008894837821472912) (lf 8855364976076177129488) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912455614601) (lf 950373879711924232) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 8707800028486463782924) (lf 16443580645) (lf 16443580645)) (lf 3375389))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 155655) (lf 155655)) (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 7969930299079227113608) (lf 950340894631034892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 8781695091172493295628) (lf 15906676901) (lf 15906676901))) (node (node (lf 92918464454789) (lf 3228003) (lf 92918464454789) (lf 92918464454789)) (node (lf 2885984269) (lf 8855256897381701435422) (lf 2885984269) (lf 2885984269)) (node (lf 62128917192783) (lf 140751649669156) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994218402152652) (lf 792727003643379754) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44531361898509) (lf 1008913529518686238) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061901273685835922) (lf 131953879056496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827033) (lf 7674485120582419595272) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 1153035864822644772) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 138552156905548) (lf 10671562903) (lf 10671562903)) (node (lf 17114325179) (lf 1080987068354396256) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 1152999579327774732) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527069) (lf 8781695128555888640080) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1008905282778824728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388872717) (lf 140752454778892) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 6125057700878335901710) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3277173) (lf 2885804043) (lf 2885804043)) (node (lf 12819243179) (lf 1144019869072605214) (lf 12819243179) (lf 12819243179)) (node (lf 132505178595533) (lf 1062965521945559082) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718443) (lf 1062947379332612146) (lf 17114718443) (lf 17114718443))) (node (node (lf 97316511015049) (lf 13087801524) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282388647) (lf 1080976072835465292) (lf 12282388647) (lf 12282388647)) (node (lf 5973385289) (lf 6272631650169745866760) (lf 5973385289) (lf 5973385289)) (node (lf 16980549813) (lf 8781695105466144456742) (lf 16980549813) (lf 16980549813))) (node (node (lf 88520954912905) (lf 837756401773428752) (lf 88520954912905) (lf 88520954912905)) (node (lf 1153027620231053472) (lf 1080976073640771660) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1585320401457348696) (lf 1062937482385784844) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099197104318))) (node (node (node (lf 13221601413) (lf 3375433) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 954868684320047128) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301325) (lf 1062965520469164052) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241449) (lf 792721505279934484) (lf 15638241449) (lf 15638241449))) (node (node (lf 112709673787531) (lf 107214464483344) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176731369638) (lf 138550546071592) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178546321) (lf 1044957721847988286) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129454063665) (lf 140753327358060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674638247921714299016) (lf 138551552819254) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1581237) (lf 927843790034157622) (lf 1581237) (lf 1581237)) (node (lf 1007709) (lf 7231889363602151653384) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 8707800044979138199594) (lf 16577880247) (lf 16577880247))) (node (node (lf 172045) (lf 1144013271063314448) (lf 172045) (lf 172045)) (node (lf 117111747289221) (lf 139654889734270) (lf 117111747289221) (lf 117111747289221)) (node (lf 942115) (lf 8560036924712169029644) (lf 942115) (lf 942115)) (lf 141304224686273))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289445) (lf 864783498035396638) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929432590) (lf 129756533358700) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 1153051256911921172) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365063) (lf 900827138058944536) (lf 87420906365063) (lf 87420906365063)) (node (lf 132503030800529) (lf 7822338313941447966760) (lf 132503030800529) (lf 132503030800529)) (node (lf 64327135043605) (lf 5460866824533992112136) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347153) (lf 7010555471708161441828) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117108257235091) (lf 116561118781524) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372998013082) (lf 1135039059707428918) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826971) (lf 7674728314962298044424) (lf 1826971) (lf 1826971)) (node (lf 17114833147) (lf 8707908134668730171440) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140077751713934) (lf 1144019868133081104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 8855446074954330406990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 8560081960708442816524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326223)))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 7379454317788934766616) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443753096) (lf 1004392886252634124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 9003074034455920082956) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (node (lf 401445) (lf 954865386187816990) (lf 401445) (lf 401445)) (node (lf 62127843418185) (lf 1004407181648838694) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 1062942981286101034) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 1144021518340046878) (lf 26939175837705) (lf 26939175837705)) (node (lf 99517816152213) (lf 112163072409676) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 7674512142180183867400) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 8781713118765142343716) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 138552693776468) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 1144046259230720112) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 7674512144379207122956) (lf 16980353229) (lf 16980353229)) (node (lf 1153060609606910172) (lf 1153051260938453072) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 2483101701) (lf 3227955) (lf 2483101701) (lf 2483101701)) (node (lf 12282306727) (lf 837769596450029592) (lf 12282306727) (lf 12282306727)) (node (lf 100344827885064449117683724) (lf 1004392886386851854) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960349040680) (lf 1153011674090078222) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 11879637135) (lf 1135019266887221278) (lf 11879637135) (lf 11879637135)) (node (lf 114912858284177) (lf 1098994318964588586) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718415) (lf 1044942876427747396) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417976457) (lf 116561320247380) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 138552291000398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 8560027915313891016712) (lf 5973286937) (lf 5973286937)) (node (lf 139104664461525) (lf 7674638261661448142890) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307817394313) (lf 7600815242275805528080) (lf 119307817394313) (lf 119307817394313)) (node (lf 1663171) (lf 1080977173152399438) (lf 1663171) (lf 1663171)) (node (lf 123709890896033) (lf 6125057699778824273932) (lf 123709890896033) (lf 123709890896033)) (lf 141304359002353))) (node (node (node (lf 7231862348606289805445) (lf 3539273) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940892388331913224) (lf 1144019868669952024) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 130305886822541) (lf 122606553661476) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789159081) (lf 1098966279941685268) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918813498284261508) (lf 107215269789712) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176328683662) (lf 105565599891496) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8855378520966094717072) (lf 1062965523690389572) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107241) (lf 7674593222366639472676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 109964250529864) (lf 3422724115) (lf 3422724115)) (node (lf 1581225) (lf 900825490804768822) (lf 1581225) (lf 1581225)) (node (lf 679963) (lf 8781415865796572561416) (lf 679963) (lf 679963)) (node (lf 2105591) (lf 8781713122063677227050) (lf 2105591) (lf 2105591))) (node (node (lf 10551960982613777399830) (lf 900822189719748624) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7822338331541218279556) (lf 8855355999663247949896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 7010528436916257636364) (lf 1990885) (lf 1990885)) (lf 17248821441))) (node (node (node (lf 22541666230281) (lf 3424599) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653513) (lf 8264898036627138740254) (lf 11879653513) (lf 11879653513)) (node (lf 8191291231262545068174) (lf 17181696160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 792723705108496420) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 1080971123154092056) (lf 113810124972175) (lf 113810124972175)) (node (lf 1378131176212152338) (lf 8855392010868080934952) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 8117540287063797563540) (lf 6272523563778688778248) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314353) (lf 8707655926492527198244) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117110136283269) (lf 131954483134576) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216672799) (lf 116561118969940) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 8781587002582412951560) (lf 2056395) (lf 2056395)) (node (lf 17114816755) (lf 9003074054247129382960) (lf 17114816755) (lf 17114816755))) (node (node (lf 106113677910161) (lf 8265042144118633463824) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259970569) (lf 122606285029384) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 1153018271025725452) (lf 7047258149) (lf 7047258149)) (lf 3391763)))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 8264898033328603856920) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 1004399483322499084) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 1153002877996924942) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261243017) (lf 3408241) (lf 110512261243017) (lf 110512261243017)) (node (lf 892977) (lf 1144016570537721886) (lf 892977) (lf 892977)) (node (lf 62127843418129) (lf 1004399485335765034) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090831) (lf 855780696961564720) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10035389073414974177288) (lf 900827139132686376) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443154581) (lf 131954281709680) (lf 16443154581) (lf 16443154581)) (node (lf 2023647) (lf 765699906710355976) (lf 2023647) (lf 2023647)) (node (lf 204517015322708) (lf 8560054953404329705510) (lf 204517015322708) (lf 204517015322708))) (node (node (lf 1261021641035644936) (lf 138554572824688) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17248559295) (lf 954873085050912840) (lf 17248559295) (lf 17248559295)) (node (lf 778271) (lf 738678309214519308) (lf 778271) (lf 778271)) (node (lf 14093884496544902529118) (lf 1153052362060709992) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 105565599760408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323595) (lf 1004407180038225934) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404873) (lf 1153029266276384782) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 16040468623) (lf 9371900839435329765406) (lf 16040468623) (lf 16040468623)) (node (lf 123709085556937) (lf 950373882396278832) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 1044949473497514064) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114909770817677) (lf 107214867447862) (lf 114909770817677) (lf 114909770817677)) (node (lf 1499317) (lf 1144030865665278036) (lf 1499317) (lf 1499317)) (node (lf 14564368537) (lf 6272640657369000624136) (lf 14564368537) (lf 14564368537)) (node (lf 9298262528114529304756) (lf 9002803834970951778346) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 221203) (lf 105565197041680) (lf 221203) (lf 221203)) (node (lf 97926681115941660810297348) (lf 1080980471687282772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 7231862344203410636812) (lf 141302345375905) (lf 141302345375905)) (lf 17249067201))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 7822347312344609701912) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 122606956314666) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 6494019607249497178132) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 138551552507920) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 927847087629516840) (lf 7583703057) (lf 7583703057)) (node (lf 696403) (lf 1071979320820219984) (lf 696403) (lf 696403)) (node (lf 141303419363561) (lf 1153012775078117412) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 131954483085424) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 1080969475899916342) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 7674638242969750470664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2007273) (lf 7674728336952530599984) (lf 2007273) (lf 2007273))) (node (node (lf 88521357615255) (lf 1144016569598197776) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 8265096218100487585864) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 8707628891700623392780) (lf 1990887) (lf 1990887)) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1342130965958639626) (lf 105565197156382) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1712209) (lf 950356289404665892) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 1062939682751217700) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706443) (lf 107214464598046) (lf 13892706443) (lf 13892706443)) (node (lf 133602945179827) (lf 918834391621926966) (lf 133602945179827) (lf 133602945179827)) (node (lf 729159) (lf 8559919828922833928200) (lf 729159) (lf 729159)) (node (lf 9445818464107210014896) (lf 8707718976887310499876) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7822230218758660702340) (lf 918844288233209928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953575607) (lf 139650863153278) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 8781695088973470040072) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 8560172060188781084734) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454617) (lf 8855355968876922372112) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527527676485877768) (lf 950356287525617672) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 8707745985290935238668) (lf 7852564517) (lf 7852564517)) (lf 3424537)))) (node (node (node (node (lf 1335435) (lf 3260711) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 105565197107224) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634004080183119200394) (lf 1044957718492545036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 1044923084010487822) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793297612932) (lf 3506545) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315169293) (lf 954868684722700318) (lf 7315169293) (lf 7315169293)) (node (lf 62128917192721) (lf 950373881993625642) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 1062946279820984368) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417992845) (lf 107214598996022) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638307680295) (lf 954873084245606472) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 1062937482117349384) (lf 2023575) (lf 2023575)) (node (lf 139104664576213) (lf 1153018272770555942) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261056275853246472) (lf 864774701002719248) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953460897) (lf 1144024269400817736) (lf 12953460897) (lf 12953460897)) (node (lf 1826975) (lf 855771899526365196) (lf 1826975) (lf 1826975)) (lf 115457101795695841518534718))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 1144016570135068696) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 140752454795278) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608430249) (lf 1153051256509267982) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 139277) (lf 3539327) (lf 139277) (lf 139277)) (node (lf 12819193999) (lf 102266662354984) (lf 12819193999) (lf 12819193999)) (node (lf 123709085556881) (lf 1098994319367241776) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856716849) (lf 1062977066146562152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114910844559497) (lf 954870335600754742) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499305) (lf 138554572701808) (lf 1499305) (lf 1499305)) (node (lf 1777865) (lf 8707610875103090622472) (lf 1777865) (lf 1777865)) (node (lf 2089207) (lf 7674728333653995716650) (lf 2089207) (lf 2089207))) (node (node (lf 12550660251) (lf 954862086713409552) (lf 12550660251) (lf 12550660251)) (node (lf 112713432342661) (lf 138553499058272) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005126304) (lf 8781388846397831544844) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17249050865))) (node (node (node (lf 10134610055) (lf 3539279) (lf 10134610055) (lf 10134610055)) (node (lf 15637749927) (lf 1135039057694162968) (lf 15637749927) (lf 15637749927)) (node (lf 61028331806735) (lf 116011631378500) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 8781532965983954173972) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593089371192508422) (lf 878301993096364056) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 138551351377960) (lf 16174686377) (lf 16174686377)) (node (lf 1990867) (lf 140753327874156) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 8560054952304818077732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 109964049014856) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 8855364996966898057270) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 7674647250169005228040) (lf 2056413) (lf 2056413)) (node (lf 2105561) (lf 8560226095687728234544) (lf 2105561) (lf 2105561))) (node (node (lf 8191075032088930599054) (lf 954868683783176208) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 8855446073854818779212) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 6567833600744187363340) (lf 1925283) (lf 1925283)) (lf 3326211))) (node (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288686629) (lf 1008905283181477918) (lf 3288686629) (lf 3288686629)) (node (lf 44535523155985) (lf 1044957720103157796) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091597) (lf 936839992696242214) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7600770206283894702214) (lf 107215269904414) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 6863008549520194945170) (lf 138550680387638) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 581655) (lf 6051171642093026263048) (lf 581655) (lf 581655)) (node (lf 9445818463007429755056) (lf 8707745998485074772004) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2080579607) (lf 138551888470088) (lf 2080579607) (lf 2080579607)) (node (lf 12819325111) (lf 1144027567533047886) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 6272532573176966791180) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245805) (lf 1153035866970128452) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1008911880453079192) (lf 8855446040869469945872) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035269) (lf 1004417075240370184) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 8781587004781436207116) (lf 15638241477) (lf 15638241477)) (lf 3391773))))) (node (node (node (node (node (lf 548883) (lf 3408159) (lf 548883) (lf 548883)) (node (lf 319523) (lf 810740302104297496) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 116009215295500) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 9003056020057410568204) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499205) (lf 3211625) (lf 110510650499205) (lf 110510650499205)) (node (lf 352269) (lf 1135007172259135518) (lf 352269) (lf 352269)) (node (lf 53331750412305) (lf 140752454975524) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416012) (lf 882798996190953514) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 26939175854089) (lf 1080971123556745246) (lf 26939175854089) (lf 26939175854089)) (node (lf 12148170917) (lf 16912957620) (lf 12148170917) (lf 12148170917)) (node (lf 1777863) (lf 8559928836122088685576) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 8707908128071660404772) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 1144026468625399884) (lf 10268893319) (lf 10268893319)) (node (lf 140200551866527) (lf 138553499009120) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980386013) (lf 720657313635139596) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 1153049061915164752) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3391789) (lf 1089541) (lf 1089541)) (node (lf 1026919682161262724) (lf 1080962876816883736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551661581) (lf 87970460360718) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 6272631653468280750094) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3309941) (lf 9597722763) (lf 9597722763)) (node (lf 11879669903) (lf 7822320294045380313118) (lf 11879669903) (lf 11879669903)) (node (lf 114912858316945) (lf 1062972119015325738) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040943823) (lf 936853186835775550) (lf 16040943823) (lf 16040943823))) (node (node (lf 97317584773263) (lf 109964250480712) (lf 97317584773263) (lf 97317584773263)) (node (lf 12282388631) (lf 1144026467618766924) (lf 12282388631) (lf 12282388631)) (node (lf 5973385241) (lf 6493992579054663139336) (lf 5973385241) (lf 5973385241)) (node (lf 16443547861) (lf 1153051258119880742) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780629) (lf 864777999537651728) (lf 10805780629) (lf 10805780629)) (node (lf 565315) (lf 138552156880972) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 1071944681640542220) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445881518900173848766))) (node (node (node (lf 11074183301) (lf 3408201) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 1008911879848591384) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323533) (lf 1098994317488193556) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474212521) (lf 936836693356052500) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787525) (lf 878301992559493136) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071953479747289230) (lf 1144013272673927208) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132506252353681) (lf 1062972120357503038) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 140753461575790) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638256168252850316) (lf 1144021519950659638) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148088985) (lf 1008908583326974006) (lf 12148088985) (lf 12148088985)) (node (lf 761883) (lf 7674611221371986198536) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 1153035865225297962) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279072873453092876) (lf 864791193677381648) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907840311429) (lf 7600977402648716738632) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 8707610877302113878028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224555201))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 11342749833) (lf 7379454321087469649950) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644899552838074382) (lf 129757338665068) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 1153052356423565332) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 918841536568459288) (lf 9731956871) (lf 9731956871)) (node (lf 132504104607889) (lf 8265060171711282511912) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762089264516544363790356) (lf 720652915320127496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347121) (lf 7231916400593078714404) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 117110136283283) (lf 116561320345684) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126002723126591642) (lf 109964049203272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728715) (lf 8707745983091911983112) (lf 1728715) (lf 1728715)) (node (lf 16980599027) (lf 8781695110963702595632) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521357598865) (lf 7527172381168909221904) (lf 88521357598865) (lf 88521357598865)) (node (lf 1646665) (lf 1135039061720694868) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 8707655913298387664908) (lf 1876069) (lf 1876069)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 7527028270378879615000) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 950352989259120652) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1153051256375050252) (lf 1892455) (lf 1892455))) (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288637453) (lf 1008908581716361246) (lf 3288637453) (lf 3288637453)) (node (lf 44535388905489) (lf 1044957720237375526) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574799) (lf 1098971778305130538) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361882121) (lf 107214867333160) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 113262584037454) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023635) (lf 1153002877594271752) (lf 2023635) (lf 2023635)) (node (lf 204517015437412) (lf 9003074047650059616292) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 12282224791) (lf 1144030866671910996) (lf 12282224791) (lf 12282224791)) (node (lf 9371810785588751548574) (lf 139654889685118) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 794719) (lf 8559955859918876213260) (lf 794719) (lf 794719)) (node (lf 1139548161054703836) (lf 1153052360450097232) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 4630585349) (lf 4630585349)) (node (lf 11342766215) (lf 864791194214252568) (lf 11342766215) (lf 11342766215)) (node (lf 100344827939109294114947084) (lf 950352989393338382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 8707628892800135020558) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 16040468647) (lf 7822347315643144585246) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353743) (lf 140751649718314) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 1062957274937262148) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316510998665) (lf 123158390014048) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953510069) (lf 1008922876843917396) (lf 12953510069) (lf 12953510069)) (node (lf 15101272277) (lf 8707601867903835865096) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461493) (lf 8560081977201117233194) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7969714099905612644488) (lf 7822176171160722800656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1613893) (lf 138552291098702) (lf 1613893) (lf 1613893)) (node (lf 141302345474209) (lf 6272631652368769122316) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002337))) (node (node (node (lf 1006706695) (lf 3375437) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 7822320290746845429784) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306960629901) (lf 116009618112550) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638012073) (lf 140748226986004) (lf 15638012073) (lf 15638012073))) (node (node (lf 112159850864778) (lf 900827137522073616) (lf 112159850864778) (lf 112159850864778)) (node (lf 1450033) (lf 900822191330361384) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 1098994320709419076) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419363565) (lf 8560036937906308562980) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 82814444134824463330082835) (lf 112163273785420) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1581209) (lf 927847088569040950) (lf 1581209) (lf 1581209)) (node (lf 1007691) (lf 1153014972222357512) (lf 1007691) (lf 1007691)) (node (lf 2023657) (lf 9003074050948594499626) (lf 2023657) (lf 2023657))) (node (node (lf 10551960982613777399822) (lf 927843787484020752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 1135019269705793608) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 7231889365801174908940) (lf 1876163) (lf 1876163)) (lf 141303419248833))) (node (node (node (lf 40133852274697) (lf 3473751) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637815465) (lf 1134999475677626398) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297806) (lf 1004393987374891044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194637) (lf 882795697656070180) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892722831) (lf 138551552573464) (lf 13892722831) (lf 13892722831)) (node (lf 1378164161762451490) (lf 1135023665604886568) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 9003002018649834406036) (lf 6493884492663606050824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132506789224625) (lf 8781442902787499622436) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810731505810817156) (lf 16913006755) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575611) (lf 123158188736608) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 9002947931467330224136) (lf 1663131) (lf 1663131)) (node (lf 17114816747) (lf 1153051258790969392) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954577) (lf 8855337954478412857360) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874249) (lf 1004392885984198664) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 8560090967907697573900) (lf 7852630117) (lf 7852630117)) (lf 3293461)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1134999475274973208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980235) (lf 1004407179904008204) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 792721504877281294) (lf 16040927463) (lf 16040927463))) (node (node (lf 6198790635083801870468) (lf 3441009) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315267597) (lf 900825489194156062) (lf 7315267597) (lf 7315267597)) (node (lf 62128917192777) (lf 950357389318963242) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 882802294725836848) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389090457605750796) (lf 927833893154439208) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322458773) (lf 16913006772) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826967) (lf 792721504474628104) (lf 1826967) (lf 1826967)) (node (lf 16980549875) (lf 8707628905994274553894) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573011789929414664) (lf 139654889758846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691323553) (lf 1008916280579457096) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843423) (lf 765699906978791436) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902398014) (lf 1153052362329145452) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 900822190256619544) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 1004417075643023374) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 8707800029585975410702) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 12819194023) (lf 8855446048566051340318) (lf 12819194023) (lf 12819194023)) (node (lf 132505178579145) (lf 1004417077924724784) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946225) (lf 1062963872007028816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114910844559501) (lf 107215270101046) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953510057) (lf 1080987067951743072) (lf 12953510057) (lf 12953510057)) (node (lf 15101272265) (lf 6494001586253917896712) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 1153018273038991402) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 900818891184865296) (lf 221195) (lf 221195)) (node (lf 97926681115943859833552900) (lf 138552693751892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191888) (lf 7674584201973245181964) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 141304358904033))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 11879653543) (lf 8265096191712208519192) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 116010289201200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960491) (lf 8707628896098669903892) (lf 7449960491) (lf 7449960491))) (node (node (lf 43431850270731) (lf 1144021517400522768) (lf 43431850270731) (lf 43431850270731)) (node (lf 62125695639569) (lf 954868685393788968) (lf 62125695639569) (lf 62125695639569)) (node (lf 679955) (lf 140752455336016) (lf 679955) (lf 679955)) (node (lf 132507192074449) (lf 6494019616045590200356) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 16912957603) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 138551351492662) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827037) (lf 8560081958509419560968) (lf 1827037) (lf 1827037)) (node (lf 2007257) (lf 8560172052492199690288) (lf 2007257) (lf 2007257))) (node (node (lf 88521357615247) (lf 900825488254631952) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 8855446071655795523656) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 8781415867995595816972) (lf 1892547) (lf 1892547)) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550758539) (lf 900818892124389406) (lf 12550758539) (lf 12550758539)) (node (lf 44535523156041) (lf 1004399484933111844) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 1098968479770247204) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671480967) (lf 819744752982736926) (lf 10671480967) (lf 10671480967)) (node (lf 102816485367955) (lf 954863188640956470) (lf 102816485367955) (lf 102816485367955)) (node (lf 729111) (lf 8707493781512778776584) (lf 729111) (lf 729111)) (node (lf 8892402629997261095088) (lf 1153025969217847332) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 954862087049461892) (lf 927851487487967304) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 954873084648259656) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 1153051256106614792) (lf 6510321749) (lf 6510321749)) (node (lf 9372081034555501134010) (lf 8560226103384309628990) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 123708011454609) (lf 1135019265947697168) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912455614661) (lf 1004399483054063624) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 1153029266142167052) (lf 6778560549) (lf 6778560549)) (lf 3473689)))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 810740302977712260) (lf 918833290231250968) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 1062965519932293132) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 1062937482520002574) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793767399558) (lf 3539313) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 892941) (lf 1008911880251244574) (lf 892941) (lf 892941)) (node (lf 101553901283135817486237712) (lf 1004417077522071594) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735759) (lf 1071953479075741744) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316511015053) (lf 12483723427) (lf 97316511015053) (lf 97316511015053)) (node (lf 11437512780695877238806) (lf 1008916279774150728) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002143725928598) (lf 1071944681372106760) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664576181) (lf 8560226090190170095654) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88520954929289) (lf 7600743184681767469072) (lf 88520954929289) (lf 88520954929289)) (node (lf 17248559281) (lf 927853686309896268) (lf 17248559281) (lf 17248559281)) (node (lf 1843297) (lf 882793497290637324) (lf 1843297) (lf 1843297)) (lf 141304358985975))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 900825488791502872) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 122606285127700) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145189) (lf 1153052356020912142) (lf 16175145189) (lf 16175145189))) (node (node (lf 5167521805) (lf 878285499884830736) (lf 5167521805) (lf 5167521805)) (node (lf 16040583339) (lf 105565197238312) (lf 16040583339) (lf 16040583339)) (node (lf 132505178579089) (lf 140751649767472) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695761) (lf 140753058922600) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114910844690577) (lf 1008913531129298998) (lf 114910844690577) (lf 114910844690577)) (node (lf 1499289) (lf 1144046258828066928) (lf 1499289) (lf 1499289)) (node (lf 14564270233) (lf 8781397851398063046664) (lf 14564270233) (lf 14564270233)) (node (lf 2023655) (lf 8707746001783609655338) (lf 2023655) (lf 2023655))) (node (node (lf 12550627475) (lf 1008905282241953808) (lf 12550627475) (lf 12550627475)) (node (lf 125908377215173) (lf 1144037463540351072) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397715736690848) (lf 1153011673955860492) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 17249050849))) (node (node (node (lf 13355835527) (lf 3244369) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 9372026936926361485336) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465414) (lf 116012436684880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 8707800032884510294036) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365067) (lf 107214867202072) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953460881) (lf 1144019869743693864) (lf 12953460881) (lf 12953460881)) (node (lf 1728659) (lf 140753462091886) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 8707628904894762926116) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5704458261) (lf 109964250579016) (lf 5704458261) (lf 5704458261)) (node (lf 855786745484361882) (lf 8855392018564662329398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810587) (lf 7231979435594699227144) (lf 1810587) (lf 1810587)) (node (lf 1908953) (lf 8707800048277673082928) (lf 1908953) (lf 1908953))) (node (node (lf 8191210140627843104918) (lf 1008911879311720464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 8265096221399022469198) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 7010555458514021908492) (lf 1990851) (lf 1990851)) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (node (lf 401451) (lf 1080962877219536926) (lf 401451) (lf 401451)) (node (lf 53331750412361) (lf 1062965521542905892) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590605) (lf 1044926383753330726) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 900827138461597726) (lf 1187857) (lf 1187857)) (node (lf 8929061901273753084066) (lf 12886425780) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 974871) (lf 6124958618387998687240) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 1153029267752779812) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 927853686511222860) (lf 3691192343) (lf 3691192343)) (node (lf 105015911309471) (lf 1080980471284629588) (lf 105015911309471) (lf 105015911309471)) (node (lf 761941) (lf 6493893502061884063756) (lf 761941) (lf 761941)) (node (lf 141304224719085) (lf 8707908145663846449220) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008911880453079184) (lf 810734804546076696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119310502109321) (lf 1044957718224109576) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 9002947933666353479692) (lf 15638241445) (lf 15638241445)) (lf 3440925))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 837761899868520472) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 122606285062156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 1153049057351761932) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325701) (lf 3309929) (lf 92919001325701) (lf 92919001325701)) (node (lf 892971) (lf 105565599809566) (lf 892971) (lf 892971)) (node (lf 62127843434513) (lf 950352991003951142) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135037413930598604) (lf 936842191719497770) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361898505) (lf 138549405138974) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170901) (lf 139650460450942) (lf 12148170901) (lf 12148170901)) (node (lf 2023641) (lf 1152999579059339272) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 8781695104366632828964) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 1008922877850550356) (lf 12282175639) (lf 12282175639)) (node (lf 12819292319) (lf 1144037463137697888) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 6272559594774731063308) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609606975724) (lf 8781713142954398154832) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 872488965) (lf 3162419) (lf 872488965) (lf 872488965)) (node (lf 10847144904496058220550) (lf 138550545940504) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 116009215311886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 8560027918612425900046) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 16040468651) (lf 1135017067863932958) (lf 16040468651) (lf 16040468651)) (node (lf 123709085573321) (lf 1071972721200316458) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 1044939577892864062) (lf 17114718439) (lf 17114718439))) (node (node (lf 114909770817679) (lf 112163273736268) (lf 114909770817679) (lf 114909770817679)) (node (lf 12282290327) (lf 954876382780489806) (lf 12282290327) (lf 12282290327)) (node (lf 6510288969) (lf 7231862342004387381256) (lf 6510288969) (lf 6510288969)) (node (lf 16443547829) (lf 7010555475006696325162) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876937) (lf 837761899331649552) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 954876383585796174) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 1098966279404814348) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9408965512754617893054))) (node (node (node (lf 13221666949) (lf 3424585) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 1080969473886650392) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629957) (lf 140751649538068) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 1062937482922655764) (lf 16175145161) (lf 16175145161))) (node (node (lf 79174300680324) (lf 107214867136528) (lf 79174300680324) (lf 79174300680324)) (node (lf 1071961176731369614) (lf 864791195287994408) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8855446076609906966728) (lf 1071979319612260414) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488242360368) (lf 6272640672762163413028) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7674638256168252850312) (lf 12886425763) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1482921) (lf 1080966177365033014) (lf 1482921) (lf 1482921)) (node (lf 680011) (lf 8560054936911655288840) (lf 680011) (lf 680011)) (node (lf 17114783927) (lf 8707908131370195288106) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 8855256889685120040976) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 7822338331533634011208) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 1153012773467504652) (lf 1892581) (lf 1892581)) (lf 17248952545))) (node (node (node (lf 13745036271623) (lf 3539285) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637749925) (lf 7527028273677414498334) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300615) (lf 130856044986478) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 747687708834709540) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 954870333587488792) (lf 113809185431687) (lf 113809185431687)) (node (lf 1080969475564830864) (lf 7822347321140702724136) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 102762974726248130400632852) (lf 6051162634893771505672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 7674638258362913259556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108257235077) (lf 123158188548192) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227823600260169882) (lf 112163072458828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 8560226073697495678984) (lf 2056403) (lf 2056403)) (node (lf 16980599019) (lf 1153049059767681072) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910169) (lf 7600959357463881646096) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874309) (lf 1144052858045317204) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 8781442889593360089100) (lf 7852597349) (lf 7852597349)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 7600815246673852039192) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 1004396184787566604) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1153055654421626892) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 3342703) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315267621) (lf 1080966175754420254) (lf 7315267621) (lf 7315267621)) (node (lf 62128917192781) (lf 1062965521677123622) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995278) (lf 140748898172970) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 44533509398541) (lf 105564391890984) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148056213) (lf 116561118920788) (lf 12148056213) (lf 12148056213)) (node (lf 1728663) (lf 738678308946083848) (lf 1728663) (lf 1728663)) (node (lf 1675403390463279188) (lf 1153051257985663012) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 6715326495144419672198) (lf 138553499082848) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575601) (lf 918844288031883336) (lf 12953575601) (lf 12953575601)) (node (lf 778319) (lf 8707529812508821061644) (lf 778319) (lf 778319)) (node (lf 1153060609204256988) (lf 8781713156148537688168) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 7822239225953552613400) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939109294114897932) (lf 1004396184921784334) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282128667113555558440) (lf 7674638246268285353998) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 12819243151) (lf 8855392005370522796062) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573265) (lf 140752455024682) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 1071964474192019524) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 16913031348) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282405033) (lf 1080980470881976404) (lf 12282405033) (lf 12282405033)) (node (lf 14564368585) (lf 8781388844198808289288) (lf 14564368585) (lf 14564368585)) (node (lf 139104664330421) (lf 8707655929791062081578) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269787) (lf 819754097892048912) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1144027567935701070) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 6493992581253686394892) (lf 123709622460577) (lf 123709622460577)) (lf 17249067249))) (node (node (node (lf 2617319431) (lf 3391821) (lf 2617319431) (lf 2617319431)) (node (lf 11342766245) (lf 8265042148516679974936) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 122606687879206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 6493992585651732906004) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112159649513604) (lf 918841536031588368) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288670225) (lf 900825489865244712) (lf 3288670225) (lf 3288670225)) (node (lf 8855446076609906933904) (lf 140751649931332) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107217) (lf 8707610890496253411364) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 116561320296532) (lf 10134659219) (lf 10134659219)) (node (lf 1384601) (lf 954868686333313078) (lf 1384601) (lf 1384601)) (node (lf 614427) (lf 7010555456314998652936) (lf 614427) (lf 614427)) (node (lf 17248985321) (lf 1153051258388316202) (lf 17248985321) (lf 17248985321))) (node (node (lf 10551960982613777367054) (lf 1080966174814896144) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 8265069196502723313736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 7674611223571009454092) (lf 1876131) (lf 1876131)) (lf 9482770506746634698944))) (node (node (node (lf 40134926016521) (lf 3490135) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 819754098831573022) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092566125265038) (lf 950352990869733412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749317144652) (lf 936838893184614436) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671480971) (lf 1144021517937393688) (lf 10671480971) (lf 10671480971)) (node (lf 1378164161560985618) (lf 102266796671030) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9002984002601856041108) (lf 7231754255613330292744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419117745) (lf 9002803831672416895012) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 954846693886673028) (lf 16913031360) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691405471) (lf 131954281758832) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 1153035862943596552) (lf 2056347) (lf 2056347)) (node (lf 17114816699) (lf 1153052358302613552) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454623) (lf 7600977371862391160848) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877828) (lf 1004393985495842824) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 7674728317161321299980) (lf 7315693637) (lf 7315693637)) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 99517145063557) (lf 819754098428919832) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772278987) (lf 950367282910494732) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 882793497424855054) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 303117) (lf 918839887703670814) (lf 303117) (lf 303117)) (node (lf 53331750363153) (lf 1004407181917274154) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 936845490254381104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389090457605734408) (lf 954870334661230632) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1098977826827436180) (lf 139650863104126) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 936836692550746120) (lf 2023623) (lf 2023623)) (node (lf 16443662549) (lf 7674638259462424887334) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261056275853262868) (lf 810731505474273296) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 141300197744817) (lf 1080973874617516104) (lf 141300197744817) (lf 141300197744817)) (node (lf 1827023) (lf 792721504743063564) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 954865385785163800) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 1062972117136277518) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 8781587005880947834894) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11476983951) (lf 1135039058096816158) (lf 11476983951) (lf 11476983951)) (node (lf 114912724066449) (lf 1062965522348212272) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856913489) (lf 1071971071261786192) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97317584773257) (lf 900827140072210486) (lf 97317584773257) (lf 97317584773257)) (node (lf 1581239) (lf 138553498959968) (lf 1581239) (lf 1581239)) (node (lf 1843417) (lf 7674593206973476683784) (lf 1843417) (lf 1843417)) (node (lf 8523800631) (lf 8707718980185845383210) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 918833289694380048) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 1144030866470584404) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 8560027917512914272268) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 141304358904001))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 8855392002071987912728) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854107422429315212) (lf 122607358967856) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 8707655917696434176020) (lf 16040960235) (lf 16040960235))) (node (node (lf 43431850270727) (lf 878288798956634136) (lf 43431850270727) (lf 43431850270727)) (node (lf 12953460905) (lf 1008911880922333224) (lf 12953460905) (lf 12953460905)) (node (lf 1745107) (lf 1062977069569114216) (lf 1745107) (lf 1745107)) (node (lf 132507192074417) (lf 7010528450110397169700) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 16913031354) (lf 12013756563) (lf 12013756563)) (node (lf 138001528610987) (lf 8855337975369133785142) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 8707655911099364409352) (lf 1810643) (lf 1810643)) (node (lf 17248887001) (lf 8707746005082144538672) (lf 17248887001) (lf 17248887001))) (node (node (lf 105014166282395) (lf 918839886764146704) (lf 105014166282395) (lf 105014166282395)) (node (lf 13893181639) (lf 8265069198701746569292) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 9002776796880513089548) (lf 1990891) (lf 1990891)) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772115115) (lf 918833290633904158) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412365) (lf 1004407181514620964) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 140748495519780) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706439) (lf 878301993499017246) (lf 13892706439) (lf 13892706439)) (node (lf 133603213615283) (lf 1008906384169500726) (lf 133603213615283) (lf 133603213615283)) (node (lf 680007) (lf 1152998479547695112) (lf 680007) (lf 680007)) (node (lf 9445818464107209818288) (lf 7674728330355460833316) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 954862087250813060) (lf 954873085252239432) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17114341567) (lf 954876383183142990) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 720654015100207116) (lf 6510321741) (lf 6510321741)) (node (lf 141304224768245) (lf 1153035866567475262) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 864779649745617040) (lf 8265069165716397735952) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 110514274869385) (lf 1004407179635572744) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709733) (lf 8560226075896518934540) (lf 15906709733) (lf 15906709733)) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3424553) (lf 1335443) (lf 1335443)) (node (lf 1026919682362613922) (lf 927840489486008344) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 42336231399437) (lf 1098994316951322636) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 1071944681774759950) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793767399556) (lf 3178869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11068532859376584917004) (lf 1080969474289303582) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 114912858317001) (lf 1044951123436044330) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114734831) (lf 1098975076840013872) (lf 17114734831) (lf 17114734831))) (node (node (lf 114908697059469) (lf 13087752372) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437512784544503480342) (lf 1080973873812209736) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 140748226887688) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 1153035864956862502) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 7822104113566684741648) (lf 10805780631) (lf 10805780631)) (node (lf 17248559265) (lf 954875284074168396) (lf 17248559265) (lf 17248559265)) (node (lf 12986944728738600517712) (lf 936836692819181580) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099734106334))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 918839887301017624) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 950352989795991572) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 738678309751390228) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5167521805) (lf 878288798419763216) (lf 5167521805) (lf 5167521805)) (node (lf 16040419471) (lf 954862088324022312) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353737) (lf 140752455073840) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 1071986464424575084) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6493974569610265067656) (lf 1080963973643681827) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953493673) (lf 139654889635966) (lf 12953493673) (lf 12953493673)) (node (lf 1777817) (lf 1153012773199069192) (lf 1777817) (lf 1777817)) (node (lf 2023607) (lf 1153029268155433002) (lf 2023607) (lf 2023607))) (node (node (lf 12550627467) (lf 1080962876280012816) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 138554572800112) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 6272640659568023879692) (lf 876647) (lf 876647)) (lf 17249050817))) (node (node (node (lf 11208417415) (lf 3375445) (lf 11208417415) (lf 11208417415)) (node (lf 11879653541) (lf 810740302506950686) (lf 11879653541) (lf 11879653541)) (node (lf 100948774286038799349235726) (lf 122609506451536) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 8781587009179482718228) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731956875) (lf 105564056256536) (lf 9731956875) (lf 9731956875)) (node (lf 16174817457) (lf 7822320299542938452008) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 140753864646772) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 8781415881189735350308) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981044251920580612) (lf 112163273834572) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126004372998078634) (lf 1135023666544410678) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827019) (lf 7674701293364533772296) (lf 1827019) (lf 1827019)) (node (lf 1153056760913527000) (lf 8781587024572645507120) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 8191210140627843104910) (lf 1080969473349779472) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893165191) (lf 8855392031758801862734) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 7231916387398939181068) (lf 1990819) (lf 1990819)) (lf 3293449))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288686605) (lf 138550545989662) (lf 3288686605) (lf 3288686605)) (node (lf 62127843434569) (lf 1062972118612672548) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167116) (lf 1062940782262845478) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9346855575561) (lf 918841536971112478) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 116560716267604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038938879508502) (lf 6272532570977943535624) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 8560226089090658467876) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 954875284275494988) (lf 3691241495) (lf 3691241495)) (node (lf 140200551866551) (lf 138552693702740) (lf 140200551866551) (lf 140200551866551)) (node (lf 761933) (lf 7674485122781442850828) (lf 761933) (lf 761933)) (node (lf 141304224719069) (lf 1153051260133146692) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8265006124671624741008) (lf 837756402310299672) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 119311039013001) (lf 140746615840776) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443613413) (lf 1153035863212032012) (lf 16443613413) (lf 16443613413)) (lf 3473693))))))
set_option maxRecDepth 524288 in
private def p32195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a410050718aba15bc3c64d6989ae35a2837cd5b02f622040e5880d906a2032836c583097616da835c56f0f1120c64548830a0d315e42948d5b032e419e43c906591521fca831c73d0e72178a830c7690f11417e27f87ef116621a282dc59b20b5417624b8eb8a0b70e047d350598b36188e1c08622a03b16641bc81dd0ade1e82401d01d1005415e3b6876b0bc5415626d876b0e11414e2fb864ea0a316643b783850f4d413e26b858709d9413626b84eca0970edc2745049894a104422850478bee1a02822c4d709d121f643f887ca087195c3658004a0831fec3f84fad9f5a065a81fc59907161a7c3d2409f83160f6c28e409d813a002404f503d8b0a1e22411c63d1045403630a85f7201940ee38b872520731a8c35385e2a06f01b41f850358e321c9c2f150338d3e1e7a818c2f106b940b61788360a0471a4434b85e2a03b22cc43a4d038b2a340a809c1b901ba076a5fcc52509a62fe2458c8b31161403e07f81c4a0171da47f9c58b0cf61e2a7f6c75107451e562c8873706d61e526b5c37d031a3e9a6adc5290b45340e29885811a051a262ca86889a6f0f5c2044d038f9616e2430c86117f722bc4224bf989ce065c446c861115e1fc2441c3830f4120b63b7873b0b321ecc1b887a08d1314dc34448238e76166431885e30eda1a443cf481b8e2a1c7c2f147fb915e1fea344c5850f7a16e2311c1831f4d18862ca86888c1b0f541f845e58b0e0edc27545c58c46188428e45bf8ede1d1c3d04459841a188c80543198bae176c0ab83008003093c6948001201d018601f80ce800b17dc34140018bca356c7f98d6d0dfa093c69485f304062fe45fd84591a8a000469b820d055a0aac7f68d6b1a06028c1398821114e20ac44182ed05de0c6400285c50c1a183c8118d6700c2017c3a69012800311646a285e51ab63fcc6b686fd049e34a480e8d5f04060c6c176882d111a206c41185bf1a060acc6b586550c2600022dfc0a300a216fc13944598bca356c7f98d6d0dfa093c694901d1abe080c15282a1054e340c69b8d6b0636014430982ed08b208a27f6c2a1055a3fb46a2502b823a031a000c229000209ca80ed02d049e34a4151900e81a302cc2b840cd819a002c0684fe18a0a141c7f04d698b0213b22dfc5bf045117961278d290bca0a646b44ff18ae23e6c21c80ce8bcb093c694901d1fe217941ac902aa0230844184870305fd3fc680e824f1a520d6c81545e597f22fec2f290271fe233c241fc873107d3fc612782971a511796816865d2022093c694820305420a9c1528d371ad6340c30980511fe21a0c2f286010bee358c6b3803504760854113902f902e203a816c24f1a5240ae1408d44a053033c813c43b089a15c2812c3d90811408e12a8232a0431d643c3501f807e05b280ec211049e34a414b8281053233c46a28d69203702a432e8278a033185c2f1501787b6008a80ac3a509c60eca809c75d0a3940461278d29201f0a2c6a9500d8d96193a805c061046540260df81bd00453fee1b6835c9ff3162c3c44fed8caa35aa3e8c7d1000d227e0de83608fa7180c340424f913e354c7fd889f1aa6082c1488cf10082089412783111ad9093e44f8d53052635a413e8d4504160a446788041044a02a48048d631ff217c41278267060a0c3c69b84051ab6342c1028fed0dfa052c3e950098082112c06743d1874e112c1e85007874a17c427183b4a00b14bc2765003888e10dc2b84ff9913e354c10590031ff20882801c89f1ff6354a413c8ab104d1fde0cc87dd8fba1fda3ecc56b08a91e3e3ec88a48f0f1e1c2ad878e80bb017428e48a1874e0f42445c0610a391f5644587d511421c32800c6150c9d3ffe1d2870f0769228e41e87d7911a228a387c83d0fae228c3874ffd8c0e082c188821e902f22ac40b4ffb8c060a4c6b44ff980820a446784ff78cb2196c2b84ff58416181c3818225001a0bfa7f9c7511add3fc63728d6e9fdf0e9c024860907993fb626f84e31ac61fb61d380490c120f3a3ecc7d90fd920a632e868288b32064456882888a711642ac84529fd7105422a483b914e20ea44fc89f0082011467881c31a15227e12f8fe91ac6082c10e8221061e0c1418885e51a16356c6b6814b09c6082437e87d38e22227c3e9882705dd3fa610580490c1208827f3c667016a09e2344c5810a5a16da342c6850b921a227f2c8b310053f8e0278611044d3f862ca85b10b5e1e7c2b58468909322644244fdf8b2a14d426085b69fbb165426b852d0a393f6e11f82371a553f662ca84a1082211aa7ebc5971f753f5605480c68cbf197c3564fd38ee61dc42f146619f56078c205c1b90045101620585050809197e330865f0ae13f4643b8fcf915e21827e6c1b9016d3f2e2be84e5038a218e4318fc991521ff27e3c579038a16847e2c7fb115e21da7e1c40f08513f0620c84708f3b166428e879d0ae13efe2cb83d70822127c2354fbd8b2a129c7ddc3d708dd3ee61eb8fb78b2a129c2354fb58ede1e8a7d9c5950966160c2da4fb18ed21e327d7c2bf06c53eb640188b30fdd202e3ca835f901621fc45c435d86be15bc1ae4fab831206dc0f14fa98cea19f42f14fa7837607727d2c093080d3e8e2c685210aea168a7d0c17f03953e7e2c6849b0a52169a7cec5290b3d3e6e05380ab0ae13e662ed85c9008a08927cbc03f0191) (ReplayFast.packedGroup 6 0xf3288ec0470799443e07490b68fbb0ebc27288670fba425a843c57d223221e483ed065212d41a621985709fff1a3422e4fe382fa425a7edc64d08093f2e1b490c09f8f0f5c20048af807200f427548ad80b21472455c3c1208922a62ff86010ebe145c20048998b0216d2447c04509dd2226213845d10aa213243fc58f221d13a626b84e88b1b163483448738be23ffa330c59b0cc121c62698fca90df16347e348238f5e208a436c597210d1e6e2c6907c813f166c04f45a7847a3f6a177c2411fc507362c981cc85db16342d3420984120bb2175c20905dd09ce10482ea844f08141134229840a08a2103c20704e50ec61d283b087670e941d943b5874a0ed222fc58f08bd139e26984e68b4b16342d241d18b2607420e4c5930391073e2c981ce8f2f16443cb47938b221e4a232c5910f35118e2c7846488c3163c231445d8b1e117210ac58f08c1080e10182148fb721fc3ed4839915a20e2408c8ad1021214644c88508fcf22643f347eb91521faa40fc8a9103d154e4578552829b22bc0a6484f915e213a412c8af104920ce419888e90d720cc4444841906621023efc8730fbd1f4645587d08aa721c42a944ff90da13fa3f5c86b09fd1f6e43784fe829b1fac0a640078fb6001a2cfc58d0b3d446e0bf81cb8b26072a88cc5290b4316342d0504b8a5e161c8255117830607723ccc5910f31430e2c490c2a0db165483650958b2a4252803c033200d3fd61868ff49f6b16647da4fc18b2e3f02112c20b0449088e105822287930e9c1e443cf874e0f3a384c4db0e11056626e8158843f082c10f42218416088210ec20b043908ce10682328b7716542dd45b98b2a16e22dbc5950b6d16d62ca85b489e3135c27844eb89ae13aa277c4d709dd106e1d5841a87970e9c1e55115814e3e5a1e6c3a7079911ae2cb846a8b7b16542de43e387520f8a13cc20f04f111b62cb846c88d3165c234446f8b2e11ba238c59708e11e9e2cc87a68f3f16643cf47a38b321e8a694c24f1a510c0610883008607084418142ff84220bfa17dc21105f50bf610882fc83c3166c0f041db8b36076a0eec59b03b9077e2cd81de8f4316643d047a58b321e92870c53521c142de1be90b6a1831d8c86050558e82415280dc20f20353f9e1078fe69f6714d47d94fab8b363eaa889c03d0129078e2cd81e2a2230f6428e510f8392153c22f506782fa3e76294858d0332419c7ce510d88221152885c53b0f76191c3af5109806e0252883c4b70805430e26b872b21851c6e395871b2045441633890a4a207165c1eb851c90c3166439d8860a027166c809510189c632ea870c5950b0612cc2db50c98b2a14ec3e384bf0b7942162c690c8908f1b1c870884690a721fc4294d5b8b2a42125fdc3d51f860fc45fd884e91071664430c76f11050fbe43083ee81c716346ad40dd81ba038c01145a38b1a168a87fc519081143f61708200a1f710442c184a1089d43e625d81f6a1ef164c0bd81caa0ff082c83f50998e42426287ac7670eca178a879c4a5089d43c64548846a1df178c40d87390ebd424633b9090906b1eac3b18ff2900320d440050d38b0a434a835c55d20d5424633885e2a067165484848a78b321a7c877482b8b3240ca040c8a7105501d60f281830b360b84074814703b601d404081b7081513b629984eca1df0e2c3d1484390aa210a7ddc59b1f7543b606280229f7703e47dd44e589a61392274c4e920960ef434150eb8b2a16e42da84c503ed43a62be8bf982ba2fe2873c06f022d43960d48d54a1c70f541f950b38afe42ca870c8a91129437e0f88fdea1bb056c83bc53120ed3e862cc873b0f3e3e843af45bf8b321ea42df50cf8ed2433a86dc579036241be2c9906e89db1cbc27650d982f6065a867c383219d3e8636587869a7b01ac0cc4d2f8b260dac7d047e9906a1fa2459cd731a5e08ec69e48559166215286bc7690e461e2286ac6150d5940b63b4902c833700dc0634193833613d40c950d38f82428a311c59503d2188a867c599219d41de26b9076a097135c82550d1817a11ec08a45e589ae1792867c7ab0d3e1e8a44bc899112d433639e86310ebd432e28e875f0c8e0f8a864c17d20d1431e3b48383218143163b483852181430e1de84e8a18316643d4873b0f41401626b85890e5e40127d3c37d031a3e9a83bc72120ed3e9e0dd859b1f4e41cc0f150978a4a425a276c4d70b1213b285fc68d0d8d42f63dd8ff2a177162c3c54fc98b161e32405c59110151fce0ca857f017a1fcc7e481c4a17305ac0b28022a16f166c0c681bb03c542d62c4878ca16702f40e250b1882215c2857c57d02ba05ec5fc480b9016072a856c55b0aba0d826b5c59b1ad516fe1bf85bea157020403a8022a15300dc065482f916620ba853c6a3214921a6459886909fd42963a087450bc51e562a88794a147165425f85350b69428645b88599132216284fc67b097a115284ec06d0331426e39790998b121e2284bc15d032d3ebe7d79050a12b1f1484850938b360e147d350918b0a16e2276c16909d9167e29384950b3d423e0758fbea11b136c2b8508b80da0002844cf9b0045421e258846ea10b160c25c85b4a10701b40ca50818ce21d9c3c2507f8bfa087a83cc59b20f141f629384970b4141ee289851b20f30dbc7d350778b1213b283ac0ed1f7d356e2bc8d5aa0e7)) (q (ReplayFast.packedGroup 6 0xa647a852cd8c0608827e8c5211fa14b2e3f48880a59302f408b52c7894216d2962c1f321294b0e303821ea58336541408d92a57f010410e52bd815244a295dcf9b23013b261208ec8a573098410e52b78c06087a95ac03f02e94ace2c0852d0b714ac62bb85a086f30de406e52af80864ab605280c8a557011402484eaa41f483c2d1471b8f161c6c3c452a9896a19ec37d52a79ec204cc6f552a586d2436a925d24b10ed4a8e31a869b0df14a864048859100e164c06c83d50fd6151c22f51a5a34a20122a6c54d08b94a7e0dd81f8a53b156c2ae836286bf0dac1af91eca537192c2045299845e189294bc46f08da14642b681e28bcb14bc2f25295892602f46f052938cb6106a948c52f08114a3e0e18ddca51b141c826528b807e010c275528980ee039409f40dda4e6037238dc763220a1c6a06ec0dd081749cc0f081df0316102a943d0a50f494a1606f80e500454a0e041807700454a060209246a14f1e8485387a2a4ff449c137519783d6465a932c1eb24c949f62b5844ea4f706ec0ef52798a1214642035205a40a446a073c3df01ce11aa92cc09124b149de3e18ff2a4eb0afc0f15273836e06240ee5133836e44ca938c7df110d49be0db8570a4db1da41b05141837a0bfa537c17d02f629ba897c18b22813ffe245840f07aa3ffa213c48b081e44bc213526b81d2077a931c58324c53eb60ae852503623eb280ec36d07451ee63dc901ca32f0dd407481e0a03b465c2dc85070a1240728cbc55d0ab60de48cb83790f4149a61ba81e0a4cf14d426085bc97f315f40be8bf8a4cb0dbc1d150f7836243da931c4bb0b75498629a84bf0b79497e2eb8682a4bb0ddc3d24fad82fe3eb488d461987aa186292dc2d31d41496632584c30809495e28485b8a4ab49541458281052e372292ad2551b5e0a1476a525584fa0a446d652539bd20a147995251808a493e303822490af05ec7d690f68c3301b442b46178c32185c28e4a4f8a4214942918a4ea49b1aa4236524b909e10b2914c5f924514926140828b1e69491e3018224a48705f40cb4b5f96be490c558524596660dac57a524386d62f9a920c3af09c948fe06c8e14a47b12b42dd523b8a6a16e291cc3eb1d6138566bb8cf90216385291bc49b0b4948d6396878682ef162c33d844e82e305dc0068170a46703e47df507da0fa201a918c53b0c8e1002807c4bd0285219e0058096900305ec0d8852502ba15f48ca84e710be219c7f28801201e0722917c523084d001e1d88841000d48b602080c6a45702bc01152298bee1e1a913c379218148960bd858ca44703e4238522182ba421290fc65d0fa548760bd921b82ba163290cc4ad0d421be290bd18708c1485634f87a2a42715642da52119f46483e8bb8874a41b015c884520b875615c2904c69f0f49481e2ba85a0a40b200c7d1435f86be1e6245ac61520ad1e5645a8794a05b06ec816520380820892900c07f0116008a322c63b0c8a178a8ffc3770f4147f617891fb8ede0d828d6c0d9235a08528fcc54f085947de13b8362a3eb036408951f381b20722833c06b20cd47c64208814a3df18041e651ed836234ba8f5c1b1039547a61f1851ca3cf02f41d78d9ca36b46d40e451e5a1a21ad421651e3882a115a7e2cfc50b45478606c8e18a3bf029406351dd8ede1e9a8edc3d708d1441633b9104a3b31ce438451d78a0e146c0d651d58c16474e02183caa3a315b422a51cf808618141e7512387aa448a8e6c5750a4212241d79142a3970f3c3008454a393078c077c0ef01ea008a436c6a110d9471e1168062a38b200c2d051c38f521d8c8e0c73b0f3d46fe05e8deea37b190c2f151bb882211c28dcc609114139ee7598e7b047639ba8dbc85910f546d627d845ea36711dc89151b1875a101a8d7c68d08c2085427d91ad8a9e07228d5c3d7099946a635386a31035469e32b8682a34b1fec0e251a38a2e11c28c1c0bd2305468642c88b70f31467e02183cca33b16440be87370fb622e43c9519b8d4211a28ccc45d21421e4a42bc17b01b206548328856a32f146c0ee5195911a139a8c9c721208946462b58456a31f00f404b518d812e00540b6518b871646263b787a0a30f21644045185a1ea15c28c1c57f0ff6213c0e2854f0851460601f80c6a2ff104c2f142f38e860bcc384517d8a9a1e4a8bdc27506c545e604583bf080545de7f288b10f2b1e5469748998a5a22628bac35b0ae145ce0dd81e2a2e300e404b516f803205b28b6c03708a1215e403885710fd224e42788930d8945ae1e98fd8a2d3004c04b516787ae11aa8b2d0cd21ea1e228b1c3d308c1458620a8450a2bf22bc04b515d8716078a8adc5ff0d0145662098570a2af029406751558a6e1f1c2de51518b0a45428a9c5370f8e16d28a8c5370f7a16d28a7c0ed08d945360768146a29705ec0d881c8a2931a8423651478af2168c0d8914590ea3f940e44427875e1394213885110c9450e2728fcf10ee16821f7c57b075e0fbc27251418312008a89fc56d08e144f61c590c0a27718141e65139882211a289bc40f08bd44d62a7845e9fa316847e884e6a26706240ac47dd8afe05743ee51318bf60f32897c6b108b922364468194a25b08ac164512b8152033a894c66304f1449e0248609044944963b1879e8e371c6c3cf5123881e1172890c5792231447e822904d02d6) (ReplayFast.packedGroup 6 0xaa42cb82e7026a04b46428c7908b62b4c3ac8bec950f32a41408c80939b0b5c4d182a326aa097c9b249a39346273411a825504be09b41358c8b18ee330c6368bf6939b2a1c4d1859713a60a946198a89151a273417086e713b233040839326939b165c5438a8d1346274c1538cc705ce2eac664875919861adc4e64a8d9512268c54389d3054a30cc1538cc708b6330437389cd05cd2a264d18cc5194a0a649b08bfd18ed2a1e4d1933293a7158c2b08c9706c64d841428c14939f314c1438281151127365478c589347158c2b0859906d20d0c4e789a3054a2a1a4d1c5990686165c4e78baf0b362a8c4d189d313c64c6c4e649d3951a274c2cc83430b2e273c5d78595177a0b641708bc109062a3c61449d393460d0c4e789d30b32165c5d78595177a30dc16c82e115ba2f042418a8f18be04ec5f58bfd16e52a3e2af8555026204f460c829d052e33449a58c78951b0d0c4e7859906d2158c2b08a8786c62dca4e9c5990b2e2ebc15682ab054230bc6548c3708b6314c09e8c9c939f0d0c4d183690ac615844e782ad05560a841b18a87185d273e1a183690ac615844e78a8d266a0d842aa8503060e0c2482683490b2a166c4e94a8d86860da428985950a2a166c2aa850306560cc41838309209a274e0fd8c3c939f0d0c199836b06d2165c2b185610b2a4cd45a68b5106c60a9c15289cf16a60b844e280d9090a30d43778c3a939f16541b58b510b2e2d34346848318d230e466980d9027a27124e6d337054a314a4d1c3690ac615842cc859504e20d8c99682dd05be268c4e68b8706d60cb45a249cd8ac615841b4827106c64cb416e82df0b322a341d08287050a27345c58a9313a527362b1856106d209c41b1932d05ba0b7c4d18a8d07420a14143935f0b2e2a3c6008b43139a273c2418c229687165c06c8b791527126c6114a8f86d60b7c159832d168633745a34a8d8ac615841b4827106c64d7c1408287050a2a266258c0726c631924d1c2cd0b2e16642ca859b15262a3c5448a8d13460a1c241868d0d8a226c43e8f9f068227fa611c5970b2a335466d92cf18454cb62b1856106d209c41b19338986f165c2cc859b15462ebc06c89e2950f165c2cc85950b362dcc5438b6d16d203644e482e1265a2dba600c281050e0a146158c3726c630029afc23505ae4d7a60dc285183532966528c14a69f0a843124ca5853a3312646c211041e0d9263dc28105323292177cc570516312a102c20505dd31b6102802b0bd60bbc817820297fb158c2b0830517df4d3c1b04bed97de31b463d824117d92fbe6468bef04762ff2646c239048e3232906c12d24194dae2b1856106c20ad41b24cb5851632d265fccbf051632129b4c20f04f217640115367801e033a9b2cc530502312a657ccaf050232129b0d361198a406c64b828118ee4d8e02092cca6c30a1c14c8c9718ee02a413c80410b9208829afd335065e2b2a9aec5fd26b701041105359825607f29a4d349180d4d5e15d8364a6ab16542cd834505b207fa175c6fd05d54d4e9a98c130516302a9a9c297052231d29a8c5fd04d231ae01d822084bb0974635534f85460d929a6c5d10d054d2e97e8fe908a14d2614b8c4aa68f0c443c4534598ae0a4460353438dc20b9a9a0c1a503f54cfe2ea823100454cf630d8232a677015c02982c4a6730ccc99a4c3d8b362a6c500815d18794cde06c8c28a66b16642cd932b96824cac5b94c6b8c36313e02b823297d7313c625823917d50e5e1ca839718d5322699a8c8917ea08e463a5335a66a08dc11e8beca66b2fbc1218c6ca66733241d08c58a6630134039532f81fa07e25bdd02f16f54cb6346848318d204f46694cdd8d1a3372995c36b150d4ca62ca859b026e07f2993c5950b3631645fb81a903fd4c9635c860f0c594c8e1a9838c96f701441134b438b2e16645bd836b1685089e3098226a6430ccc1c6531f836215e40e2531d835207ea903c521240d4c6e2ca859b03f94c662ca859b262f0d240fd531595ae2b4c23b8ad0a627089c40ec62d10d62072988c05301f54c3e29c85b8a61b180c97e87c30d0d49ae1ba926aa61714e40f8906ca6130f5423e845ea60f120c10a526b83d649aa982c70305fd4ab601b811925592f465e88bcb08fa2f625e2c48f17894c0e23c847f17912f16241849517892f4623b848917a1464e32b867e9f9b14c42c491928d331a641ee846881e303c47e651858b1646128fac47b23e9218e273886321654c062fb85ff0ebd4bfe293847d0b41468629382ec9fff1a347ff873723414bf632e92fb8c061a0a97cc041019d4bde095813908a14bd62c4858b11414bce007801b018d34d628b85071a693b2630086050f0d34d6203840102721332690cd35048a08fc1248d209a6b3b24123823b1a694bc697892f29d933b2469252f39de20a5c6f552f185160a446de52ef801a0322976d2ed04fa0a2c76d52ed9dd20a0479652eba5d6378c1458db6a5d70a5c1488ee8a5d3162c33e878a9cfb346473e82391ce14b9e01c809aa5cb4b8c77082971bb14b8e14282811b794b8614282811b694b7e6e782971db14b766d482971ced4b6e96d8285052e3b7296dcdd3050236e296cc6030f0d4b5e0b78316a5ab002c00c816ea5a7002400a816ea5a3007400880cea59f11142664ef3838215c2771cee305160a4c7794ee39dc6))) (q (q (ReplayFast.packedGroup 6 0x130c37d53899d42347c1218e76a3630f4c8d8538788ee44da9c2c40f26e538c66f58d5901fe38c29c1c37b04560b6c16443c98c020f229c0c72d0e3a178a9bfc3d507dd4df629a84a70b694dee1b193798cce106a9bbc47b1f854dd634591dca6e711ec22f4d698a5a35a29b8c53507ae129c20150178752405a9b7ce370b66387a9b6c7e5022940de2469036a6d714b4945913aa47b18042fb84008e8f1d1c1c487a68b27124c05f866d0859154e3da869d095a48f47f085b489ef164c20780d908f6450c0e484f70aa620129b2ccf119ee16cc6725361895e18829afc74707121e929acc72d0e3a40e29aac37b05914d2e2558fd6a6930244204533f80824ae299cc5c504654cde20386df0805267e508806f133d4cd61b68a38a37301248dc53339d920f22996c2d11d354ca6187804504454c9e2ff8828a64319b4364531d8b9e176c341531b9ed60a2c786513b8a5a35a489d8b86a63319b416980bf1bc9497e2e5925ea61b0a2c787442f8cba09e2215c42b0a8210ba898c0e5045a0b121fdc3fb22614c0e0a98360a5f308b413752e181b2117a96fc60726b5140e2818570a59f16647f380a90ae21db413c52c78bfe180427852c587b61022958c4772561032e05480caa573181c1114795900e1e52944cf3505163b8292bc3df08e149463b1878aa49712c4350914e99ab02bc16444a989523352904c3d90c4931ee63d9208a4833d141438f8a91ef12a447b523188ee2eaa8d5c40723561012070c3d701c148361d78f7aa3fb0d7419182c2a38f1aac3d3856b237b11b423883d709a1464e24892b093db12244f651798f1a13a629784e8a2cf181c3c64d378a6a129c69b5143881e03640e4918708bd430e7b68e9b0b663d72429c853113538b677582811e5d38a671482811c5941be13c85c9044940b61d484d90a393f4633686c49f8f3f1c7b386df1ed93f1e37486e31ec50aa615682a90f4d056617a81589f3f37a42718d8882b306040ac4f839dca0a647ab4cb9997208ca791c3db238d3c6658f868d16313b461ed80629d9b014c01b809893ef124c247847913ed35ce269857b0aa523de35091da91eb23d447b8022920f241c48480229a730e0493d4d2183be07842ae925699bb03b466dc4ab22cd33563508fd68e831d1c3a082fe99a714d425385b699a306341c381e099931a3423c86c4998f12bc2db85050a1211ac2b681da998b15ec9204cc385b24a22660c579241d0fbe29183ee915317dc4544cb9841a4cfa5e8cbc517a132d62419302995f15d47e84ca98cba4c3226ac52f22f10dfe1bf91fc829b13540a64c6d8b3231b212bc257241910662c192c681e310640784ca581524be2650c03b25710df61be902c993b14842ba914298ff060c63f4b878a5a2e1a64bc53925891ee60f787b899170c549284c858a5e430a640c76921351e5e17b90548a9b1a342a687968b3f167c24a887b112e1b2263fc1e720f131ee3a2874120ae408c3d1445d88fa0f5422e4c7980b20fdc1f14889881e222263bc1bb0b361da42c5857098eb06ec0ed4c71881e4c22636c4d9075214fc39d851c98d30ddc86044c788e2131a632c7bf18b31c8c3c34c539e8609f47ae4983930619b44c94c4b8a5a16048224c1987560ea425780ed08d522ce60c88b30482091c7684c3d8f9614dc2c185b8983712dc60d46b59f023d6c35a8f82987709841104c398ade1e2a60ccd731e4608e478345a79a4230642d38ecd048634e261bd2e125bd30d60358f9c9867004400e80c7019e05de25e8176985f084c14c92da86ab0d542b84c2b8ed21e2a4bec7690ae125d6251817692e725cc23b848912e925ce4be847d12e505de1d383ab02ed308e2bb8477081e492c9034c1b874e0ea4047853d080530666908d551dd208e478c4c15874e0ea49184c0b84c64d72603c53109d5061e29f84d907521cfc0c3851c9803257c1d7896497fb02a413c40e181c210642354bf78f5e47025f6d1930cfe19643cf442787aa15fc29583af02ba13941f7885f10aa109a5f5c4a91f8d2e2e34586270de52e1e2c084ea96f318e48de4b738a8615448374b45879e113a5a1cb4304fa0a2c6384b4398ea0a046494aa386da406a549ca93072e32fa549c9a3072e0e7c1774a8f85ea0d82546c0091513004c06549d393a60a2c14c8cb893a731d41498c7e93470e5c4d1834913a50f46021860107a12a1e4ee8ba1091a2e524e9c5950b3607ec17749cf996a31e24e6c69b0d2a178a4d1c34704160e5c4d18305061e273411085c90b9a180c4e789d3150e315c1498c64950f16542cd935893a716542cd931d2689273e28a856302b20e5c4e780a926324d124e7c5630ac2144428a802304f20d849b582bb00c527361cb85950b36010498b93449347158c2b0830506ca268c99c89d293471584182856306ca16642cd9320872f16642cd89a3150e0e5c16e8bfd26410e5e4d1839713460a8c4e6931b18a60a144e74a8793460e3c4e689a305620abc15182a9150e2a245468a9305ce32bc98c8aa3151e04d49a44aa38b2e116c5698bab0d6e1d645f68ca1025a306a549c9a305462a2463d86e5195d2a3e1408c9c951b30046174a8993460a8c1588a87139a0abc154859718e230ac143828518fe2a2437386e118f2116c5698bed2652273a544c9a3054631c41428c0b055e30ac1588a87139a) (ReplayFast.packedGroup 6 0x2c04c52db8026002c04a4dada5b60a741438dac8dff1bfc3828316a8cf04b4a32c0371fa9518e2f98031040551860058220a8bf17ac10152afa55e4ab4201545d8ade078aa2dc4c10a6a16d2a2cc1f1261d4276295909c80fb14f480b802300fa100a7ffc36b1ffd4fa635086f6a78b06dc0ed536d81b24fa49b651b583e64c3a3c7c8551fca06c48da40eb895e03aa388c08f0a7a161c1db85e5096e4f142018163202e030c8b0415f8296138c37e815f0f1e1c42121c23904863c6aa2ad45528af46ac26854558a7614dc2685453882e11c2a28c6b90d7e3e52a27c875289b1a348f25145836245142d2531f8af24c7c3fd88770b49512e0f68fdea733124405f84fd25974b2c08a5275870a06ec8c48fb50a3649d24dcc4831371088e10593990445512601d94478bfa088aa22d4451ece1adc7b054458d761ae47c252698306079c93454438bd20814a20c3b110722062a1fc26b03520252a11c5f51b7320441014daf9b7236ba66accd504f13ebe0dd876f1f5d4e4e2979392a573199413c4c5f98ba317c2b851e590aa22c410a50a18d3a1d8c5fb4e7586224ae271fc05704a2026a6dcc28b05320a5c6f24daf9b720a4c14e8dae9b733bac1488db89a6f39d471f84e31cd9331e3b185850f5a1e2218fc737063d13f62bb84910b4913e60a8816c88cb135c26d873288c719340498d36842b118410a84f922f903ae0758cc703da15642ae846b0a32076a176c6a127e1073e24293e910ea508c17641cd839e073427d84fd0a9e154423190a108c9216e207847b01b215fc05e81b10392216c4028809109e1f9c8f2543d8ede1e7aa1dc00d00120bfc2e98232a8730fac1d8543781fa4fd45ca8499177150d62c4872120c150ce2629154a86314dc3d885b8a85f057442b542d8d1a387a90ac7630f521aac8e040f781ee4852a15c6410c6e415aa12c4b50c8e19ec37853e990aa3f949f442ed8b4a0bb42a09424a30f121489ad13510ea461a455c7250a6222aa791c07f1e45331e0f68cc6915314ec45447b786ee1eda662c52319893b3608c8ecca197433486548638afa218a950c48125411f7629287dca32b14948ca4bfb88ea2fea213c479084d4e9e9d38450a8531be421e86f2a84f1c84825541b80ca501e3268406959b01ac56652e182fe501a8c3c0d9090a506c17685450a8213cc0e6918725c14d5e9ab8360a84b13d442d54238a8a169242dc0d910b60852a10d40d06c1507e3559416a35b0364242941b0b4a0da443a87a71fca215434591aca83b45dca0851a1892e4682a0dc4850b4a44d443a54198c6e0f64200515f80020f7c8af51e9831e47a2a0bc38323b9505634f8bf6a827181c399459f8c52167aa08c8750b49200e40185a4935b26b40368adea81f17fc39950bd87560e9c22b4e2f8ed242f26bfcd7f021638ba93bc76924ed503626e84db05fd502e285846aa7fb1a349fe53d78f3213e42a653cd84ea02da9c8c2e12721495e7df82b327c548562089256a0cf3efc5864b97a0ce4f345cb5067892a4f5a5b9c49b20cd1ede3db9214901714a40bd836b0e6e483c5b98545101550263df90d6a80f1cdc405504f8a62413aa02c64708094e4694281428d271dcc3499390a26b21547f280d9039e073427d9134a80717ec37a53918b2e1044251939122714ffe1458f0281c312ac070463f8c7e4ffaa00c7691f621b8c3c4432b8a120caa9ffc6330bc54ff624186c4a417136490553fb93aa4fe62428b90a7eb4fd44ea849b172d4fde22b84530822133a23ec49708fa27629fac497092a277a9f9c67b096a113a9f8c0ed094a4fbe208846c9f4b14f47d253e7893612145ad50b18b2e42c21e1c3c309d523de20888f6a3771a2c1e991baa35f03648d751ada7ce46b29f6c839110946b624291aca7d303649f453eb85a63f429f4d1ad27cf13ec23053e585a61b229f1c411093e476a9f0c383214d4f7e2cb869921194f7624285770b4221d47f28855236942362f18fd3211946d620780d923694f6e09981310df5427e2c5909ea79b12549e64d679ace3bfc11c8f1ca7470b649d14fc58af23f1498f53d98ec61d1a9ebc483172142262878185211148c62479230a2f740248bd53d582ba139a9e9c15d161d47367cd80ce9ae705748e6441f883e35ca9e8d04d09e214bc7f753cf892a123c5c753cd88fa2eaa9e5c60111414c861689320a6ab39dc11b8e8082eb01140ba422b84564d5214dc29b1d354f2624a82eca3670f548d0887510aa46ca9e3c0450439058668f8e7704723a020acc16102b14f1629e816727254f0e2c287c1098a16ea9e0c211041e0d729dfc0431d92228285ac72f21694ef62c4872f1f621b8c640486d81da21b29ddc55b0f414ee60e18da8a76f039c80453b581be051a9d9c3d508ea0fc29d8c3831f694ebe3cf879720454eb613a82caa75718042ff9044a75300fc0b7485b90b620340e453a78c021a02415c55b10554e962e88680a7474a1409f53a1810604fa9cfc0bd075e21c20acc1bd02b1472e8e58450a73b12ec310517ba2f6008a9cdc4bd08a54e662e68022a72f125c08b47318e620f0427844b98b0612e42db441b9f36106a9cad28b01914e4e1df88af25164aac02545538aa61a7425685590ab611a428b879ea24711d489153918a1615c29c7c4a10b6d4e3629c85b68cd3104c13b8668a717)) (q (ReplayFast.packedGroup 6 0x18345ab852b00da1fcc2c0852d02b644ec9b593648fff02f43c787e523e91836a578a31138e2d645648a83000e20045ae81c50ffe1832564c1c5000e52bc51881ef20f205e456490e916b92b2681b81c489f705ac9c941c595f2001ca578a3116c215e4294912110ee3f3c9ea8b5d038a2d6456484fb02b62112564c007295e28c45b085790a52448443b8fcf27aa1ca45ae44fb800e52bc5188b610af214a489088771f9e4f545ae81c516b2161c43c906521e2271c8258b5700da065427d83f1075a2a262989044908b1ca482741c5800e52bc5188b610af214a489088771f9e4f545ae81c50fff1ca457c47fd812e00020e2c9c7017a10745b08007295e28c40e28b5709a201b46fe8d6d006e2a2404b41c5800e52bc51885790a52448443b8fcf27aa2d744e3852f16c6162482694b32089001ea578a31138e1c2c0038a8302f606c456487fd00da2d5c3ff8b610af2448443a88771fca1fec0e480ff128207145ae815b0a5e41342c48b628fff271ca578a310ffa01b45ab80651592001c541870b0ffe2d648708c9d1f651ffe0d894af146202f43068b5d02ba14944388941075a1fe49b8878f16b5183605e857f036252bc518817b189635a41d6815b230642cc40287ff0c1a07244288b5b01a610a42068fb88ffb2b240038a83036252bc518817b0e16271c9b98b5d22e22d642bf80bd27ce312c6b483ad02b6460c8598805108a1fc43ff860d039206544288b5b01a614ac21487fd16ae10347db53e7a2e22d642bf8ac9000e2a0ca578a3102f63e745b05171938e001c5418ac926e62d74a578a3102f61c2c8258b570a5645c40ca815b298145c64e3800715062b249b98b5d0e16412c0d894af146205ec3f790651fca21e48f981c922422d6c0698b611fb212846b483df22e200029b9c1b1295e28c40bd857d02ba14940ca87ef0fe241947f287fb1f9e21e48f98941216613948908b5b01722d641d68b61082247e62c184a108a12b260038a83036252bc518817b0e16271c56491f916ba057429281950fde1fc47f287fb0392040c4a051f9938e1c2c0038473295e52e45b0852d0b0216dc2da8c9d8f9607da564c1b1295e28c40bd806d021a041c5ab81c9100a1fec4a08b5d2972412c5b08b59295635a24a0c57d02ba07120dac64d2939001e00384731592271c5a98b63036a2d842c281ef127f1f142dd41b581f24f9a0d9c53703de1f2c2de406788e64542003c00729762d82003d4af14624dcc5ae852502ba2b2406989c7128224fc9038c9d110217c43f491f90176044c437806900da019c0d981b5000d47e6a578a31138e4dcc5ae920711021fa443b884f02ba14942be8ac901a602f48fc829302294dce56480d3297e03e49b954b9892e1244a5c5373a95e28c45b0870b138e2d6c9f39493224221e483294c302b64dcc5ac904b16ae01b40c95373a95e28c489088810fd221dc427887510aa02f4207937726e631c408983ad07a62d5c032852f0805530ea578a3127ce448443b884f10ea21545ad870b29822d649bb8c71075a2d5c29784eea9831c2c82754bf8a5a2d4c5b1909583de425281bc1ef1a051ff6a578a3107a60f5c5ab852b206d18363ff88510ffa43c4a578a3126ee2d648258b570a5601b4240860ca6ef15fc05e937695932b24a5dcb5303de52eca5ec7cb0a6e16e2a5dc58516c52b265a38b5306de2b248b954b996b2412c5ab50b9a1724132a58c5890ae12b265b08179138e52c42bc94af159228c2a5bc1f10d1107760dd818303ca0772a5ac183070245caa58d4b1092e2d5a873c2cf21cd52ce1d6815b230552c624893e71f7e2d62a56c35d295a0d8aa57c34d16a552b60de9304a957056c85954a98c2e193aa53d2cb0b4946a68d491c2a72f01b49cb54a581d234e261ac2dd07452b2661a8ac8a94717ec3af51038a76440aa50c5170805527e2b6855d096e0eec06284509593527c5a9834b1591527e19b833b15b1527629d8408a7771cec9dd9430a87317a4a1c549b83761dbc1c283629acf3cec76582411acd3cee10982471acd351679d83eb1a89526629b85bca92f0e2c07c87a70ad615bc238851903c547e605e91f910dd03467f3865d01a209e2a4ac0ff0329524e266904b099d5246108820f06cd0c0626d8300a543060c0ed41d1a54207429d2d3a515b20b4c4d453a5859e0b444ef51959b2e03fc68a441b883615c2424c8491cd542262e393a490933a0c1418d968303060484447f5817a360a39ac3d50b1e14ac269815d0afa46540ca870b0fde1fd443488490e6a438c313875ea91f04c408e81daa91b06e40ed548b819a162c7cd548984c641fa1b8c371218148d633b9234a8e707a4a3954878bc63f4c38c82f723b14cf612d933ca7db4fb4317538f8b064e3a4edc48f0b4926ee4dd834313b552163dd8c5891071cec3d888829047208c3b58bf6a907479443a548187020d82a3fc6790bc544ee2c088af227551f60c6907383ba41cc0f1547b86da09e2a3cc73b0f4927a696384f1209a112c297919e935b17c4a38499f933e26b4038806b13d1267e4cf8a4ca8ef17ec1e7547588420fa41d854738a7216f2a38c4e3202a228e45187128e1f138c3879014893b1acc22d849c864f1424193805ea8df1744327405f88b208cc02f851c96f72dec101546d818e029c0ed546b972a12045d454698026) (ReplayFast.packedGroup 6 0x166491354f99cca39242d98e5e8bcb056c0ae85e5131553d6a7a890aa44f489ca7a51e188f64782798cf3105163b7aa7bcf2b05163b62a7ac76310ad53ce0f69262a9e3036471c4621898a07b43104e1382ba384aa77cb871916312aa03c06d280e14ec4ae5407874e0ea4032806d280e2572489c06d00d6244aa76c337128553ae49485d90baa1abc34686ad099a3e323dac3a702b605743da898ca9d321d495848c5866e2312a73c2c929cb0d2c119525d8e761ecc92e4dad985e36b28e2d1c523d5241e1d380110042007400b89011f9a241aa71c5790afa261a4bdc3a712ee3f344bd54e185621e826bbc0d91aed41b60f6906ca9bf51244b244f782f613daa6ec73b0f5e20aa97fd2ff0b4a238c2398483182a23aaa6dc18318d953661d389891f9a264aa6bc4bf182953566ad8fb312f1356e29b87c71ab5534e2618c14a47348e475e54d1874e26347e68994930f0e9c4c354cf8d1a39224c3c98f1f9a261aa66c73b0f5e40faa24c3a7002200845c38c4b24171ca40b6511f8e7e447a4b0c76924151ed629887b4925324a44b041698e5205a2905c59b0376482a0b4c53302d1447e2ca8537205909a6134944892530d0c4945037a06e447aa65c1eb0fad52ae0f594aaa9931cfc2cd818d2059531e2b385610a394b2e96585a09873157461c54c58ed242b43c554c38b124112a60c5830b6952fe09980cca97700340e046538b0a16d206dc65301b552e629b87b10ebd4ece1328e7496b32d646d0488d8a462234662485182023392421ce750ebd117e1ea83af081e4ecc421845e88532144214501da03a0e9c7e6501d8a62407296cc31125b208828cbc1eb0b3603a4a52926b232e0b74a5c85690372142428d805f0ba2187c13c82c6a97307ac07494a524d60b7416082c9037244a2a59c58b216152ae0dd876906de077c1b182a524c9528e241868d150541e684a850920f149463d69250a907102420283bb202d0bce38e82f2a8e315b422747b58e5213ba2a9c7b50aa505a60b484eea8d30d340fe54398306079482d542f8e5235a29ebc8b110aa1a3424393d68fff11ec3ff5423909a10b2a10c18301d2076a0e6c68d042a03640e653e78376424c1c2851b1f5e077a9eac0f91a7140be8178204a6e70574662536583da50ca90bc3d50d1a036490b91f2a62713148a850838a56420a955c17b0fb948962c191b49aef02f46bb51f5a556493a8c6c4dd24dd3fe63b28ff924bd00e601c918ca083410484b5189805a50e28c1c4b708a922d639d9479116a1e825fdc3af17f50f2e02383caa2eb06c4292942ea2cb14a40be8d3ca03b3f3439085891d9245927f8c2df2039215e00e80210382482a419d2b725861e1a3f1c1b110ad1c6e2c487630e351a3e32b86d10d050fee21f83fa8c27010c7f843298a3a0ca499c40db8d66184c22d80db0d1e20cc3f1415f8bde057a40ec241103945c643487e4a2d700dc09691dea2bf0a1c8af481d8c220fac01685ef28860814336881ca2bf457c3358e6922d60f948b88e8516a601041498e8304be45d410e830f1c8145d60199174a02b00cc80a5171a2be39a47f4825f22e145ae8af8e6922e2097c8af8e690cd645ac744935d16a545ae8af8e6922d645f6022830f043945ae8b58d1322be39a47f48e8507d600b43358e4116a645d67f48e850bde4b7ca388e8ca2d745ac8b8c2931d0545ae8af8e69007619ac1308b53025a51a4063515f8cd640da0d0c05503420252175c23b0c220144989414b82960baa815c0a520552d4e5a98d95050e368a88fce69050e39ca872c4e31d5940de14c82811d15001637080049f6f508c4424c3b807630ea668ccd11adb0a1414b8e6899a30a1413f8b530c06097c99481c31c8132761888b6384be4ada5b0c2851d1d2d7612f8fe896b30a147444b53853a0a14745427f819a2d645a9427b84fe365413d8d9284ff0a3413f8e6896b30a4413e8d9496a7033474182851b2d2d1e748887389c600cc37e8872842b203445d880910b20364346821490bf14d4253921323b520f642f8cc48faf03a466847d1840207f40c191728e1b44bc28e45c3a1ca3a620e8c17f0e6e0dac0e843a587aa1204230414d874a17c41d88837107a1f5c38685c30dfa05343e84a83a906481a518c53f0e761ebc411875e85e71d94179445da2fa1172272c15d09c9001e003815b16c652bc518815d20ee2d72003cb63000e2a0c5b0858515922d4a541cb53168e001c5ac8a8316b707aca524b59a95e48945184b578a76100a42fc85f10aa448a57cc7b10e764622564c1f52979271e2c0852d0e52312ca51911e90c70d648ba47f38b1650243b48c7706de50820e4c57d27a9001e0e48007138e52bc51887f316c215e429484970922038c5ab8b5910ee3f3c9ea8b5d284e2d8a3f9c1c908e645445b1460d8b0a435a0e4c1c916a50fc639d918a839307245a343ad82ba149443141c98c1a07145648a830fe607244e394af146201b41f841c9938e52bc518800710022d740e281c9100e202487890650fce0eb23f9d4af146214ac1f8cb570f963eca1d6d4af146205ec0ca815b03862e1c2f28113075a2d5c06980d907e245ac5ad41c9838a271ca578a31000e20045ae85810a5a06c40bd91f303922d6c06984a11f7e457c7ec460d938e52bc518800715922a0c4008b5d036205ec0e28b59017a)))) (q (q (q (ReplayFast.packedGroup 6 0x15062ce8905130213fe0fe91e0838b065c49480d712ae071439d8485121244d40e7836926e907162ce8929090a07120cbc59d099a005c00e80fb1252035c0cb84ff01b2242227fc5cd0bb219fc24289831c69065e2ce84cd002e007407d892901ae12143df819729e223e20cbc7bf0b3a133400b801d01f624a406b8485105a065c06c890529d6242a0cbc4851c7106560348197032a05340e4c343125d05361b781bb0299065e0348197032a24a406b84850b3a0e9c00883a9003a257c4b785771f9a25940648521017a168443b8881109e1fa49bb8c0112ba14ec0e48647080e019408980d3070211863e88d38839325c449485d90baa1334356896b0d1a37ea0e2c9950f9e53ac4c94197832a20b4862896e832b035c4a685771252121443088dd223221e48328957032a1eec1d38fcd129e14842ce95011266532429d894b099248320cac92901ae12142ce83a700220ea400b84cd12a611843fe894b10f614ec2018401112e189c3268095121a536c16a90bf12b1064e326809482ef14ec20340d7918e232c06b81bb06de234c0a6c5dd00421da41a18361066e0bfa06bc8cf125211dc2bb88031196231c45f882d11aa47b446240d5866e5392034c17700d2232c0bb88d30b16064ca0488c280d305dc2ce806901aa51a449480d701b203541a688fa81af005c0bb801d01aa03ec49481931852061c06b8195029a251461481871c42073c34689350f9252ba0cac59d0e761dbca7191ac829b035c4948485226a0dac1a6897081af005c0bb801d01aa03ec61483a71c2e14fc008814d18da40b406b891b0e9a23f470d83eb19f20d3c04c414d802e05dc00e80d501f630a40c38021002223d40c98179029a20b447d414d802e05dc00e80fb184a24a42c7890b0e6e035c48d88fd07aa149c27f886910b221d498485410f35035e48589290bb2175448286ad285903560c983ab09b231dc63f896e80d3064c1d584d900d2035463b88ec81ab24a4242920b11ce481c43a8fe511ae06c48f9817f11b20ccc46d406980d205dc0c987b50b3a03546b58337040103562948929090a1674a7185a100220084905816f02ee005c04b80d50d5e133c06b814d211625da0a6c87920ca540206bc937127601b40ae8d0a81ab0044010816f002e025c242859d01aa071449b893b00da05746868d090f92080206ac529090a1674a7185a110f241940be85292486057484e897680d31ed42948929090a16741d383a90a76246ca6494e32416168443c906500d2001c48b817d1a7a0654a0d891880d314a449484850b3a064c3da891b0a7653240cb94e30b4221e483288771f9e21d445885d90baa05dc100882d0d5a0dbc0088021241605bc1f283ab09b231dc20e83a712621a348f280d301ae03548b981790bca262ca768e5b032a07243c980690aa20532498c98d244225120cbc7b50a7653240c98529125212142ce94e32416168443c9065032e245e29d8529074e0ea40ae893b02fa459448b864d080e01940cc4197a0b605e40cb47b582ee167449480110042538c90581f902de1ed448d89311202057472690e30f522422498c529090a1674a7185a110ea3f9449847b58a5212142d088751fca0044010816f0b3a07e400b80970f6a24c60bd81b123e51ed647e890100da1ed20c9c1771252231c242819308c2252c3fe887920ca24c446e8529128623e406c817b228d250e294853b074e0ea4a64893302fa4594486864d080e01940ca815b180e05744a74931925205dc463819312a612143fe887510aa3f941d389571f9a162c4a7893112b21a348d793d7150623e41b480d3030607840f3894892631674a7187910b321ceca6d8763235a53d23c9c68d0e6e1e4a3fec3a7240e253c7e6895688c316744a98929118e0f9426787fd11ba118443a91a088c30f5424288551262118472289489263034c06c88f924d225223fec3e5118e12140088017032201b43fe419382ee246c0c9894a923712d460a4193918e064c4a447b582ba34220c9c193069a23720c9c5790f3621e4832819100da482c4a7815d032505de3da891b02ee255a48dc7b51262246c46e80110042482c0b7894f02ba250c4ab4e458d161a3492e89589287254c49485d90baa162c3df922712b21ab4a7f49318f6a252222ec68d08b9246e3da8861869a25223dac91b067a53f42ce87b5126207ea3dac01110c20084905816f1286246c49485d90baa1ed425e86ad1c8a3924475921d131139263468e491d6e238419688d89d6f05744b2832d12553916477921d13191ed600888610042482c0b7859d1286538c49485d90baa540c35694fb10ee21e43fd906525fe120c7228eb70d1a1ed447752ff91d64bfc4c45503a4161674a71817729f621dc43c87fb20ca23b44c592ff8a4206c40bd894102ba451c0ca80b901a601940a050e3921624a42ec85d50d5a533c4824c1b8c52438a4a1d4fd11f624c619b891baa062184494891b132a162c4b894091261246e2ce94e31286246c49a494383620dac660917710164814293887525fe306c4bd491b9286162ca04891aaa0753f447d89090b165024479520b874e004401085310b0e41149058c078b0e301a430c82d10c21ea44b754fda9fa5292a80c15d248553fe3468e64a9fb07ac1d584d918ee25baa7dc0e325fd1ed63da8930a3171cec3d7918aa44f) (ReplayFast.packedGroup 6 0x160c3fa80c9002e053407d819309ce1f2c27b85d52932132c430836d05be0cdca734861925200442ea85cd002e1b5436d8343066e0d341a582250466025c2d3923f11811fd60c9806909ce1f2c0e885830b0216143c889290bb217540fa94330d5a3b142e685d90cfe0e9c3468989130225e41d789831d59064e03484e70f96064c3f8c1f524cd064e03481d10b0a17342ec858329ae19fc3c885d50d5a139c0a689290022007400b80fb0192064c3f8868d130235dc46847f1874e387c75f8eaf1b4a036421288ce832714dc1d380110752005c0f985ab0802064c20144e780d207442c2896e83a31e44034814d1252176400e85d5002e074427387c712d61ab434687f101f6232c06c848726dd1fc629b85950fea1fc40c390df261624d44ae8fff12bd1fd61d383ab075211cc23c847f0b6e257c430895c8fe31a34a6f88e109be0044010815d02de53e2273c1d100d214dc49485b509ce25943f89459098a130425d88e112d62574213895e8fe3074427389291196036400b814d003a03ec03483a70fe2356ca6b895d180238ca273c4e700d11fc63c889290bb217544b586ad0d1a38f2273c3a718961ca449141d180d214dc0a68929003a005c3e58ac9236a16d407d944908e607444dd88e7036205ec2738d5b1f66262490b897689cf0364008801d01921fd44bf41d180d213dc0e88ac90f9646d445e815d0a4a15f427387f121b1139e7e784e70e16418446941d1802201a43e591b5004251240b785370b6a11cc00b814d003a2b2407d892901b2074406487f501b2384c47241d1925203640d8879100d217642ea8d5b1f661ab444888eb11c6485c29181d102f2447c46d489181b214940ae86191c221a34a6a44f780d214dc2ca814d125225243e581b111222374a24894f0a4a15f40ae88c31592215c2da88c70ec211cc27b8619129a3ecc4a548c38b0a255a448cc9712ad21fe0fb868890d316541d584d90b0a25f2430d2f708051cd6441806980d2254439a8991070601a439a89912182263a39ac06912d205344c3834d120623a48ba890306d60cdc49e4551890e08520e4d15f1d3506ce05f8df8829b07240a685370aa242544698011003a15440f794bd0b06032468181b300421cd44a98981131231fc05e88eb02de05746c247358a6e154484a81b30f722654494868d0a6e42542e685d903de52f42c1867f0baa1ee435689831d7d15464a4855120b223840d9896b125200442ec80210baa51244b2816f02ba0e0457c89710d5a533a2a8c8cb125206cc4b584870a6e532449a8011004200740f488e1289205bc0be896502ba154439a8fb30192257c05e8d908e6b25ac49485d90baa1ec42d989710d5a1a3472f455191c2057446585370022005c4ae809700da1cd42d98d0a83670e9c008801d002e1f1c6ad94d7019206cc465895f12ba02f42a881e911c2512404b806d180233ba2a8c8cb12be02f41d392b3180236720d9c1ef1a06004400e8d5b0192535c1d381b3129a231c4a591e7129d06ce0f781b308e6340c29b90950f8e535c6ad89290022177401085cd002e31fc83d809702de0d0c1a587330ebe189c476855102ba24aa2a8c551119e23349bf89ba8aa3244c684414d80d225444b4814d131d072603481c912a22d6c4b441c983da1a24a52895681af224466440d58a6e41b2034c0690aa22522034c06901ae03540e4892910c211dc0dd94a5070221a2430d10f10c121a62bb859d074e07940f585a511c221e483990650a12248c7f189650e5213bc0ad908490c306ec935893484574794a0841c9929a2d6c4af40d581ae01a449480110bb217542e680d5032e07244c0894d0906218435689850d1a257c16e886910ea45dc8f2893901a608ac34192d1044236ba434c5790b4921864a6882d12bd072606a8929032e07244b58861069a23aa430c4770aee446443b87fb036203044a094d8838b19b40e2480386f647f20e4c66d03911ff63df83a28f6b14840ae90d8839324a423b85770b4a21dc427840f038b0304216419792520e9c00885d90042175447c890511f620b4356890b0d1a24244838fcd069a1efc46b816f02ba399206ac0d511f60d0c47940d5925201a406b94d312e607142c780d51292065c0e4895d12be25c449a83d50a4e05fc1b58737256221d47f288690a96446a0e4d4d3039205ec294895d12be0f542bb92b110ea3f9442a887f01a64e0c48880711f39072619e88e081ab534c0e480d50aa30d0c48f40d58a4e1544958887510aa31c406982e506da0b242ea801701a907160e2895f0aa30d0c49341c58d16534c4b98929236607140e4c3431249071634591b329a6071426f897a838b1a2ca69895d12ca448c8db9206832b149c891885529d1035e034819501ae07244b741978e761ebca1e40d7832e005c00e80fb01ae167449483a707520714264853b0c8e101c032855101b2241c47f8485240e22043f492c9059e23ec1a588f08aa312142a888ff120e15dc29085a1017a179644087e9022515461d38fcd090a154490388810fd202ec08945518ffe25fa0e2c485182a071406c8e190b3a15060fe84ff869a07e20e2c3a70022007447f890711fa0ebc06491be832f24a406b8197038a036447d41c5838a065c2ce84cd002e007407d892901ae12142ec85d50a8238e43d486ad1c6e1a3448584ff1309)) (q (ReplayFast.packedGroup 6 0x98c32745f38b1611422e0c4af229d10863b5876d20724a1a161c20d041e0b0a180c00b22dd0aa629882a90e4a1d7a154c5fb0bf24112139c34b158509563b1876f160908a60f4930e84130e2c0fb41ada15606b2102d3a70d09080e26e830083470e048e44173988633642718cca8297083c26d84d90cba180c2f1408189ae142c28093cb079200f4204400384e6082400185c1045100be4108081029500ae0158c6f005e0c3c0148c9102e630fc0d1802f005631bc2b4856709ae4d8c1e88c99060a0c44132826706ca32ac5f88c9f016e138c1f58b74834700a46488291181900be0178c0d005232440158c6f250205ce1498ca2816f135c2858501080e102421f91b8809b00ec132821c805f00a41488c90805300ac63780291ffa00ac12f8c6e805300ac6378cab0052097c015917d18dd00a60158c6f187e097c0148c9f26ba070c6064029987e00ac637825f1fd23264271802f17e200a4285850f0a02189c1f58407009a06440d6839b016e30340209363043a328c182815f192902de26b85650aae02e40608bc708a2115c09e86e705cd01362858501005e189c2038bf119320fac2b284d70aae267c6288131027a303464d845108462f1a017c02b18de00ec13085690ace135c2ab8e75195600bc61f8c3b19423fa4301830519321e341b284e316fd00be01d84d709ba0c3c0d38172805732b4017802b17e2091c315402b805e08d40158cad129e25242ab8501009a0b9c37286eb0f821bbc64f85b7047606a42108c87007a02da026c5570a0204dc09d85b6805f01340178936809b32b44a789490eb2327c02681a305ce09ac12a8bf1190e081440c881128bd068e65689490dca24da026c9490056241c2ab8501026a04c42db402b9292013412a8c8704da327c0d18bf1129617cc01582a9205e080a026ccad05520a5c60681a317e200ac4a7894b0be62524101880f1026205440b87df10d625146438759193e0aac4a98c2d009a24f417386af128524f607e8135127a01ca4a2c2050c571d6464f41a3855232b44a7894b0be625241358297181a04b401b82e722d61b646168ca70c56068c5bd8c8685530aa4656894f12961c2c4a485670aae08d44a28c9f048e1e345f886e505ce04b4483c297181918ae02b862b129102de26c84dd041a015c01185690aca095c04a8123016d0aa615489368c57241c62844219932328c64f85650a16155c2808c9b0802113c1f3842117990aa64a4894f195a1d6464f8953129617cc01786e50f9e1a14154841d0c5632644ab8c9b07ce4fb41d849579292254c4a585f312b220fc409888728c618bc61f83e507d6255c5f84959a00e46241d88c3f17e20f944abc26b0276069c04e462b995a252437282a90d0a00bc4a9894b0be6180421e86811936195c65386b70c5636e444249538c22183c64382ad194d0aa64a485670a1a08ec1548c8692270fac489494f929e25224a8c13d0b69253e1cd8c50929b0574597494b99561d446564949851632424a2c759195900be26b8035005e32641e88c0c928718b4377893d87da326a49dc04d020a01ca0d1c02b00622fc461f8c5109ae13740d1816e927324dc63e828718dd24de14c82811945140e280850281b7041c06d40518206014206dc42101b524ce4998937052609f46e94937852224ce499829d050e3722499cde5050a3cba498c6ef09a124be24b849b1795217642e8493091e27aa42ec9e509362f2241dc55908d117be2468d62893b2e641d78bb486ab4fdc26840a186ae0d52028c0510141036e2f783e91076217424e40a18142036a495c7cf12531d3c3c647438e864062493c15302dd21267cf8dde84f709ec4244925837647ea273c2d309cd247e1f583b2923700cc4d643278a360c9a48cc76f27c1245e1c28fae86f307ac1bc4913805a510a488c579228924363dd901c8c3314ac30c490b8f863fc2272c52509c92426296913a8bdf17bca3a4907826e50fa482c7bb284918363de860c920707bc83c48ff8e7652e247ec7b1277523e62f8901491eb00ec71f48f18f7e50d2477cc1900d123b601d93b291d702d49bc48ab8b0e22aa474c97500d1239e03490ca91cb1dbc9d748e38b1245e246ec47b2285236e24993ea91b315ec91748d78b164fca46ac5272791234e29490d891a316049b548cf8af24712466c03723bd231e0ae8a28852b010c1e8844b252247ba147c28f052a364a1e1c5870785091612288c71dce08fc77f48c7847608dc7ad42459e3a3c5c1228eca8e1f17c438748c588ee27e2461c21f043a17240058278811314f404481ac918303a416448bfa73a160c8708b44917b424c28d905091231aaca4b48618d56060c1c580f9292e078c28b913e9003145ca4e47f586da30d230cc4810c311cd62c285bb0ca613de29c81f689d7141c89244e7817604521d6c6e50dce16f20e8d045062a13aa0cbc30b061a13c20c9c58912c1053628d907280d30534034819311f207440cb8d5b0759065e0c9814d032d0eb647f89090f961a2464b858510d2418448381f511ae06bc38583ad117d07460a688fb032713dc0c981d10e6a25c20e8c19309ee01a427381d08bab07d4a1944e7905a1f2c3448c970b0a4184a6881f511de1c2c40088d483a313dc4168995032713dc0e884e703261774010833706860e4417f90ac832701a40e88011003a) (ReplayFast.packedGroup 6 0x1c143388755001651ec85683430eaa16243e182e50ce2002ca3d834b0022201c3c186770cd615643958a8f041e0cdc0b892b728762f2c831910b2666012c09082c922921b2c50e80c1143e11dc611824514211c1640381eb0eaa1e0c33886770ab2155c2aa872b151e083c19b82e50f8630cca5f8aa30152046c65280cf025645248568901001200341a5870505ee063ca1d910b11ce0b243ae868b0b4e282c507819514191d564a18a8f0f861e2c53a80a920361d540674a75928629d456f87558f860db43c5880703d619c433b8789041e0cdc1728009001a00440c7901106c215a42b187530eaa1c5440d85c517e12b7e3e189430f121e2c57187c305ca4bc253ac7c312861e2c40386770f12083c172842f0016007453a86df02722b7c418822f04de2b8e188924694eb3f9c3e1878b085e02cc0098019003a002c3c4820f05ca4e4453a92a315bf19c440d4a758f1619dc110809b0c66424426d8989a6a615c2319c69b0c661be24a1c20f0ed21d943b392b90026002c00c801d015229d484889430dbe18fc31a809b2721250e53a8807041e1da495c87650cee303c00e90910ade49ac00983370032063c3b387630ac2159c39582e50f861be4239839119aa17141a1851f142e27f44c4894294eb1da495c801d0ece083c17287c30f0e29d4379869b10352aa64858278932302a44c84a8f85ca1f0c93b84bd0cf63f9c37b92bd213d29de4e686f894eb1f0c3c3820f12ed299e3e187870e2a1f0c3c38607181d2986331820f186625da476c8070f861e1c17283a311da02a460c947a91db1f0c3c382e51b5e0c44419826711da1bcc15f813e900f1f0c17283a30ce22a8ca3d80af028a130c1a58a608e571cac33b82e50f86201c479d01b085e002c1a588308fbb0e4433d890d06960d0c18f87dc9063088497848078e5619ec3388831098623cc3e194ab18d214a4107833705ca0d2c1a18a61074604cc18f88068fdf1da43f74a65997240245474a61a8f62a8c1c88013001602bc04d813e91e7083c4864831841e24343e194ab0e5619c4107833705ca20c4530880728f602bc1c88144900f1da43e188070fb91f8e3b48313060e1f8a3eec6710cee19ec53c8a6f11e629dc87490630fba1c2c8858a7494c320c43e194ab0e5619c433b867b041e0cdc1728c33154602a465280cf1fe2002401b811b069624042e982330592418c38a86cb2216169c5308a6914ca299c0be8489210d20c639586710cee19ec107833705ca1f0c41880b918662a8c0548ca5019e3fc4004803702360d2c5e489010ba608cc16490630e2a1a2c36586a12216169c5718adf032a2b9a37fc76905ee1c7437f87089203178c4e682c90c361be2418c7690e5631a433d8529066e0b943e192a506960c7c403d2f10fdf0c4418287e3a15a1e2218fc1b102f60c7c84b8bc70fde03047f28b2523da2bca18fd24502f643dc3f18807251e41944188b3315ea2afc0cc823d063d1cae19b82e50f862404395878718261e1c23988cf06d253141d18ff5026636ba395c72b12020cdc17287c30f0e1c2c8578c651552071c46783692182262457a490192021cae3e182e50b1230ac3c3878b0e5e1cac95c800b015208946d749018f861e1c17287c3120230663318c158ea61bca480c20f182a240413c80a91831240617287c324ca49dc4804c198f8630e41078fe7213e49ac4804c1585ca1f0c385815d195e2aa62398c12954b02a4a3d490185ca1f0c554890112ee1bec379938b09621a2c55281951559304e3a986fa981f083c4e64c0d939a1bca4cac3a9132a01a25e5c1330272130c5e54bf197e22736350806913992fc637c812705912f3633882e50f861b2c1648121023603b40728069004618fc5e5d33300952f260d8817b178f41044a04b7b80364d9a5a2d253052209f46eb4b07960e08fc11e8cf2960f33a41248dc295f333b46e082411bc509a609c82690df52b161428dea95132a24609828519252a2613e8291181d2a0e00c800d019d27e626b94b0935b4d547504995896211aa205c0ef0815264e3eb919701d24e824c3c533130d264601b80ce8537457c745428f90162b12146c29b051e39cc1468da2853739ac14d8d96931b0b3c68a498b806e2334a364989960e0dac53849878b12449c8fa94c2930b16242784981a3ea41124bfc157038125f60068157205125ee00c800d018d25e62c4939292ef18c440d49758c0e480a4b9c03b04390bf617e82fb0bae006413c4961859a04440828d7e8e8b3aec75683e71d691a9e3538745282d13ae2759032919f05ec29488ce922305fc488495980324bba3d0c73b0f41255e39d82550f41254e17b8708929f161c544494b8a6e16da4a4c7b30e7609548ff43cd879a13ba4a2c0bb21cd250e0bf88ce927b104487949378ec61ea43c545e58bca481a492c5370f9610621b3c76f06cd241e35986bb1d3521ae7cd80609043312c88e8d68902b0e1449244239d2e345c0858d9e8507180c61d843d050500a628e88150846147426b8129024600a4141c7ed1fd2098c2044029824a312414182a50051108e09281290a3a108c62e48198b8e4d32211c51d05c2205408e81290aca155c2288123080604942db8be918b60fa42118bcb179203b45e24815823a049460248118e2a1c22407c58b08a90be617c87088edb14c428e462b8bfa))) (q (q (ReplayFast.packedGroup 6 0x29540e68b210afe295c24783bb16b626ec61f8877110221ec42787e9112e0b4c33688db0b26139c664868b081a034c8de8a52877728bc52a81cd1642123c4928a590afe280c2d2887522ee0eea517c32d124a07345178a790fdf09a43e1836f05be03341a592f10fde20ca53ccb2d065a2494517836f0ed206ec1b181cd24d603345458a7906862cba545c36f054a0e6c93d4a79964226ec24880e310f6225c44087e910ee213c2bf82d311b6164c27392950d1610340698a4da37a1332485c1f9121528de09e81311bfd28be596832d124a0dc419b834315ea2cca492c343166122762b5856d06c10cb61a18afe842b15642b58788839b319461e8c651ab631940f78a370b0607343e2832d042a2e7c597432da81229e210ac32d18ca07cc0e68a370f8a3ecc0fa89bb0b0606c444e8a2f14b229344928d2f09320854529489d81760b4c1b89409163605ec0368499022e1f947f2924523d50cb61968b2f18ca160c51b81cd0f8a1da43c5832d03e619ac7d981f51376288458d80bb05a601b424c81170fd222749f28629066a2afa0e6cbe518ca07bc5588c65146e0cdc0fa89bb03de160c416892515ca2f9c5af8be108e6073251bcc650b0631446328d5b18ca2df461e8a3718ca07d40f789bb151606c40bd8b7f0f8a3ecc5ba849918d22e0490b892516ed319620e8367165b0d0c5964c5d866e001a628c7cb2369310e2c18ac8987f15e491b4c2d8ab615ac2284c29869209523dbc2550f6d0dde1bb8c2887770cdc517436787760d9c6164c3584aa2fda616c34d16d501d625e807498531ecc1a1895686cf0eec19e8366984b030c20a81bf01be4f321b3c3bb184a30a41a48c2d0b3a2a6c82c943907021f442bc80d301f22e9ca1c89bb1766126c61a8381030606ec2cd853f0e76505c34582bf0b4a0d9c43a940d10aa458c28e4c3597662edca2785a4986719cca3f4c2d964238bc5da4c2987760cf46128b21169e2ed461490c7176d30a62bc8737241e0d7c293868b172624149f18bb30d1a2e9a612c34d0775308e23880689163104435591a3282d0eee45883bb06662c3a458c33707770eec45883431769306e39d87a6982703a48078963818643b2458cb3107772c846098a4307762d3a22ec7a921ad0eee5b58e2f07762edc8628bf115350eee071887510161cdc3b488b110aa162c2ce896312ca2ecc54d81bb070241cc284850f0a32062c0c48c77216245ec2068ba7183611740698b9308c20eec042910698272c841a18c1298371a349834c19877649e2609caff06e22ccc609836f0ed206ec1b0940d06c6166c2c587bf20c230ac9828ff5204e3eac60ac2a525e1304e5108af581c621d47f28a7923da2bd252cca5906e228da5cfd0d716f92c865cf83431641303e199895697e33f2c86d4bd3a70a46c47e1493f8b0a24fa5e6cbcd05320a746db4bcd9c020a5c7824bcb91d602820e8cfef03a12f1e03b92f88a8f46642a3919c964b07d46814af38a5601c460d4ae98b0642c2573c20f04223fea572c7cb0a6e16d2571cb87087e2262570c041288d2b7e3ac86f6958b286c5858b11161235cc5874a8fa7a6286a53bc81b0f0d29d60a38037028929ae48082e32506051a533c38114cd039e0738411141d299e350929694cb2a0c95a4a618ed24184527c55d06c920c6a7b82811061287e1a68268900f19dc33d8fcd20c6011c88591ee84d31f0c13488070082287491a833f04412876923924f0f0d284e9b1833f2501283e0048013019d28361408e8294170a046a049958a0a141c31249438ed20d92480c3ab132923b66ef82851e5109a63e182e504d2227e44f8ac51e69227e13e82911bb120c6a7b827d1dcd201e17282690f861bca3f1c7e305020a2c74147e39cd609f473446f3a512492413e8ef088d30ea41d5846900d1147e28f86f304fa0a4c76e46f39dd60a1c76a451f85160a64716431f84ce4d72134c8ed04d20b943e1831f27b61bcc5338dae863f1f0c13487530f0d09a6338867711e62a3c10782e50f860c7c19f88070722147c3b48c8104ea1f8c3f786ff139a09a448086f9056e2f343eec2f5113d09a610788f30dfe424413a87c319021da440381eb03ea09a4547833705ca130c09c86df1796282c2d3823114c9147e172901b0f8619dc217800b10610c7e1a588f30ce219dc1079063066e0b943e1880707221f744a1831f0d9618c42f18a0d21ea1c2428f82fc941b141428c850b0a22116416480e501da239a3eec20f121a201c0f581f518d209a419b82e5098604cc51187dd149e14ac5e9451f900e0e440f5834b11e619c433b820f20c60cdc17287c3128641842aa8557215a0c7c365875d0c62147402f8155031e016c164431f951e09a41a5820f121a201c0fa81eb11e619c433b90632216282c95b82e50f861d7c37c851f05720c7c09585a694172ba45358a1315ca4aac570431f900e0e44107890d03d607d41a58c6904d22a3c19b82e514f60c7c51149438ea61c5453b48f387520eac03484b123351d56054901b0e0b4ae43c5426985ca1f0c3828787182a1c143aa826909621f0c3c3869b0cc601a4107881a84d31f0c3c382e50dee1bec15f8a61028605141348dae8eab3194382c2e50f8619dc38288f28e570d2c11047058cee0b943e187050e561d5411292f08eab1c1440382e50f860e443f792f08e57) (ReplayFast.packedGroup 6 0x1ca4cec9ab133a01c44f3405b80b603ea6dcc5050ebd35ce30d875d1ae5026602b8037025e0262194c3eb065136961078fd32571068601b812d0341089e2fa80350472013c1f49441044d069e0d392e693e742b4228493b835208021ffc13501990fe636791a6865300b42f4893b24e24c9204cc1a101320fe41ff832893cb2794497c491125d231646289f286470c8c85649ed8c0630ea4f2c9e5091e27b24f2c9f3092a27926bbc601233d35ce3a6805e9a43024492c864b24fd2d465de836b16a1295e1c5869f14ad1c3e37e870e996b07b4074838b1a412f3e65a8bcf09162f5a4e5c48b13e1269e4e58071134d359e4cd8a3d00de28226b1c6030de50c6618c857087130e2400349f5817603044fa4d3d9b0a36742718da69a2f172c2eb86809a1719943ba4d098afe2e9227ccfb10f1a4ae428f416d82da13e49814d0788263f9ca3d889c9a0700dc8b480c6995f30d4296858111324acc42d84c5026604f4657423d847a3b4a674c4a508224edc8584a5194b619b4528415382a64ad266acbbf0cda2e92665cb0b075e2c2265cc0bb0182275a657cdaf24aa4eac4144cada0ee2c3a655c36b25c1319626b8c64994f328c4d4807113a9328e036806b159d00e601c8301860233da2a3c47f0a561cdc34683d50a8d327e05e8ad094f3010c22741b7831206dc839425385b2046c09982c504a61bd2334ca790d4e162c7d48fb126b219a49c041a38376068a0afc03302bd324e0058c92993712f433d86f4993315f42bf8b20992b3dec8e98dfe992710548e549098b66100a468c64509664804a41403980722422180c52d0b024a2c064830111a1303e036806f140d2c6e96c821c91bb06c446e470f80661c3a533c0c3181d19a63b9866892a703e453340db805a036a48fc11b23bd23362f4891e8bd70dd42f543278a1e0c9a3c7c47b0f1d20461d48b1a89d71eb427547718ee2254a299c7391021046608c88cc89cb15f427241678a66059a1fdc04307f51a7634b86910d3a01a42f14c91a3861a4434b90a100d2206a643c487242d32069e0917a917f12ec45f403180623eda3f9c1bb0fe5060628a81808bd7532c8cb42eb8bd60baa638cff90f0d31be0328f3a90a338548ca810510a131b680b840898cb3e6c9ca422d837a4024942822d059131460808d06986b449ca774c25871610825bed12f16f9308e0368481022d0f0e0b583c29827359c0004ae995d20f7c8044c0f897a3faa0d6c18303ca404c0d64b1b8b9a177458d471b8f561c6a403c3a90756308a210c421214d1e1639090770b121eec8408769100e1e125f6c7af0e762f943948717204630d21e6d04f07992fae0fb92b297cf07c49b04be58a621c9431e875e82cf059c1e14be186ba45041b147978f2e2f7e4cf9416973f12b407c921322912e06298872921712df60dd838116f92dfe82a899e96fb52448e44b5b82c6059c07743bf8e7a418c7e9915883270efc277409f83261ca40dd84d70b361da404f858916b52dde0f29420813f1da40dd8c8d0b3616240dd84d70ed215c483b8fcd008e1c842988fb102ca47bc7fb93ab20c6027c01180b5060e250a5bac04908092d7e3d48763213124062358068911f449c44743bd877a13ba160c58701d230941c082e1120245cc7d5818b0582008c4578c128583083410782c096b73f348018fb0966712dca0c4b319fee1a0222fc52308ea117a596c06925092c9e8488786963727341d5922300d12bfe2b481e295eb19eca424af38c8e14ec5f54435886a03321afc73706bd2bb69d4803f0032032232fc61d0cbd2bae3b4873905ee204255fc58b209111562298455077245fa559c4a122712ac607c94b4870f0e1ca3e4aaf83760e048394aad87aa11d442a91369517148c9cf4a798e3a1e5a1f7c3d508ea0fba534cfab05fd29661c5889124e601a420548918716224407c851b03c1294e529905094af1e943d1851b28b929561c582c694a70e1428d91728fdf11ec3f74a2f9cf23a641208d14942310d4221857094070954a0a499f8d5601a481c4925a0ae4702485c73b122d236e09d8452912711fc57948538f62214a42dc4bb2981214e1c48c0e909716148e187a90ec61c8c47f8785068e40322e0c7b10d5617042b591c08fef0e1423047f5a68e09ba196c8db10a6164a134d49f2011073657980710fee212a06bc34d04d2035c3e6832d039a2c8416f87f5137602f442d87690b0a434c3c4834b019a267c04e8ced059e0a2c55f831119cd216e0e68b210fea26ec05e80d705be09a43e680cd1bd60b3c1a58aec81af0cb413480d71206242a06bc85b1216280c06b8a568fdf02f42bf840f0f1e508a06bc1cd164209a419687c50b0a29643f789bb0696284416a8493017a1da43c5866b14aa4df4529878f01ad216e196890b04d21f141a58585039a2c8449289bb017a216c5578aeb00d61ffc5ef937d145d216e19682690f8a0d2c0e68b21137602f43b485850f1619ac1b8857f092629549be885b15662ab4534840f0d1a0b54449842c94ab09a43e2834b039a267c517c09d019a33da42dc17b10b6183459349258f8a1fba485c7f51376073459080bd04d21f2c0e68b210d0a0334706866d17c91fd613487cb04d20cb43f7c1f50fe90eee39d930117d909a619681cd124a0eec3f78925077609a4485832c877724941968a2f14b2)) (q (ReplayFast.packedGroup 6 0x5f490d8b0e845709cc115437d813e09cc2ce8193040226cc50d80e310ea2c5c1748afd06fa2c4c578817d1242248c90d8b0f0f0a2c521becd3901a603e46be8b0c85d309cc04f81930b3a08046b58afc84e7027c1be827305d2064c1e39277019a23c43e180d702e20d2c0ae88331b220a5c72843c786fa0dbc0dd82730ed20d8c1b083370326027c3df8c7105fe00344bd8fab143a30521bec2e9066e064c04f89b10696038c43c906515764594577431d8de61d54978427385d2064c04f89c101c621e4832833715f6459413942e9863a0cdc174836f03761da41b088f101ae1efc0c9809f132e3e8c44087e906fa289493b834b05be033441992f086fb027c357849b202a31c4534431d813e289a174c09f14310b0609c8400853f191c9c5422b813e2bf20c9c22b03260a7c04f8b1515e242140ad815d19590a7e0c9809f221e2bf2115c193013e286a0ccc68d090608aa0c9c34b0bd5027e14f81bb013e0d0c2ce881107022abc3b981b7278214240bc818b05d20c7429480e3068e21e4832837d0e520b042c6819902b613bc8268fe90ab632040c98043078e329c34382e11b5d0b06557850907024f0440882c086fb486c5da431d813e0a7c4088381278216741a18aaf0a122924174c7bb0e462bac8668b2685830f0c1608b8e853f10ac04f83430b3a251c14f87bb0e4624347fd906b070d0a7e1a18b70813f0d1c1f98b4106861da40dd838106c609c41b082e90b3a2abc287817906fa44f404f8723053e10b418e800724422eca216d21b15a90c76071887b112e21e48328877109e14a42bc82d1063a42148b2815d03320d9c4dd8bb700e2123c33680c1085a33240748b93081a336c5d3431da4362d3a14fca47141228b45258a4305a21cdc7d1887510ee21ec4178825112e2d9c51f848f0cda0304990829f04760c725b3c7690b163ec4858866b27fa29025a0c3f3068615e4199842b16de2d04565817d16e627245b3908720022daa215c34314650fce1a18a4907e60b9c1998b5516e25294098813d02fa2efc842921b02b6070c5da8845174a3354342848f1bf10fce1a18adb177e29242bc833316aa2dcc4f080e90af22efc0be82d1210a038c90d815b038621dc43c887b176a211442790f1112e1ca45d28cd50d0a0fcc247842b12363daa690c39b25e1341e3d58e4497a71054683409984b202625e8c25b1ae52f161718d20966701046e0457b88ea15ea583cbc517a1217607e885c865309241944a9b8a762cca073c0e71c79261e06b8a9a834309ac0d0451589da261a193c515064d2ba62258d769023178440845338eca14ca161c47b17a508b6161822c877f14341df43a987522ba222ad0bd08a9073629581cc93270dd44c9497d803225f257ccb0715f101d6408807485070a0c8dc40ef81f201a407747738ee647da80cd255085e36ba80ac0d309cd404606985790176126c965500fa2be3aa2803c4ed17652d9e5b3849516c9400686e908496cf120c2478b69211e2d9a53ac2e10b2e0bb443684b1249603b428585590ad6051453a91cc8c3f187c37c4fff897a1bdc37c863118652d266608b4897bf1aac8de48939cae3d5c2718f6a8f2f1cec5ef87190f2d0fce5df82d10a5201c424a86291126167c1f986c7175a46ec66a4ffb968248845b54b8f8402102a556c49709222e3a0c9c52f03250ef629783bc8e63161c398488994022a7c54d8a99084e2a52432c0ff186115ee1d7857b11112136556884c885321942a7842897f7148c5fd4c5198a233da7fcc15d143522261ea88889fd7463c8b6405980b23f627eec40f0d1a0cb2457c52d115e3f7404b409b80ae026a7f1c6a925313f7602a80591fb93f4e3118b6e98f312ec229419d98f206727dbc2d30176365a668ccd11b453ebe4b18452908f18a442388928aa315448f6488d80e222327cfcaa106d62d52205d273081537762e885d30ee935f6243944c8367124c33681b29a9f03a40a04bfb8af62fea682cd151d2a0fac74c4ce19bba04346a7410f8212043c6704cfd821a35f267dcd0519fa08ec67d4f9d891e275a79dc44507fd3c762e38f1c9e5f23144fd448989122e8278ec5d10d0d396e0b290048913396c2448477172123360eb81fa805b00b44664f178a0a145c9804edd88f612445d44dc98d5601a41078dc897a32f445ea8bdb08ea2f8a0aac15505f52f3e76e80d0978b2f145e74edda53e15c276ac03d08013b2e04e91090a7601642004eb783124f12480c3a907562402433c01310cd3abe2fb865d041e19243189063256e08842f1903500161dc42174e8b81420b2273ac3810591399605490a89cbf002c1e74e5b972a11d45d44db99b721892638c71518e139269798fa90199391688291249c7f12445684e3d8012004c0634e39815248b2456c0551159013e2ae9470804f013c0134e379c5a1e2a71ac5310a761fb23ecc55b0fb138ce39d94e1238138b62ad91909c3f15748e84e1b8306078a70cd1c30562430270bc20103bd38560fe90369c2717f4800485d89322172708c131206d375e28394a08edb135c3b642eb87d60baa6e9c1330ab616d26e4c2bd084106ae27180d6833b06ac0ce851c9b87004c005809a9b830d0c10e470d8b361c324f3d12f03c526ae020804908ad1e7e3af873f06a10176057805b81f6016c02e40738a1a159c3cf4027804e) (q (ReplayFast.packedGroup 6 0x51ec9b484e510d211a434086830f7e1da42c583a314da2f3a434c0110b9a1caa234c011003a031c538428d80220074063816900d217642e68a3b05be1a844088469095a07e413f8aa906861a1c112828c83cf08845384169869a25bc0b48689074e3f340348597030e25a40f388fb126a25944348223a42a01a20f3c1690d12088a0b4c16903d2079c111c09f12d105a611181f3074e05a47e6834901ea24b20b4c22303e629a400885d90b9a05a41128a911476263e3408a7082d30e9c0b480f5131d2a462e685d90d0e00441128a708447088c0fe4a719b5a13946d74869a42225c2111ca6914da01a42ec85cd14de12b42d585b30d0629a40088021003a005c43484e51b5a0d3c1a4822290d329a400e893314e230e43c58869257129c60348a6f095a11cc53689831496430a537ca6d00d217642e6890108d2454435082bf056619fc4994a6d80d20e9c1d591f894d3004400e80c6949725ac16988ca87fb0ff479a82871ed928ee03484a30d4211a251cc445298128ae1bd90309453130ca024a198c8e527250bc43b18bd0f1e1e3823693ff08040f049fd84ea2df2498c2cd12621ad21fec27d05263d3a1fbc3f707fa14724fdcbb90cda2e82407c80f1e1e0a1c770480f85020a647a746c19e4208e46b844158186105440746bba88a3dbc7c986c31f1909ce1398f5b1ec61acc7b2427384e61af435b8f6884e709cc7ae46b58d6a1aec3608f8e92631ae43618f86891304f42d98930885b10b424449eb848236aa4f2ccf71b7a091c70349cb850e38924c0c98105320a5c6d149819b260a74739494984fa361c2718dcc928f0a441428e5309c63ca20e4c1c904fa0a6a49fc39d073e24be497828b05323a6a497ce6b052639ca491c29d1ed91d168af8744920b35b46d448d39b2e0a2c6c948bd90aa0b1a448cdaf1faa147a160c2c1080d22368938980900f35b496044e5854e0a94403441f9f9e1fec4a0841f09c921760d891a521ed08fe11f8b8490ab03b459647578eae52a2412c82513ca27ac4e589fa8997161449f923b099520f62b385610c2e43d2417c54319552096497885d17aa12345ed45ef80da17ba3dace3118a204140858d828f0b2cfc57d880b14fd17ae07a8b368bcb337c66784e3188d169603f92c48b3b167428c83df0cc116767e084710ada279a0c9c53b0325163676682c889ab0dd4536424382fa223211ec30f27a108de11b84d5048608f227ec3d907ba132a11bc4d51a6208dc69f44d59ab2090c77844c98b960bfa23ec6fb087e182a1d2ce4b0386369a1bec40d17bd0b0e1bb823f971a0d3411f8a390a522d241998b04847f027c548419990f2419443b87fb10ea3f940d8815d02f6452ca4a894082c70d2c95b40f5869a0cdc07a882d01ae058c1a18199243a28a20ccc5211982487450b4163869a0cdc1a180d7013e27f4537921a81eb0d0c4a480f4822b31a459d40f5869a0d0c06b811501ea3e8c43c90651476231c46940f5813e3e8c43c906510ea1ed407a4115813e29c207acfe513fe06c469783371455027e07a837d013e135408a918b06922c5a08ac4d5074a03f41be859d02c6045404f80f506fa06642768b16822b13541d280fd06fa167408a816392161fda08ac0f506fa2edc58b837d01ea2f0429084d5074a03f41be809f296a0d149d2901081eb027c07a847d09aa1da40dd8381156252440b140f5813e135455880f4822703346f540f5874a027c264853d09aa0df42bc80f5174e0d9c242840f09fa02f4a5a887510ee22040698855109e1fa42c9939902262ecc167806515aa192c16140f5874a135423e811501fa027c264853d03060df42cd858d0c8e0d2419e87bb296a033406980f501760d3c7038c212672371c5858abd047e4e622c6c3a51f4622043f48877109e21d442a811501fa027c264853d09aa0df42bc94b501a602ec2c684912732139c2f293a51756019432682c28b1b2e746be8ba2822b135404f8ab1083a0d9c1d28fa308fa135444087e901fa132404f837d0b4a52d406980bb022a16341a793a48b4b0df404f848509362eaca5a858d920a191c3dd82b32551132626a809f156216341d2837d01fa10b423e859d0176169426480cd0f7637fa2d2c3a506fa135407e842d08fa15e42d288810fd202ec04f94b501a60454167887510aa03d41c0858d0ed201a433d85eb0f0a4c242068c7705260a2c26e8c1d1902010463e4785869e2b3a2f5c3a506fa135407e842d0af2169444087e90176027ca5a80d3022a0b3c1a78ad28b1b0e941be80fd085a15e42d288810fd2135404f94b501a602ec2738115274a0d14589416388fa135404f806903063f3483b804702c6068a1d2c3a506fa26cc26a9439013d13561d2837d15f911f61d2837d162906661be83a5033211f45e1837d1626027ca5a80d315620df461f849b10ea5134586447d86fa2dc20ccc37d013e15e45b881bb296a2ac45bb80d313b2278c0cc89de87df20f45c583ee885b11f49fd442b89363e721f9c48517550f1e3ac85a6874b0d2404f437d869a027a174c375081509ce3588f5e84574ee472641938e7a444204fc09f0326280c1be4193813e09cc2ce819304020ba4578837d04561fdc45e83c701a6424c28c868b1366286c071887920ca459455e887510aa2484491889114b240ec5869493074a135458443c79436) (ReplayFast.packedGroup 6 0x2c166d4829d1d851c16217870494c333b41428d40930b0a1c793491d930a24747b1498584fa0a4c7a349479092035a449cec121ca391a424c84905220a4c6f98e0b09c6363a1c9cfe922fa3ff41c992b7257e224a1c9cffd060a2c7c4a382211636180c1c98b04928f45f47f48ffd130a2c7c06b83050082224c4a3836d215a41841ce839f195234f420e82911d3e3a545a38e42928f2c7c1828ffd128e298258fd17d1fd23ff44c28b1f00160104449842f01ae25241cd8b239a7a0a147428e4109c63a324a4c9491689251e8be8fe91ffa26141ce839f168a035c4a38d3c912726143c3839d073e224a58fd17d1fd23ff44c2822116361724301839d073e07245fe889381ae34f4148884991260a744244949928e25244244b05a15a3ec206ec0c501b92c0e53d8b3906d62bda4fec6630485004600889fc907b004441e459d80221672174c01105d12bee0088ffe881700442054af380223aba577c0111c912b9e00890ee957700446834ab180223692555c01119d11c36008870c93cf00444f3492580222492334c0110cd12a9e0088c24845b004411648d1802223420d6c01103592a460088bec950b00445ad4a7d80222e021dfc011077d09a6008826892c700444b14a77802229da4bbc01112ed29c60088c3294df00448314a6d802247220d1c011034529a60088c7a88430044210474380221d0a528c0112121292e0089282916b004445a471b80221c6a51dc011270128c6008912e944b004451841818022060248cc0111231208e0088822942b004464049f78022521a1bcc01106f101f6008807c8c7f004431f49f1802250aa4f7c011272126fe008908c931f00449ef498380224e8a472c01111c925c60088b7892df00448c2496b8022402206ec01101b91916008864492d300448d44965802243d24afc0112069206e00890aa8cc3004440d45e38022429226ac0110cc10dce0088fa8848700442f140238022008a0fac2dd03ea1a24592834b01ae07d41a68243142a1f2c1d1836922ea1352121c1f5069a310c12183730f9a1a1452d8a5126590dce1a681f5266a0e8a121cc43164a035c0fa815d0f960e8c933836922ea0dd45558373154e090c542495d92ba3c141408f4692bb0a641438eda929b0a746fb45dd8bba0a6414e8db4926b115c09a844e91b704b446d492d925a0a2c14c8f62925b3c141498ee8924309f4691491d850e3cb2482cf63053a378a480c0111f5d23ee1438f2891e70a1c1498f2a91df3c341498eee91d31464284910691c336b4465c2a71b5d23165cb8b95175211fc5dc488f9f5642dc9824871a7ea50dc4ee48699962440462043199c1e37d42718d908407080c18c4857849a4d6a408c01121121a042ed865712491fc676f82971ba917862f08dbd053a3c3a2f0c2990bc117be73b82811d1d178614b8e0c8bbb3c0414b8df88bb30a746cf45cd856e04fa2bec531111d13962be84e50b9a11ec2428bda8b9b3cbc2bec9f70afa120c24389f08afb27dc4f7849b17ad13965f188c509222f6226cc5070a2e101c21e840888d33cb41488dd0883f457c75a437186e224821d5c20f042206ec4a143a7819236b21d0c20f041649521b8cae712390456589811514fa088c59a8b3b12062c0a08acb13022a2cec4788b02822b06c41d08a2506e226fc05d8115167a2cbc4a6857d10ba0dac62e437186e2088c59a8b2503ea1fc4597894d24c62c7c2928b23075e030443843a184462cd464b8b3a822b045458943719626088c59a87c51675088e04f8a7d16062c4c59d8371167a0cdc003880b144a2cec589837118fe2cf453e88f124222cba0f3c55b24f9061e008820f245505a61a694b7162101a614b8eda80431b8c9784017901e147c1d09036802305a42ec85cd00221a0c9688a7110d20082008c017002201a2010c01700d2061c008c4a50bc20044010841e830f0e9c4b78fcd03ce25a4a718169002e01a42cb83ab12d6257c4b2848f013e481c47d88771f9e088c4b8941d126a061c66e88e126e6257220fc8551201079e477801682d323cc00b401d883e201200bc4d9002e079c4b440178bba05a40088017003a139404b846903ce01a41d38d5b095a1f1c44c895d12be30042f745dd83ce232a272c069074e2bca26cc4d9003a079c40888fa89b311a4294801d03ce0e9c465896f1f9a23a44b2895f0332464a234c1e702d2238213dc3e71ac1007613d8169002200840b7801d018e079c5258069002e232c4708965017605746c48d8505ce0804a038a6f094e025c671428d85323bc213dc5d90b9a0e9c7e6868103ce292c0b48011003a031ca24920b0402260c74d84e516a5079e1468011003a031c1d585d909b200842e6801704f6079c9b4886908d231dc3418a7088d317642e6898e83cf00442e6872b051a17642e6827b03ce1a04008868308d213641d58c77003a031c1cd901888d30a342ec85cd03ce1a0400887bf003a031c1a182251209079e008801d018e17340f3427b8022007406385cd08d209ec0f3c93305ae079a13dc469051a004400e80c702d20e9c2ec85dd0042173434086831f9a29b42c580d702de07e413d82d704420d0c42b836d1259215e0348597074e215c3bd8d6d1a7924b619b876917c109ee00885cd0686089413d4469851a004400e80c702d201a42cb83ab0bb2136401085cd002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83c4fe47ab84221c0c12145138ec61eac6488fa0879314d4468422d85b208b21d4c50b07510efe28983be839b11fc0e6410b89ba25f2082c3c92372474c6d7410188f60ebc080810b020a21347e14bdd895a03e45ee4c018a6e356c329872317da1e1c06686e707412fd630185fd0de12fb629b903d0f0e43345f1c76514a1117e52889650f15040622f810117f5152e5f1854b0a9232aa5f1c5910e6e1fac3ca4a4f8ab6293a5efcb8112652f76350820697b7416c5b84bd98086031a505ca0b1a492f5e015827d050e32da5cbcb971fcd2f5692a86e51b592e265c48d5080a710442c1805280c7018c0114bcf9f3648b230fc61b0c3d2f066538d66977b0d6c6854961857a1bd2480c90118e60a4c63e490185160a6465b485d82ba2172084c901049e258408444f78b6a13dc2dd4bb992be1dc2084c1091a012e0625686a117021f1c1034b9785e22272087c901000204240878d00971f47c447c4b5b971e3d72480c90116b52e4e5c98293053234925c9cd57051634b25c7c2991dcd2e36567848d15a1263e2088679131d2e0625686a1054a2e025c5c28b1df12e261458d2697070a2c77b48d397060a444694b8391a60a5c7354b818f8e45446ad86f70df219742fb86868cab37e41498de0840f11bc23685052425028e32a80a3040d2df64b5836492c3043c4b0824e96f32fd45f985708657141c1954a6585a62dda087c961021d27f630a89fc90d729944354b77813e2772532c58914c901666cf82971cdd014e0298feb012d014e029805896e71aac4c944f39fca21d44048859256213cc9c34b67964226ec248847b17b929a63d78a68821304240818cec9203041c4804b5b9afe044467e4b4f887a1342220c44120d12d260fe8e768857124c215887089272d244ee849316692d26248848f13bd10ae5a483f327c610ac5d143f396760fcc4ef4b49966a2e849f18b3a8bc7178ca0b4ae78d5e2b9a59dcb3b1752121c4ee4b3b8936120c4ec4ae7a462120c5ce4a219fee180434349938e76477214fc2e10a76191c261829f0c6619dc4c2c67115cd236632e868687df103c46c866b07dd24f62908529144124064b08d7f01fe3782447c5fd2912480c49940dd81ba3d4413e8f3681bb0a4c4c240d584f206ec4f3405580aa53cc06a8b1300aa53cc06e484785b208821bad48f0186031451840dd81aa027c588809f01aa01542c580dd16da1da40dd8943061a1e22174cabf26c624f206ec0e90b16015406e82e90ed21d9c5fe870500160dd459f878686eb15ac2c5877b0e5e115c8c187ec85d301542c580e901ba166c3c592e90f1219d418681ad17fa10bc068800b04420b646108291197906b60dd838124d9037650e800b0e0a1da40dd83810f12223c1b040d58416035202ac20b00aa03560f5837505d20b7406e899280ab2cec020803b00aa07b425d8d4e80ab082c59d800d008a01540d6890101aa01240208abf1172027c4628a45177a2e545d4868d16922b5c16888469693085c58841ad8a7e06b2480c05501aa2cec024803b001a00242c5820b096e512c48084050c0618dc3268373043e2bac5a0c09f16d92cee02a8b3b01a92cfe1a392cc81ab03543e74b3d8ea21e3259dc6b5041624c459e924f0b162cea59ec58b0e462cee3c6907103ce38b408f81330186296e51881da9263180c3b6d2470d7f0d1c11046b5a24e0d1c7f4427384e624c435f86b4897329bc3b6405581d212f402a867b0972296c0a1939b0fb2449c7f490b51675296e02a84b9041612f433d80e91682188459e860914b61d944b28635139a326a52dc055167a449c25e867b01d212e45a086210872082c20a8a310b16296c85a8f230fd92cf625e80550cf6162c0f38aaf8f1a0c444ba46218b163fa411081e722cd12e62c5867b097a0b8c7f4845303ce4b7c3c6405585c203a425e820b097207ac75b8145028e015459e44b9955e2c4c0f684b90a12188259ec4bd01d22d041058b3d03b63fa4966804e8c4303a425e81ed24c61884870858303b61b343f6947080ab01544b14aaf897a03a45a0820b167e2cf40f58b71155e050c1288e74955f03a410584bd16822cfc59e81eb16e207b40f280c314622aba59ec4bd028a030c59e4b478c921bd25a0c0410076050a59fd2cd044217f437a4b3d9d6e29aa59dc0910fd92ce631282429627027c5dd4a5da24e113a52dc59b231a1146105802312c601242284a47861e0c148994a27a7561a1a3c2c785144d1e4652d879114ba31a452347918f2222e23edc3430fb522e655b87db8fb62c4a3f7c0d105951f6e5e087ef153e2efc3ed81b10666001c405836b240a401c52347ef813e1f6a274c7bd09d11f969598d69034a07da390c5910e6e05f482f908289d322642c090770e423f3481e8787008e1d9c21e84e923dd1f6e55b8b35022a2efc3068b6e8f331f6c45c87988f1f1e3c3f780d90fca0a4c8684b3597722ade1a18114956b0b5c1c9494789de251a1a0ce3d018e25ac054836284472adc59a8a9f156a0d041114b35813e2ee463f8b82956f2adc7e987c518fe2e2255bca9f0f8a2ada597d48d00452cb6015827d050231ca593c4f90152147a592c12d03352c7e14882931c01283649788d31cd6406c5064b1b997e409a530c0b907261efc9784a359b2e0a4c6d14a0794c20a4413e8cea93332664503806f1469) (ReplayFast.packedGroup 6 0x316c6248c67044e31323e1c28118110c8e1918ed7052e1f0a265c96501a111a6142846886470a143e142e58996282c265832305ca0e7455a92e491db0a444764a1f91da09f46e6485d90ba3742265c2e509960c8c1cf889e8f87372c1408db085cb0c8c32e8a6105ca1a1434382df0f851f1693a842f015e295a172cb1d0996298465482150f8a0b940f581ef06460b7c1528a1e995319742ff868305be19742ff8687163b1ff458e8a618f7e1f2434247c58f8a1a143e4865d0f8a1a1c30184cb064634823e2c4cb06960e6c53042e585ca132c65687c5064632a432e86030ffa1a1a656c7c506464bf46904b1d86464bc227fcc1105163022172c4cb05ca13fa50fc2a7149a2c746ff42e58cba287c30184cb064632b434282e50f924bc2656c6030f7e348250fc683143e1a1a52fc2971dcd1f0e30192f08997297c32e84cb0d0e180c19188d31416132e52f87c319920c8c97e8ccb0746132c1528903054e0b7465644cb854a240c81981f509961414153847099970a8c9784cc994be1f0c97e8323073a234a656cb1d149a0162554c28b1b651f0e52f865d1552002c33b872b0f860c8c654c2df25e1297e52f832319521b9c371889e995332a41a5860318d6297c1918cad05ca0522656c2df04fd32a619188068fe31fc414282811b75297e3428323100e1ff61a5839286470c8c4c88c81064603344c8812d14261bca191c323068600e2191c34b14be1a140668323026632a455187fc9953297c50980cd0646329e09987e28647297c50980cd194e0c8c65483a312061bcc08d865d08d63c5c3414ca9873e4532191cca714be1a143df8322994f297c509839115461f8a191c685218220645098a0f019a0e8c08d86f30cba406c34186ad0ed217fc1648789064608ca505c2df0d091f163e687c50d092486505828b1241320e641828b1979325e18b8038924324846924325805609f465941558eba1474192815494bb491c52e423184621892361d2ed0d861adc64b4b3199223fdc59886830ef2409a64bcf3105023bb2640c343073a3202648c781089a1a12640c39f0f6d31fe3e483370f7e345c17f4c7d98c60a646244c7b81260f3a4d7c6bd0d6e26ba634c3ed07d237c262ecd3b050e34ca594cea9053a366a58ec47309ca3f5c4124b19915a442223fcb1908fe12545944b19963a120c58c4c519a6e0a5c69e4c478726487a621ce87050239ba61fce71052e3682619c8ad0129309673782991d692c2e95c857080c7143c28584dd00c5272e714829913952b16562828705323b62562cf4305023c02560cd23050e34b24e5c9cb1c512ae66fc82851e85297e16e80cc941b0a046244a05819a031c22680a71f36270e3bc8b30936f180c99449239246374414e8f4692470a1c1428e0080d301a4142892293633d2c1408f0a935f382414b8f0a934335ec1408d7892470a046db49038d0a196c10a85ff0d0523766d6851f05ca033242fc34b1ff9217613e8de28fff0a1c70644a3a5c63762147c0d7161d01a60348dd0847f1974a3d403980720a3c6ad823f01fa1ffc251834b019a14dc6d7912725864f1c4a347ff80720b7c01c828f047e03f46ad80cd0f9a058c97847b783921edc148828b04fa39a49408d948f6f3a0c14282811b2e4a0473544c9843a087c00684c88bab0a1c76344f392061bca251c2df00710ce61408f38851f0a3c1a68038859f1114066428f80720d2c19c8a0300720b7c11f84a3051e0b3c27987b711a6365c95b85d48f6f128c997823e89e708fc01c83390946280c14782cf05be03f405c92bf09e607e450644f38072128c11f80fd09e607e47f8428f95822ae452f828f140917ae4918dea8bab0a7474d457da06e35b450686e50bdd13d668982811a1d128e251834b007113ce3e48038894700e43e48039094613cc93b809f166d13ce04f8b00894708fc07e8039019a0b7c978803907264b0c10e857d0bd600e219cc337007300e43dd8b14807308fc01c8b11013e29cc0d88339161a03642518b0b27ba13cc27a91f289472bf48058b14867308fc07e80391622027c0fe83391616128c47b905d16110ce611f80391622027c05e80fd03fa107407e829f819a36a201cc23f1ab62c2c05e8039095a1a8444c885f161e2c24665848d192900e601c90d3162900e65868d5b16162c2401c829f14e6188c57e429f87aa08fc3ff88dd00de05fc55e833915e100e65848b0d047e356c58580bd01fa286c0368bfb00722c3a00ec1b1003a43da11fc23f0baa2c445018b1715fa1edc5788b15047e21741b8890d053e38bc19e8ac48f6f027c53983711982148458a890d161d17562ea931310b9175658a823f90ba08fc3db85d5143e07ac1a68b37066e1e12481c3fd2502227a11fc85d0f921edc2ea8a1f1fe208fa42ec9b310ba26844d789c1120626c24d7c85d1342027c4de485d9366270463489c1136630cc4de8c97132e356c4db89c3184a26bc1b58371121a035c64c80c110b930e661587551b5d30ce4e089b306e2243407a4c25866e26ca5f1c78917c61e1a4c7cec3053239da349d10d0d26263a60ac8eb2526147a5dec3d308dd2ee612a89db8f6247022bbc57713b527f68098eb7149525f654691088bbf177c5dc454b82fe152a457c581115d14c639e8db8853f1eec14f43cd8a620f32008c20f002123463838bbc909b)) (q (ReplayFast.packedGroup 6 0x9b61d3899884132a9c0fb41cd94362c3c5fc8af082eb1ec429b873b26020074141817512d220420bcc4ff05220a5c639407382f207d403941798f6200743948cae80e71ec465a853702ea1ec442d8179077601cc0e68daf0a3e08242ad87a1057a276a104c7b10a6e50c409985b4839b1ec400e82830c0e10840e682bd13b60c4412a41cd803a1ec429b817510b605e41dd807312660c4400e933f069e1ec4141801d0c0e10841b4820909820732104c7b1050600743038421267e0da429b885b237252640958fdb039b1ec442985c10a6e216c0ba81cd041205fc0bd8a2c841305e48f58a1b20fa2ed20e6c889152d05e600e828312d105562c2893680e71ec429b807302aa16d2039c7b1027a0554a18401d8f62007403981558ab638ca039c01d02aa1ec429b8951286100763d8828311fe055429b8175198e216c1dd82090e76166413687a5287a276c03983690ab61d844f88c2904aa50c42da8ac9138e07b409984af1b5e17f4327861702f22eb45b2801d153e1e448ba8bb2803b28cc2c781cd15a2298c00e8ad484db1ec414188ff02aa14dc0ba8cc710b60eec104826d0a3e24cc2fe82a884db23fc3d8828305f617f413642fb8a6e05d43d88cc702aa216c1dd8daf057a23f46e987a084db0af445a4209868e099c13686390c86255c28f82bd1249055647f8cc7050605d43d8873b0a6e16641b2840904120d1c13386390c860cec45a89250a2625c444184db20aa0bec0aa801507c60af420c83908a27198c32b851e87230eec28f420988120d9447f82091852155a104c40906ca23fc2ab840906ca23fc0ba87b10ab6159c2b7876f0a26156ca1883910411155e0ba87b10f42276c8068e130aa70af428f4513a8f240347098daf259e147a204c8ff02ea1ec41368e330ab650c41cd82e6874f269c6078acc86cb23fc14187b113e238cc0ba88ff0c8218dc14187b1116a249415e864d0a6e331c7d983bb0a3e24cc154c365060a2dfa141c1750f6214dc105820f06e20a0c7d983a7077636b428f82a90262499a1d3c723198d0aa6107820b001e006c1dd83a685070dc4425888312a905d65018d5b0a2610240ba82a9198e0a0a204c20f04160b9446e42a98e460aa2141c409050505d60ba87b926ca2322289c5370a260d0c154c2a908131ec439d84c51056454a154d4cd05071ec429b82a905062fda154c6970d22102415486d522aa11961a481f68553356c15488fe88131a446ad87b10e7614dc980868686cb4cfc57088fe82eb280c204836502ea03f42a987b118020d241a18aa1176a2eb45cc8a4902ba1862204c0fd0f621ee48c5803918022dc21b2c7b129ba428a154c31112be006c007820f074d0a0e2ad834921d505d66ad87b10e76160415489c710420dc4548417393360d0c4cb40b78a6e0d2c1cd8daf10be3fa48be894680f701ec011404d809a097c95f8305016e4d8c2b3855725be1e348be84d700661fb40ba817301ae2dc20bac04d04be010411085c9257e0c1405b8bfd050e00aa05bc5690ace2fba026c25f016e4adc26b84dd050605d402642838ace155c30384650ea21e2a026c25f016e4adc02640b784be135c01987ed0ad2159c18783050622013405b802b06ca2ad426b8285182e300c27180d716d502de3018221001615a42b3842f05460d82026c4d700661fb45214033806601341338fe8809b00cc02486090e56135c8dc850b0a02449c7f4834504ca013405b8409050612cc100404d8a16140425b9348806701341878032884b109460e829318211096148829d196d00ce02683110fc200cc2128869005609f465d47e1884a210c28585011816101c09680cc80671094434884307ca2c746208cb111f200cc42087e117ae03349b180fd141a08d4048811f17e64cc46184b1d884a21a413e802a90d3210c65244259086142c2808c21080e100c4348425163a1b7c97e8a56884b210c26b8869164214042858c21080e17f420186ed17d2333460f8425184e33625f4c5010a16308420184070dda210c1f28be9148617f46134be99806246c60b4b1d89ae155c06b85670f1a2ed2434c5010a16308420385fd0806210c5f488690dda311c58e88430a02142c61084070bfa100c5f488690dda3112623cc1f188b290c613c829050a00aa5f4c2cd17d130866048a4297d32fa41488c1e9813180c5304be990d20a4458e4a438ace155c3c684d7156a2fa406b8a4297d305cc14e8b1d9806138c60b4a4389ae2ed2026c04d14852ad662281c3183d290e280850b080e193483f4843941a12d425b85650a16155c280884308ae180c521840714c309946354a439486098c173839d188e00ac1428c209487290c01586370295210e50684b7088a210c9ae826314c1210e5068445096a12dc2858501080e210c530ce3917ad210e020850d0a020984173839d1085295e0158a43850a09f46084a0d8a1614042018a0ba6a210024eac0d714850a0e26b850b0a02301414e82850522318c0158c550c060a0c61d82a517d2309c07f89d504c64d0a4eacbe918b6142c2808c61080e0fac4ea485789ae033420e8a0b1c72295c01583d10c06316c13e8c55181627b442b8c6117d2244c6264a0b98922984506802b0516282c62a4a6198fa295e71c915f18c5282e066844509ae0f4420e85690ace15942ab80a9054e0a840cd8be918be) (ReplayFast.packedGroup 6 0xa6c3d081ff1fd2173c10d83970baa03340f38340872f0f2c0d0821b05b60b7c170802f0c060a6c3d081ff0bfa3fa45948b5308a64cac15382a50de20c141cb804d05b63fa417082df113a1d2c3ad91491866186620286188bab4cac5fe900e87970f2c14d82e105be195c1e5829b05c20b7c37281fd055a2d221e5c3cb0b5717540d043cb8342173c2e485c701460f2a216cf9f17850f2e14d82e105be385414d81a105c20b7c05481fd018e010c30586eb131d0e9e0d0863d074e106214dc29b05be0b848aa83ad8f4207da104c2090de10a6e37786ed0dce00bc21081a105c20b7c14d83ad0072356c066853706920c140fb90eb165242b499543ad8a6e1d7c286860b095a12fc6ad85950fca03345b883cb1b5a325c47588d106b215c42d58980853706842e785c90b8e028e4af8038805f0b8416f87a1005e14dc05181f70759028e16d82df0f420b841a8802f0f8e2fac6ad81a10e4e18f415882a30de212fc05191d51b59028e3d082db005e0b7c3e383510a6e0e341518305149e43aa017c1a105b60b7c3d083510e4e0ac415782a305c207fc8af842d206e0a6c75f8e1d1d8245f418280a31c8e00bc751442d85620abc15181a105c20b7c37286e70c0619e44548f17188611bc21645d585c219e4066442183421eec2e385cb0b9e29442e48a7687ef083c13b85e2874b10844e442eb874a0a646ba8e3b1e4a3e441758f7e874b3c2477e8ed31a622074787433983fa17ba184d01b071a4cac19c8ef4855b0a5c6d442aba4da0a8c4a142a994761dc20d0c2e105b600e41cb83a505521e8c0d087a10baa0aac3708647013a1b5a155c2990502084c15586d1055a257411d8f1485570a5c14082e105be0b6c1fb82ab08b20c241d386e708de52745e084fd1a9633fc22d87b886130b8416d809d0612015c29d86e71daa02521fbc6c1013a1ec44be84b507ee1bc23d8c21300d208ec6df45d584260b8416f82db041e0a9c15282a10f621b84373865d14de17545e0809d09fa33ec459845b0f724fbc8a486870e4608523dcc42113b1175629d85d48f630a8415382970532084c17082df05b61ec437883a7013a12d44be8bcd047637123d8c647178202746ba41a180720d2437787a3074a00e41cb81a08f470aa401c82db05be243c20c87a315b51e961a48a088f470b8416f82db0e461eec62c867106921b9c537910b09f91e861a480388daf0a641408213127235245e882391e291b063608f130472351a360c247047634ca2eac75f2412257a1fbc97d08963b2a0d0c2970532084c17082db0dca1bac1d3809d061214ec0d0823b191e37143a58b18834302745e68cd70e963b2c0d083f6874f0a641d382a10d82155e123823b1a750e9e14c8281042625741238d4886130a8412b8c2e855300e416f82db074e00e42ea85371ab60e9417082df06920aa437383ad0d0e19748a981f70aae2dc2154c3490f8e14dc6ad82e105be0b6c1408299052e0c245e0809d19ea352415482a10dda34ec11d8d70874b00e417082df05b60e946ad85d506121b5c7f4935b18d653bc1a48bc113c22e9405f849d19dd1b5e16d82df05c20c242ea8d5b0c421b5c14e828506922f0404e8d2d11b2348a36bc2e105be0b6c1a48309178202746734309869217543e3853705c20b7c86490a30ab615745b881f7191a52041c0830905ee1dcc86682428c43356c31045d58f8e45443738c58874f1f1c4878adb0e462fb21d2c039074a0e9c17082df05b626a42a980bb1b262b6c57a80cc874f00e417082df05b64d6c1a48201083226a427f8a090176298c5e48d9f15b62b2c9de8ad4820f1b9437585d50dde1e8436c86d706ca388c143845b020e3b1c15183a68bab0a94155895d06ca09042ea47a1958a0a8460946d791663c2c15082871dbd0e9e1d382e105be0b6c36b81ff0f411b5e94b89ff133a146450c43a7855a1b5c1d347198cba4b92387c2a3054a27fa1d2c03905c20b7c16d87a50e323fa49ad8c6b044201141a482011b3a33946c2830506222f046cc83a507ca1c3a38cc2df05c21e943d187188f4b32e405d8af513c11e8e1a482e11c7a0b7c16d8201221239dc68786e50dd61e8681b8e7105421cae1208e668e330d241008d9288330b8416f82db15ae26a4242849708322b4c47b8ace8dab09dc5b8469787022dc232bc1fd1301190e10089808c832e344d4462185c2033230cc42d09f9185e02086208b833fa4229455787024a722a9c1fd09ff027c56b44fd813a2f040004465955a2a1a210d46b092e4fe220cce3f15ad10268af8cd0877707f48eb43a78b4e1b44153837792ba0ddc123823b18b90dde1b285d504822b021b2cecf1e0a0904696402787d6221444388390fbe462405f8026855316f409880cc850702a415187a31f6a4ae2104c2a71b590736020872a82eb1114978407386ee05d4039801d05061ec4719855b04aa50c43938aa7055105d600e82830412156c4ed83bb003a05d496182090b0200741bb870b06760d3c0e6417582ea08242ad89db0f62154c3d0420982ea007414187b10412147c1b283a707771c64393899e874f0af44ab4391965627049b68a7e86cb50c43d8837700e61cec3d289db07160aa217dc4fd0c490aa62328254841300741888bb9003a1ec41888607286205d41bb807305060aa4499933f069e0822154c6071b91))) (q (q (ReplayFast.packedGroup 6 0x2f42bf8a8b198a0ebc21443cb90b61a0a1ddc349074f0844007801f25ad0e9632c8774872f407c57143878e520dc438b872509720f84121435d9f6643ec2508899239d0cc6169826c8657082c107851e85e74dec2b842e1888a1a1216fc251189d0b6e6d7889114f2033214dcb5b05260a2c780428394be3782003c9c5169a121c003426d84da0ccc4d9426d834226940a689dd0af209b44dd89e311922714a0e835f13c21a2c486842a84db26cc0a689dd0a4215d44f18333138a483c0d089a4829b27840a689c8834327244f08b77029b18344d940ef8e9e101204ac8ed143d014601d8b74805f00bc00e81070c06068416d9363256e1b9c7f482df0cf605345b882a3172e0bc44f9402f85be0b8408382db1fd2007437286e10dce4d8c4f6802f080a180c0d092b7066209b2017ccb919ed007600e80ef054e041c1058051034200bc3038a2480a300741988038803b03bc15082a505460b8416f8051003a025485b81f700720bc419590ad0b721bbc2db401d820e01440d0802f0c0e007204ac0ef020e0b6c461805105be0c445b887c10f0d0146077810705c20b7c14d828303fe014471c8b0480a30a6c17082df01de0a0c0ff82a1054a0a8c15382db020e3fa437786eb05e602542028e391782093c68e8d111a3633e40288ce4812b3fa401d8ca1013a025417883db06561002179c2a5054e3fa47f3846d1c72114c30c8c3b25b6172413c429b81de0a8c153802f0f5e51e2141c18d0e1d03be179828301de1a7c01786db020e0b8416f82db0402053414d8b5285e703bc34f802f0d361b6416d8107041605342c2883305e648d422f428381de1a7c141414d85be0e1a077c14d05be03bc017835d070f2dc4515803886bb041c16d82eb8f0e0c44419429b8c2e03320a6c0390f5e00bc3dd82df14562dc2083c14d020e1ebc141c33d005d08264d8828705323b7a083c283041216ac08342098412203a114c21b0f150826114810701520a94153814d04120b8416f91810506068401785c917fa294c1dd941685070cf40a64229a8ce041a10dc7692571053610482e105be086c0a681ff131e0b8408380cd020e08a4a3382a10dc2086c16f820905c205340ff841d0896095e7588ebd1a3e244c74042298da208a416f820905c205340ff8107059a0a0c12b916b05960dec2be4283820e0a0c22586e70dc20b7c10482e1029a07fc27a840504d90a0e17080cd020d09b617082df05b62f02114c21b05be0824170814d03fe041c16d81a1005e1a7c9d88283206e1b8437386790c0225f427a840504d9053610d820905be08a401788a7071640fc2b7814c8453086c08382e105be08a42b781bb019a3fcc5b8422985be08241c3421b8412041c17082df05b61bbc37286eb0436019410090371faa010c2028bc084371b94104810705c20b7c16d8e3d0402442468782991a350826310810683cf1bbc37285dc820738840818da8820f0b8416f81070db21bbc3728bd50bba0a8c15281e70c86195c0c181e3252e387c5bb809f1dba2e820f3c7c7020f08240838d5b05c20b7c65c81e71b5a268436886e70fe230dc103845b13b22e742468b9121a62eb20f3c5e105b60b7c1708107043608a46ad82a11972079a120c56f01a108a66ad89a9171a434c56d421b854e0b7c17081071ab632e4077803904361b9c6ff421b805e0a8415182df05b6086c5658adb05e2531210dc5e103cf1b840f34209820e356c17082df19720a9425141a383fa201a077c2df01dd041e2f086e70dc20b8416f92e5054a0a84083818b0346079e7038dbd0476371a0d1c2971c56040c5bb8b4883173c0c14b8dfe820f0b6c16f82e10bc21b9c2a984191d7103be9af93b108422dc2017c02f01de041c0f481db0aba08a4377938c820f03bc0c586ef05b6041c0d085fd0c0e00bc21085cf05be0d44523821b0a6e1d7c28d81a28317068408385fd0c0e03bc01782df05b61f1c29b915317ea1d7c2ae82b10a360a6a083c1a105c20b6c08386e50dce062c454809c8317068408386010dce1b8420280ef0dca0b846ad842105be0b6c1ae80cd13ea2792083c1a10c7a03bc6ad82e1019a041c3e38208820f356c17080cd0dde1782077c02f0342173c2e482e105be0b6c0f387a105d61b6437786e50dd6090415182a505421c3c7d592970a32062c1a887270c16444ca4e810701aa03bc05483a50bb9041e0d086eb0dca1c9c30586ef00860f145e685dd072e0e9c1b28107053a339a120c2df05b60d4437286ef158a1bac4ae89391b5a166c0d085c705c20b6c393860b00861d6c3a58c3300be0e9c5608419020f0904083439785c20b7c16d835d8c8213f2175c2eb0f4200bc21082e105be0d72175c7a103ce00bc1cb82db0a1e166c0d085c70a12146c02f818b0b9e0b8435785e1101e442405482a51462010c31e82ea872f146c284930103410d761008bda81df06ec1c080ef275a279a0f3c02f084206842e782df03ce2dc401c94b502b2086c0774341854613520f3c1e705be43f214dc5cf06a2291c10d8a6c83cf0b6c16f81a1084200bc2e781e706a2086c34b840a83cf0b7c21081e7005d076e0c181db055e445a0f3d05916e1068e0d18b70805f06841e5860305b60a6c017842105c20b7c3d081ff06a2079c3778305160a2dc471c835c83cf0b6c16f82e10342172401783cb0c06) (ReplayFast.packedGroup 6 0x2244006800b0a3e24040f785950b5e10d40c786650ae209dc0e0418f83ea36bc0668fb31ab622440068009120207cc0f7859506960cdc537818f29521d7a0bac7cb016e0b940ba82e51ab63ecc2c186f305ca197434090612036324c21742db99021b5c18982db05c3197434040b783ea0b8461a86030c0e02dc1ce80030b6616b40f980d702e20cd205bc2e10c0e180c8938c3503ea0cdc29b834b1666035c26493c7109202dc1c78c3d0b7242b4461840885c30b841c88c3d05c90b861c882e506e2171c2e585e90cfa1f2c1f182e11a410f8e1c882e50b062b921c8c1f507220e7400185b30dae16b41cc851f06260b6a1c8c1f50bc2033461e81f50bc203347d98e3d0b8e0e442fd90fb07c6203c4bd85f91896035c95a85e5244a160c2e5859503de0cdc17f818f17a6113c2d7874d0a390e462e485c700e607d436081ef03e61b8430285e1017225ec066901f0b06356c7d98ae306ba2adc68180d70d5a203c5fe8c2b15ca11cc37894510722398c6ba8f7f1f2a231c1f58f1887231ac41c846f19f220a6478446e18c1617840fa80431faa203a360c5e103ea30f406645eb8aea17aa337c2911c0d198e7ac82911be9194655c829d050e373a2f6cc13026e39ea2f4ca7105c9173e5a0932a832b2eb45d28bbb032a2e622c3cbfd1195137e09e840a84f709ec6af8f7107d63dd213dc27b1aba0fb47b9427b87d209ea234ca4915422d545dd880b17850ec65048a6315ba2b5c4058ac6863702845854315853a173a189c89d1fcd092612382491dd50c2e1488cf4847f0a4c14e8cec84770a1c79541ab85260a1c72941658356059210ec27d1a91084672a827d1cad0736288840682cb05947b541ab852609f47a64165850e3cca0abcf2b050a378204dc46910b900d602086031409000e1ce86c10dc2083c05481cd035600fc0b280cf230210741a6821d02ae112c80d84450cba284c7488e951d2e39ac01a85f50696000c3b483430421000e20e8e93007e05b418987dd2752215426f904b028e0ed404d88371cf2205c413831b000508761ce81ab0e2e24ba108c5f5006a00e408a90471d320f9c35b83b11d3a20fc15c88131cf208eca2f4165873a073437086c1015208fc49781ab0e1e0c2c74883151d3e1bf474d85ed28f6198c74e86670cca194401f8c5518ae083c652922d083a0d341088165275205445088e97120e1f5433741ab8d821b84054839d068606ac11f947b0bd224ba0d5c343073a1b84360821d125e19741a1839d0d82073410e86d700721b844978bfd215a06ac3be915a83570b942258e951c863a7c4f481aa843b01041a5821c839b1b0437081cd05ca112c226865d1426161c378834300721c0a2c3c39d0d821b840e682e51546112c1a68fed0686253c0b841cd873a24bc38b81cc82cb161c0b280a11de51c5e1a5917c839b1b04370839d125e3294020834b039a3fa410e8ffd0e62035c14988928e1f08fca3d8f99125d1c0e3df86808de317fc96380d7051634da370c39d03921b0450987e28d830e743608197832e0a441428e828d830e741bc88d30ffa1bc2308cc0505223152223c0b3001615c40df8033099e1b021bcc3791d360a446d14379853a28d219ad1271092010491680cd01562972108c37900a9055e36b8a130f7e055a0dfc437087a400c4fc80332395065e6ca827d1b2d055e36b81971fd20cec36b8335073a065c7f4804905ca10f4223830b04221f243e98d17243e19645448a570c22055c18181bf12d6012471a88450fda01fc3268c6c832f1b5c1728335032e0c2c370839d01ae2524378c7c9243d065e2c38196866b0cd43e48d16866b1b5c923800d05fe0cd495b46e199161c0c186877d2826449c60346dba0360d6c813447f88fe045236bc39f127e1efc3d9839d068631fc64088d111a60bbc08546d18ade158c2b4855d06b20342360c0a922c118be317931a8d2f1dbc95c42039fce080c5fe462f853223ba310c03b248d17a62e492028513350c1448cee804f17a401346198a16136c59c4611a00628822eacdf91bee1ac46fd43f387e62cec59a45cf8d62379a2e6c2a10b9916de33d82e48a8b50742a2882e8b57027c52241dd96fe0fda008c1dd036e00422bfc53d0a5e05c22bec4cf2966134208ac039022915d614882931c19154e1909322839f2cd44ef8bab039e2a7a14fcc9f135109565dd8bbf0936027c550829f175a03642a9829f175a2efc5dd809f1542073c3468bc30d161d1c1998254853f0a7c5aa833316290a7e5dd8579053e2e643cd88751fca027c55081b123da446c5e1836916e62dc22a9c91116a90a7e14f8a4909fb0d2458a429f97762efc24d809f154203f4467912106d221d47f2914b01a63efc5d280bd053e1cec8e3429f813e07f43e7829e890b2eec5e18aa102f606c427e802f06d20dac5aa8485224221d44408fe50fd247cc8a58bad01a612a43508b99225a251456d44858922125c2428ba5173223dc5d644fda1ee20147f287fb10ea13f4071c0e3177513f65e1817b0362154c5d2858309fa252a2a9c0bd216625040ad8bb51ad21ca458a44fd8362356c87084a1177e2e646438bac89eb06ec1c087dd00220d8a25cca3114d9128e133907e83ff102c1a781fe804f0fac30880270c5d10a64ba893288430fac7c24419805e3032205c02f05cd0f6e7fb8682875f)) (q (ReplayFast.packedGroup 6 0x2ec0718199148a137c98f84c901c6066452284df02b6136c4ea8ff90a420df226fc49b09221e4441a8a3e86fb0664522857911be132407185a110ee220442787e9219e19a43c88a3f09ce1e3c2c980d306fa290226dca450af2237c05d85890e361e44169849b294e036450d8a410e5e4a34a0f4199899202ec07182010ede136c4b384df02b605745d88b110b121c6c85a872f0331137e07184df0ff23f947e590f689bf136c4b381b10992038c8598b110cd22e8226dcbf101c5066680284f113d221c45a78d9e81c708049f38aa11492132426d8bb50a4a066407144db8e762c544b6872904aa1ebc5f288e4899308049f38173134a27848608b5f06d245d44dd44b1a682234a227cd25052e33b2221cc8b00fa104e3a892f085070a0c14582911b69028e0fe88d280fb322c2ff803f0826028c3bd878300fa206434184090cba2d0c8e6407d81461dec645807d230205b605480a716862cb4813407d814619d43c1877b0efa104c01f8c8b0de62ff403e834d154a10d43ee816c80fb1bcc10780c3088a112c03e84dd02a22c6a03ec03f017210d4011885528b201f440d80e7028e23149ff92a6886b407c84d93a88147322c05184348827104c64584358ea21bca209c03f014619ec895440989b62cb4107865d0485028e2ff865d03de1a1c3a8820f01524604051820f0ba61a6c57d43fb8b1227e428189a3111a2d0a1f1c50d0c310f3633d8041019e029c2db9281134603349b1820b0cee00cc32592590122130c97a82950c260f644b243cb9e060a047a2439f8f9e1bca1ccc1fd0fc50b0e1618b8486c317e455887ab06c10d4e0fe892e83cf3c3c1458f6c820f0e7c001401d83ce041c017851f003a1bec3e481e7005e041c28f801d0dea0af437d87c7015244a415f87d106410076054918100390c86017892e85fb2eec4f0849717310076323863d003a1d7427780430799080e1a6834f0815079e23982031b5e079c2f04203805e080a173c343068e102a101c2e70a3e032c30580a91202274c1959181019a25ec21a8c9708860c845938a6911a215c41ac83990666080a173c6ed003a0fec3ae851f129e13bc0548f9682a70074324935d0eba054c09a83fb097a147c27780a900c1054e32487590c624d743a6863d101e02a40a982fd054e10220a9c68b05cd007600e815285fb3c4414c8f9482a719249ae86470a3e02a417e819b1726054c19b833d1781054e324935d0a3e02a40a98c9705fa25ec31e80cd0c622ac448089d30eb21d341cc835914221bdc28983e310990c86190835307330c0c2eb827885fb19249ae8153192e147c054832b0eb20f2c1908353057a09e417e82bb10461bdc2eb839902663adc18143cb8eb219249ae83cb0c6224044e9874d0eba104c37b811f097a283c47383270591104e324935d0a3e02a4318863d0e9a1026289884d22520f8e2ef8038879712c49f443998a3e0d0c199855326563b8a0a9c03f0c924d7428f86310c7a02a4558874d0eb2224403084bd0dee144c42691290bbe054c3844107820e36ba1c8c933003a36b444783910eb231621c8c3911b5a17f44478b711b5a082c3cb87cf072d0e466d6893304c6102c7f48c790eb21e1c66a83911e9d0e5e1c88f4f053a37621c8c2850ffd06960d28200871f104c49a4371a5b6066a1aecbb1174e11dc5904341813e2cd219acfe7224e26ac22b80a920dd0bee0fd805504010b9e01786f685b704544dc89bc84ef395c14c8e4e819710fc02180ca845326ec98c8b2083e717840c7c5b31301063601c80b706e2161427486890f7a31c48a88277031a1e2c0f987870ed21d9c00580a90e3e198450e8a6f1b5e161c09e840b054225c431282fb07b2063a0c6c2770f7a00e429b865d05b608a40c6871f0795063613b865d031a45443de8689007202dc114871f0d0610cc19a834f043e0b9c9784335816e07dc3bd8335143a3fd400581ad085d0cd62c280b706e20cd417081bb02f2503415543358cba165413c80d10026002c057850f068205e2114c7bd207a1da405b8afc831b09dc8a887bd0d1200e41b88537016e1cfc1148787207a0cf43af865d260220f4341818d21f108a61b8803904ee1cfc11491510f7a1a2405b833503e6002c19d8a1d09be36ba19ac71f06e200e413b873f045245443448585016e165432e877b0d0612ec219833b05ce087c0bc80d1067a0b8663b81f6845345443de80a905c208a438f865d088a1a0a16dd15105b61a22170d1510f7a14dc3c3903d088a4c0440c896485b71114a5f4277816e2bf401c80b70d12454413b813d08161ef4638876906762f841c0834f03ed09de3de84f283eb097c20541f38f7a08a20f7c5ff05c102de0fa80b7187a0cd406682e5130105d600182e5088a160c2dd40b783de02dc274817483df05d461a87cd1ab607cc0f740b782ea30d42c080b705b607cc13b8175016e160461a82db0bc207ce0ba81f303ea25ec1cb80cc85b707d41ce85b307320b6a0bac175066b02dc1a5821e845316141144175873605d213bc7190d0107be17285e0831f36b43c5821b1cbe38b20bac7cb25e205d417287cb0a6e28e20bac1750f9607cc0f780b703ea165448088911b5e147c004800d019a160c1ae8fb318721ccc2e987390a6e0cdc8f441758f9602dc0fa837102ea36bc066858315ca07d46d780cd0b06) (q (ReplayFast.packedGroup 6 0xdcc85d4017802e00f400185ee807b005c083801707361bca00fc39b0bdd005e00b872305b6162c00f90d70f1241ac3b1803d08963f34379834906660b9c1d38375061100f6972801f802e1c8c16d867d0cea096c2c587790f7a080c00a8019003e003426e839514fa29bc3ad8349007a0be423f824307b21c32101c3710056495412d87a911721ef416d87790cea005c5498759068e0d2419982e700d20eec1e1803d096e41d461b86b70fe20ac4356861d06462a6ca4e85cf200601e4134403d802e096c3d488b9068e0d243ac80690776495417387bd007a2afc4628168807b096c3de82db0cfa005c21e83cf008e30dc01e88c501da080c0a0837303f61bfc5a043c3802e096c3d488b9068e0d241b8875900d20eec92a82e70eb61ef416d87790e4619f433a8845284e3f341e18307087a21548ec8c370486080c46243bb8e460e9c48794270c52256a1b8c0170e460b6c2258fcd07760b6c222825b0f7a005c1b8834909b60b9c10087e289b7258c07388c5106213260988c4286e3112c22287590a760d242028401068e00dc1b880c3202d0e5654984dd072a2cc2140cf4105023bfa24fc09f172911fe0fd8806872b2a4c0a8810b062d0ce60dd838106c50b6e16d801705ce147a16dc4c90a3d096e33d83e2842b14ec31b9024840710449264169986e04f440340b7a4aa111428f4017802e06340b480b7100e096c0fe402b80560a143e140d987ba3f8a05bc01702d20b6c20584db022a0cc405b818d162e2c444d9821506722b1421f8fcd161e080c58694a301b2096c5394203831a0b6c0b480171622085405b84db022a0cc42058b1713660ce4562843f1f9a2c3c90388810fd202e424f8b09272e080c50d433981720454335877d0896253c5879207110221ec3f488970d8a1a341a78b0d1436495c9cb8b0885b705a40c68115002e495428f844510622c4424d89b282d3063408a801702d2495428f844510622c4424a84830fc62c24586811b1f7d05a600b818d1622096c53982db023a04c481b80b9002e02dc3be84450896310c4a78169127a2a3c7e242db802e063412d8807024a04f40fd8169186d085608a849b092a26d492b82da816f063400b825b06724b9437981310bdd005e00b87bf016e1dec10a86f3066e0e54a564215802e1efc972844b1f9a13c205bc7bf25ca162c3df9061042a005c22284ef0796112c22280b70b1613c44f4904b298600fc23f8505205611aa278c0b701ea2c02277c58b0f7e418418e4395872a17ba26dce190f521bca0b4c11502d212542419067161113267088dac87c700bc28f425b813e2c4206ac753204100c606a82e50cd64bc437980a9067e00c404c80cd019e01844c88043046e096c2628b8717021be4202868b159e2b4456a857b15a5096e01892f101aa1bcc4c88237019a026419f82e507c604cc08f825a87c71be421586a12629096e97880d50de6264405480cf0086033404c81470d9e0ca475040cb87c615c204cc6df08560354379865d0bee1a1c018833f25e2406c10782e5019a264411b89770ed240f410a924b262900c697886f32036197410780a901aa00c42fb861b064e00e2018c6f305724bc437c803115d2130c065403181aa4bc437982b90df2096c15b83290de60ae497880a9197e0354357866b1eb23f1c65e8ef11ede17d404c860f1ab2091c1f5862d0062018472c433f868e00e2194c28b1dfa34c47848f11065238aa193c6870486018437f425b825e399206ad2f10de61114193825b01aa00e212dc2b904b61be206ad2f10de6406c21d8cbf089a356c193833f0cf219cc1078445254626fc0dd80d50896107413783450d9607ec264828b1ced0c9e06a83270071035697886f320361134222843b0cf219cc33d803906864bc401b86f3041e32fc6ad8c83014202a426d84ef137e25ac02b819b15b603544d644ef8d3618cc30f858c89bf1b4436d44dba54626fc0de8a4b03350c9e1a1867b064e2b6a264cf591ab23bc47b08f1b044e3dba193d2f10de6406c1a184450ce6356c11b82b70c3e0c9c15a9173099203140fe938889931bcc97880a9018e051c06ac6f3041e4bc4054811b01aa4c5a215d3ff1ec108ae16b917d073608aa1f9c37f07570eac1f48d4d04fa35621f8c37f07560f9c7b3827d1e910eae7ac827d1e7d0dfe7b0827d1e8905360a68159868602da03dc15900f50df62f1827885bf00ec16f82510b8e08820e7cca5125d06863b785850f5a40f492885ff1231038e0d084fd01c506861be80e30ede166486781a1019a4bcc2c5837f03fa215ca4592bb245a066c8eb9417283e19a434583f31366073c16983ab054e40dc1678c42875707f41a982cf1d2d0dfe06692f312f61fdc40a89170cd21d020d0d0cf06fa038c1bf81c70342027c3fb949b07e20eac11180bb057e29942158861054a3784266866916210dfe867837d01c607f41bf8cb909920d149d2840b1b2d13261be81fd022a26cc70c8fb686ff0df40fe837f0cd20df44d980bb022a2c44539849b05a615e4a5380d301b222c4586437f8416083c403437d8ede16143d6903d24a217fc1c193c11231066666a80cd0d0a368a071c0730402132407193e703322a741be849b09222a7c41a8a9686fb280405d8a7306fa05745af898686fb15e488c887920ca14a443781af06fe490c54041998992) (ReplayFast.packedGroup 6 0x159c7f487af14de0e946ee819d069a370c1db92d482e3000c7f4807f24aa0e843ec86010ad615842b3855b1ab6406418d8ab106b60efc34d837104620dd4023875b0046053c2e288c1096101fe224843f089601fc27f8a6702e23fa40d3802f0a3e2ac434d84d6834f3fa4224844b14ce10fc30285fb077200bc17285610ace147c14d84f9125a11f434b88d107da325c5c9874b0eb622b40d3417189fe01fc22582e30a3a1724304860507820cdc28f835b192e0d3c1a381708a3b13fc17184490896299c03f843f0a52147c28e8ab08a530d1c89344ff8d6a13fa28ec69b168d13fe03f844b087e0074302802f003a1c04195851f01522ac44e684d78c621bd203fc003089610e421f80430892140c27f850b09ba135c29289011272147410780a9003a102c01191cf00fe4a6a28ec4ff0a3a149626b80330fd914762258901026231f227fc44b087211242b880031346449c01789d2804f368c73f8d1b1d5a009c75d43158a76191c18a44fd8c8e14ec3918c59246a43344c2434b869613c620282e481bb000c995838d01b913be0018b6889d315642b5878a89b70b44089445b88b6127e51b92a688b73a8475c81351b51110e2c1894a884f28ec5f1440f94e203321f0c0031c36385a1c2c3e1070a01cc860839487c3000c04f807316d90f0ea5f892e877724cc92a86030cfd0ec6199818c874f0d1c08943938e4606321c5c38b18350b9617283b1031a000c17283b10c1a2d92172c3a700062d940018a3d05ca14a41c98a950af20eec5cd920f16960ccc58443bba18e0ec60018b98874f000c1a48b0885cb000c5ca42018006080214fc0031f4d044e00183c30006044c56b84ff14c6436c1b4829f21822b6a14fc00303222af419983b08227000c56d8003077626a41f08191074e103c5678ca3013a14ac0898ad307aa0a7c3de84e917fe2b540ae8d0d0e4205c419982e4853f000c0898ad307c2103c56783bb1352328c4878d5b15a20a7c5fd890d15a90ebe0ae83ae8227000c1dd840f08860f840c8809d1352328c2138a63000212b42508ad915a22b2c9ea85b305a6044a221c003159e26a424c86411ab62b62207c40f094e4542207c003074e434c56c83bb13522b4c346915109d212cc64c8ad1081e0cb2213c00307760f840c881c710fd0f8600183c3957a000c3d243bb80060eec1e194b714110f0e00183bb0b0a0f0c56c84c522a50f0e00183c315a20eec2c286af0f7a4544274945b095e2b54567842715a50f0e1dd84bb22a10eee0018ada874f000c0398adc87471eb43294113800603f420e840b017e044a1cec445203652fc69c439b806e00ec6d7439580062c4a1c9c003093d0d5e2ae81bb01a1017e6d78031000615bc2b5855b24aa36bc0bc93530f761ebc36686e311a20dd4221875b0e960d5c61690451e3a4b540b8831b068e0ccc02f88d3118208021abc7bb24aa1ebc468835706eb1d4464b435780062dc41ab820f0ade011c13a81b709710dbe001836e86e300c46d7436f83f6234a1b6c0031b5e19e41078d5b0ed61a743d78afb0f8a028a1a6c7070e02325a1a5c83125da0fb4490434382361f8a19bcdaf17fa147a118c3e10461096695682590589054e6d7815300390c56001879e820f1d6408342e580062b1a16ec003013e2e82104c9cb158a116c1044185830a222a167c00316290ab600193ce83df000c5b64175800623120acc2730c0e05640f7889f12661df40018175113d07be139860702b2087c15685eb0e4607ba156c27302b2181c10f8723000609cc303815902eb087c3e78003074205d2139d2f124aa36bc3be81ee844f000c5b841f9800607e20fec00303fa065a0fcc1fb032d07ae0f582931c121ae470041eb920a0c546f241758f2e2dc20acc3111916449c0ac81750b16493c00587510e0a0e8401d85eb18e2000c30389190cea10741b9834f12e208bc17d825682eb487c0b1c7510bd5056627989330efa345c603940e820f48a43a9863712ca1e2206bc5ed048900f670582931bd1007e15c82728007056400f82dd007a000c1a180d68007007c1b781eb0005035e01e882d01ad000e00183a281eb00c40f340d7866e035c07a833701ae0d3401e88f10f09035e01e834d14f62c0c57b8a231f5a2cdc47880d6803f041c00f81750736058c01881750736058c0f3401f82ea0e6c0b192f102ea0e6c0b181e702ea007c05482e502b200f41a58337069a0d0c21d839b02c638f40cd81f90fe6422411983c7158505d60b18227131e39dc0ba82ac844f007c01e836d07460a841538163131e39dc7408ec505ca0a5c20e8da928ca0b3c2258d1f1d72089c758401f82c6007c37943238b9251ba146c28d2619058e1a5834302c50b0e7f4917d1ffa21220b1d2bf02c508ae2ba8dea843b1334161416382c60e74115416382c6041c2f54211842208746ab4211850e0a4c6a041ab8356084216bc23f1aad0b0e272825b84b60a7432a425b9eba0a446fc403d85861efc12d82d7065617ac1fe8bfd0b9217442eb82c3007a0c2665281e783ce0a36149828c85af0c2416b839305850c2612d880f0bc202a495c82dd019a42ec16142db9e8a0a146ff425b85861efc172858b04b60c7416d8a1d09e6002c21742db85ca162c12d831d068e0e4a12dc2e507361ff400b901b25b9080e2c58965007a1c743c4403d92ca))))) (q (q (q (ReplayFast.packedGroup 6 0xd644c445259fde058211ec311047912b62838517266d04fe09f84ac89ff173415b84ad90a2000a24dc5b11211124e36e85f710511176895851e87c744ac0678c910d0a2d0c59687791f350f1647d8f56877f18d4121434d9d6e2cba138c333082509b62058fe904da04d40968131080a0b94138834d07d23aaa1a6c40b04da04d40988eb284e3102c136812d02623462136c40b04da33cc09b8da084db09b46e8840b1fd20d346c08df104e238041538e0301b60f12138c26d1ba23fa46f892b7136e363401792fd083a0c441828e0510e637b2136cfe904e2248c4f68cf3077e37dc202826c877f0efc20543c59bee0efe09e8da0869b04a40918df7080a33cc136cc6905c905361f582e4800705340014173867a07da001c26d00060efc1a68173078a2fc42924003800627421a6c34906990f16294890b09790ee648b84bc8713124c1e083b909360f12171cf5507d23d6a0dbc8b90ad21ea42b481a706820b8c45c87632132430410388b900e62cd40d88369240a0e220d3c073117106062b488b9036e162c22e811482e313fc24683c481932e0406440f386ca06041ad40c9819205c41f140c9819205c40178bde8193356c25681a70ab201048a480f30191177e0f4938c8513194449183e707da0a246b240e38dea0afc49940038006038a0ccc00303310d76001835c83eb000c0fa44658006119223fc00308fd0e7e001839e85fb000c17e435380060d4a17dc00305f50e4600183908147000c05141a38006068a1fdc00307f50e66001839884ab000c12a448580061212216c00308590b8600182e08023000c00845cf800623320cac003032911a600184688b57000c2d5433180060cc22e2c003151d16f60018bc08b6f000c65c426d800609b22dac003167516be0018642800f000c00341ff800607fa2d6c0030cad16a6001896c8b4f000c5e144f7800613da2d0c00315f9164e00193408b1b000c54b44938006124a2c3c00315cd15ee00189fa8ad3000c5df456380062eb22abc00315411276001849c8aa7000c995452980062722292c00313491476001893a89ff000c4ef44f98006342226bc00316a112f600187f68963000c39a447d800624aa230c00308c1112600189a28817000c20541fb800607ea1a8c00306a107de00181f68827000c5aa43cf80062e721e2c00317450f060018ba0877f000c4ee43b98006275a1dbc003174d0ebe0018b0c875b000c5d543a580062eba1c6c00315310e1e0018ba886fb000c5db437780062ec21b8c00317750db60018bb486cb000c5d2435b800629221a6c00313650cfe0018b10866f000c578432180061f3a171c003153d09be0018a72848f000c500423180060e32106c003162d081e0018bb2836f000c5b741a7895a454a064c0ed019105c600181710d9612b436e81a7040e06dc0ec80ed075906de001820d095a05c436e86cb034e06dc2d48559173e492c0fb420d8692000c0db855b0aba2e041b18afc836f000c25681710dba16d42828bdd10da13da0b8c7c702e1069e2de85bb0a0a20ea0d2c20d041605820c0c48d075d05c6017921882c3169c137811280eb281c1f5809480bb39f4123872a808f0584089400f8006356c02e855d0ad2158c2b7800f005e01d4225843d0d6a495405983570da203440de80a306de206c4f780470826325a03ac02f02e2356c03a8daf224e000c6d7834905f60de203ac02f00ba356c21f819300ea060456f86f4833b000c0ce41818006147c05391290376067203ac05d034a069c089802f0326147c0078075057e060203ac02f03260694007804300ea06dc48f892e830315742b780430302147c05385630a2644a415c81bd12d6206c2d38ed102a60e1ca3b41b7800600bc0c9805d087e069400780a71ab606dc0a8881b2682051a0dbc6f70a3e06dc1ac8374836f25fc1ba41a780ba356c0d381b704130d1401c41b7800607ec0dd8b40834f064c19041a580ba029c5ec419380ba029c02180c700063fa4893805d014e10fc017800f02e2356c5a38695034a2ff415f81bd032629aa0d2c0031fd2449c01781711ab607240c9c34505f5006e5b08da8801f082c10781a50326082c10781a5001e006c106805d0ada36b421f880f0dd61b64979902b164a0b8c236820906ee24520c9c44b0dca4b920b8c02f00ba06940c98fe9034e36bc28f843f02e2000c41a86d482e305c434f9402834f06940c98fe900ba112c300867302e249520d2c32b08960e820c9c1930d2201742b78bf6833b07ec497419380ba064c33c86090c0a17ec1e28337003a2f1c4b5419380ba05c43d7889f08960ff20b8c0b30d3e0df202ec33f00b901fe00191270a4a268c801405f932a409202ec00300fe3fa402e84bd087a102c6d7405d80fe3fa402e802f00bd037e5e680df0532155a06fcbcd06ca0a744f58ce680bf4d4c6d7817920050176017800301be01fc7f4817124aa0e843ec86010ad615842b3855b1ab6017c80c831b15621a4c1ad83bf0d360dc41188375008e1d6c011814f0b8a064c16483cf00ba2a140db405fa4aa1f6433d8d5b04ea02bc1b683a5069a000c05181a52542017a06fc07f1fd2037c0b8c7d901331b7404c40df9fd201fc1d087d90ace15842ad8ff70ad6492c0b8800b0032037c4f78145033a1b34018419d9fd2495413a83a10fb250a433d86010ac2) (ReplayFast.packedGroup 6 0x1f403986f319222cc47cd81c1002a08cc1a7834703f61eda03ec03f0a260b1c1c1851f0ce2089a01fc0b70a3e196c28985d70bb6174492a807d021600fc0db814f2262258c8a7868522a205b20a7c0b7007e06dc085851f0cb6175c2ed85d10b92053c0a8864f19ba05b628f839f10620dcc1c341518a2605420a7c03f036e042c289814f02a31b0c418414f807e042c2e885c90c9e454429b803f021601f405b851f0cb2144c2ed92550d0a05b42fa844b12c6031487090172676126a01fc0b702a6144c2eb85db0ba2495428f8a71141e00fc1198343058900fe085807d007e054c28985d70c921be40cd8374821702dc653925480fb176c00a800d00fa25ac0ce851f0cb201f400a800d0bb62df492a8555021501f628f92550ba2176c2eb81a704b202dc0db800d0032054c289814f0aba1134124807d0462154c163811f023603b40a8858107a209ec3ac949880fb06dc0068015031203a41a6807d058a04cc190933d0d75053e26e81530a3e196432d814f0462166c937414f8a3e495412c85d10bb6175c0d380b702a6144c163811f023603b40748553029d09662eb85db0ba229c454141a786e62a0a0a7c1b71296053c0a8c321070e3dda01fc03f02a2069c0ce42498bb6046409582c714b608c20d3c51f24aa00fc2268a8280fb03a40f6834c807f17242e885db0bae144c28f865902a6495401f80b710aa0b1403e88bd0706089c2cc9255007e147c55d83730812283c43583e304660d1421a407da4aa00fc28f85d70bb6174403e867106e605be1f186f280fb02dc0d39255007e147c225814f00fa312c985816e834f089c28f86590a26495401f85db016e215416281530bae1744507823316fa066e1a382fe829f147c339839e816f054c28f86590bae174492a8249016e2564546819b06720c0c0d38259007e053c0b7911503d24a8212cd2550b420c5c1a483470ea608cc8848160834f14b40d3419ba4aa02dc54685d102a6144c0cd8119058a0964119419b8336147c92a827705e20d1c9c4811285e3495405b8a8d02a617441a387590466058213bc5d70ba22bbc167419ba4aa02dc54685d102a607dc0cd8161069e08ca0cdd2550a3e196412480b703ee14e40d383d10335069e2ca858118c9066e92a80b7151a054c289819b014a4cf4162419ba4aa147c0d381f7016e2a3412481530a264cf416280fb26e20d3c19140b78492147c92a85d70ba22bbc32c844b016e11340b6819b0696089c19c875909ed092628f9255034e175c2e88aef0cb2144c1cc838b073d069e2eb85db0ba2103a0cec51f0cb2196c2e885c908122d0c2b841538a26200c19985a0829f00fc2ed80a510aa4602038cdaf0a3e01c45c980a90c3a066a00fc51f003e0582038cdaf00e2147c0548043019e10fc14d83c3001e15a41a38113029e24b435e8248829f1d640f340718786089c28f84b500e2053c00e83530772183c0a9874924e9053e25a83c3029e079c3ac815380ca182c496819d0299053e032860b02a628a430f40718786069c0a7856900e20b441d3414f80ca182c514845c80e3069c25a8c4b0c5e019430589010a3e36bc054862d029e09dc03884e313a9053e29b844900c24ea4969885b029e0ccc1a3875926720582038c4b500ca0f0c1138daf062e0bc41a38113125e0f1c038813308b22d5c17241a7896a312c317860b0a3e36bc0548003230200740d3827706920d1c27189d500d6044a316c1f1125d12d6032860b0c5a0f0c25a819d0e9e079a1dcc60f07720d4a25ec1bb06a50676113851f02c249e4202819d096612dc15b860f097a0d4a0cec51f1b5e02a40668061019e52fc08f84c1011231d40ce44b580ca182c3168daf0c8e101426184b5019918b617283eb0ea624b222ec2e50c5a03d21e1c51f1b5e02a410d90b507860b9422e860b07d60354496445d88ba473c7e443c39b5e0f0c021851f1b5e02a410d8631019d0f0e032863d0786035420243c3878636ba31ec51f1b5e02a4319c21b0c631c8c7e4462d87d60fa449686e90535187e17283eb12591876095892e8c173e0c149860a8c1f0c840f344c78a1600cc263460b9f060a2c77d427d87d60f1413e82931e79036e06d83ed07ce349c14c8d6481b7182c14c8ef91e0e34ac06d8e268c1735c41f48f7c89e30fb41f38d65050e350a13dc27b09e11426202828905c9021e28c85091fd2282a03dc08700f517ee7a983eb1eb5081692a8daf01a23f9c32e8779040917e65c794628bd30f9420e85e88bdb02a42f64587887222fa2b7c13d1301159e16c8fe888f301b4038800305b2044a1fdc5670ac215bc4e1422d8d0a20644b283fa83bb10ec062865d2036083c2fb84df204e028455581dd21aa08b21c3c587078211e41c3406380c63a2a2fac85b0ca61a120d3c00305a6069a2afc55f089229722d5d22d1725091e2d582468bdf32941fe445d80863fbc22e45ed8d2e086c19045e99032193a2adc55b0cb2259451345e58742400c0b0804912d5178e301865d04f2034400584490449173697e92f08a53050c15f86f889b71974341821f0cd2136c3ed45258bee1b7c25b868286b3099c089420785a6081a121c58b04361e32071c20106f1017e0a180e30c02020436680af0cba1a1c076821b0efa1e0447585250286038c057842f0cba0e84400805f04861dc43848bc5043e)) (q (ReplayFast.packedGroup 6 0x1e040d94065807a0b3405d803d005e06dc2c285890b1615ec3368b21007a00bc0db82cd0b12162c2b9852108b6034c3c0877f02b6019469e91b9130100f62c285890b16057c1158daf0efe46e401e816700e606dc0358de50af619b416e858d1642138c98f406b82be054c0b5806b06f105ae0af858b0b1216146d791b902ce01cc0db82d1022608ac3bf803d0ae6138427180d3068e0cfa069c09f240e3f1443788770b1a153c06941679bbe0a4c6f9415f8b0a162c3c0815e82a716142c581530bd6057e44f92f102bb027497e4153800616142c4858b0f021dfc6d7825b01c600f48dc819100e613440ae82931bbe057c0b3815312e5059e1498ddf0a7a06448d5815320fd057e29e809304ce46aa0aec5890b161e046d791b90efe00f42c28de51be60b4c1038223166a14842718fc482a70c141878ddb02be362208bc4cd054a0a9c8de41059bde33c46fb8405029904066128ca5083d03f612f936281e708ec62940eb91e6314a05ec6df007d02ee05d849f0f02379409e8df88177368c3c0845a80d701940ad85850b120ddc04f931f130d01962c2858900ca01ac04f837680d701942c2806b03f501ce2c2809c80d716241a4828e80cb019403582cd027a116c6fe8d8b0f02138c2ee8b5d1bdd01ae2c4858b00d61e046d791b9109101ae97891b9063101962c587830efe127c166828d0bde15d2029c0650006014c1ca855703620dc403585a70b5202ec2b18189082611a42168cc1240a1514293836d08ee01cc17240bb80ca000c02983710af203b405d8365017a0b942548cdd0ad210342bb848f10ee034e42781c4817b014c03585a706e20e542ab85271982066a05dc0650006014c03585a706e20e542ab82ed094a4fc483a856906421a2c172835f092a104c75c833d03f50196029806b0b4e0dc41ca855701fa150412a848506b60cf4209842d0a8a461c17e84910ac623dc1b2405380d602ec2b48065017a0d9427c8053017615a429b84a701a61a2c0758fb9081a03cc196800281e7014c29b80bb017a129c06980eb1f721564345806b0b4e512c0ce40eb8d4a0f5c07682bf05664abc1dd40d380a6129c1eb80bd06ca02ec2b485371f763ef48ed80ed0ab215ac2b68003255e334c0fb846302260b5494a82a5055e0d8c11340bd80a602f42ab9233017615a40358064817b01ac05d8569017a01960328562817b071c02984b300d6110c05e81f70b4e4f8c345835f01e502f602980d320ea158a029c2e5017a0d6c29580d30ac6014c0758557095e01ac2d380ed0312104c1af854b0d162ef205ec0d30ac6014c075806b017a0cf421640bd81a6158c02984af03e24e342ac82e517ce0db429184d301d6155c03585a70b2203b48a7833d08d61a2c20983d30e6e05fc3cc405380a6155c0d880d30ac60b9429b806b0b4e16442d48227017a4e3c0fb810108261cdc0bf879506be32ac34585490ec22acc1e983a90fd6059c291836c8203014c29b80d30ac602f40b9938e817b057405e40f3867a104a05ec00306ca02f402980bb03ee0662029c0bb0ad20b94001849901a6158c07c805306ca02f4113862327aa0e041ad80f322e601b41b6851b115e00042d989c70601014e00182e50b0612842ef835b00a6422a069c0bb0ad201ac03240bb8192356c3e3856309f20d9408b82e50176000c017803901a60db424e810502023d6205dcd5b06ca0b9423a84c5005e226405d836d03860fba08bc0c90ac61f1c03584bf11320db408b855702a605761a482ce82a70d6c8ba90af085a1c2c19d83330629045e3e384bf11320db49308d5b06ca4d940f4800306b602f423d815d1bfe2bb473040d39ab614dc2c0942f0e52428c0b5882103a24eac44840bb86ca226424e8c9480e71c441b2406b859e09c403983950aae05fc03583710b520d241ad90db06d2089c4c986a70f2e1a8c4af90852436056c1de836c80d701ac138841d00e60dc41ca85570b5205fc1138797069222ac1ad921b06cd01ae039837105ca15e429385a310ea3f941ca855703620ccc209911b044e0da44c9868b0d560652032c189059e089c20985a702a6000c2a885570c460d6c1c084870d1a02ec198806b06721d843c98547116e0b943f388970a6a139c08b8fd10d8e034c03283650c4e45cc25990fe80d7000c05d85510aae0e04346806b1f5625ec15282bf1bcd01ae13a8003017615442ab862306b605f41c081bb0e6e121c34685a9097201ac3c98547116e0b943f3889709ce045c7e886c701a601941b28627183245ca035c1bb070209d42d484b90012000c05d87730c460d6c243858f0a8615243b08fdd29020d9417b806b05ca0f54611852b22e101ae0018595079212cc089840b1966378403591090db616aa0a9c5a70d1a054c0f6819d8aae0d7c0cd415382a6066e209818986660b3a0a9c5a70d1a089ca52835f0aad054614882971dc9027604e8723007102763dd87870cf60544066802f02a21eec1d08039068e0d2427e809c82a31eec3c38677005e03d40a7889f15e6298429486cf00720d1c03e87bb0f0e19c433b820b15e641ac4fb83050a620ad4936414fa502042e1a39362813b02742058003022608042de898c816f09949b1407da8c210ba01fd2391a3d005692a8015068602da00ac51f0b921744204803f0b32054c32c851324aa0b141638a550706) (ReplayFast.packedGroup 6 0x48c3c64153802e3fa430b88db0a1105362398029082a053400b8263181617020a6c01d024b090c033c21b0e9e1e2a014c02900ce00bc3b4802705ca05340db40678052007433e802f07f611cca6092630a0a04947ec8066829b12540f741238fda1cbc8934067805e009c033817481fb52cc208940a805303f4017802708e606dc049806702ea52cc20885010a1e1434285802908d50486344817481fb15b4017802708e603f400b82a7229e45440ba40fd81fa15b423985670be5024e2ca85970892048a013c09305b2009c090814d07b22a6c31b873d1fd2005c153934e8243009c92b802f030211cc8a8812115d6048a0a6c47322a2009c92b809305b205040178181003a0dcc20a84550c2e005c31981228283082c107801682470ebc241833e824307bc24184ee8127009c239802f24ae38648a885b51171021e1eb8fd7234e14ec91e403f854a0a9c7eb402788e64544013802f0711009e2399151005e06dc239801d070e0f5c0138131024a04dc01f8fd680e7240c274403f836a2d5ca4e8fe920862382013c02f036e0e1c239802719b63f5c2b682a70562077c01f812d011e11fc4f68b52807f336c2b6856b0aca0f5c2cb81410c262d5a013c02f036e03b41c3401d8ab2162c2c2802700e6007401781b7070e337401e401d807e16242c5801d2372009c0498123010e0b9408083e70205040658f8904810f162c013801d0b1246e401f8093020201cc2ac858502460de4090893308e61574048808f010e07ec66d81e3070e25840db4123807e162c013801d0b1246e4049810100e6329409581c8820311cc20282e502463294278891c812701cc01f85890b1600748dc80270b0a4d442fe809305ca00f40db812302024d6a091c10307d2045e16b823f0615040e0b38291053a3d5a080d35108e601046528101019e1b4c12993b4812700749a885890b1646e401384731fb600749a885fd00e600fc2c4858b2372009c239858526ba08842f58143008a1dfc076884906b901ce01f85890b1600748dc802708e6161400180cd00e60b9407585eb01c61dfc29e809326a217f420183d716ce193499488488127000c03982e5019a11cc8dc80eb01c61014049834912e503ae205826104c61012039c497091a0f0201fc01d0c061e042c580270b0a156401f80eb08e600bc34781b7070e476c01e403f803a180c3c085890b1646e401385850ab20104652915700460f34172802f08e60eac9a883f0804711cc0db91a708da0e1a00ec0270b0a162c2ae855900e600743c08023020604c408d8031007d040e97292f1054a00bc01fc1b7070e336c01e4023819a150497292f1054a0a8c1f0401d804e16142c58559003a079c2f0803f0199007601385850b161dfc011801d0711008e03980270b0a162c2ac803f1b5e0cac28f8a83141e046c09580a900462e4c021860b07d20b9466d8387018302740db407380e624bc039802708e616142c5878100624bc437980cd132206dc8a6838680e7009c23985850b1615640398781018200bc0db8387007a476c66d868f2086048c76484048183000c06692e5054a040a039c0270b0a162c2ae8559007e03342d681db0b5d00fe239802f036e0e1c01e91db19b60474470403d85ca0ab424583c0804f16142c58559007a02e401f8073004e17846d78dad0ade1bbc08b4027807e0304013813d03e9009e01e80c1053a01cc01385fd04c60884022814c804f162c2c4803d017201cc060803f02160a74013917d029b070c7234027a37208d41268026821704ec130840a818300f405c807301fe03041bc40ff85220a740e18e568183162c2c2803d01820b742c94073807e00f405c85850b1615643c0807318124bc497286e70276045a039c03d052e1e0401f80b900e64bc49728d31054a38ac07f8003027a4b72039c03d0f0202e42c2858b00e603ae0ae889e80e7180c01e8781007e02e42c586e71052097c205813d003500fe01e80b90b1600fc3c0829103160b6c7b0802f25f900fe01e80b90b12162c12d85dd237200fc650826118764d44089872d005e06dc14e8f791f023e24314830f00cb246c72e403f8b12162c01e80b90bba46e4127829d1ef20354202814d1f0100f62c5803d019a162403282e523a601cc075813307fe04bc01f810186120ff201fc58b0b12474c1728101194a197407a8683245200fa080c6f3021613ca075cf7b01d604041e5837f0426302c4f684211a51040607580cd1322329432e8d6f08563c0c16c82a1000a31bc08940eb9f16490414c8ca51e0501ce2c5803d019a1e04039812d025e02ea039c7810b1600f403280cd00e602ec098810081a704c420f40738f02162c066858902660ffc0e483ff23a60b946528b930c160fac3ac892c80cb162c01e80cd00ca01cc3c080bb0266073c0e440bb853632940754073807a01942c580cd017601cc097899106fd02ee2c4858b277d01ce01e80650b1601ac0208ca5143a042c1fe406b819a10ac0f386f3023e1974292816105720ca422d40658b1603342c4802f026a04b4032878107a2101460585f710520f2a032c0cd025a04d40988065080a302c6124065819a04d48dc804322562b1201ec585007a0194205806b0a8236a43c0825f0b5901ae2c5858505ba019401e855d0ab200bc1a0806b099a03e48de82b107c101ae03280031bfe))) (q (q (ReplayFast.packedGroup 6 0x118412083e080cb1504752833b068e01a2002c047081600fc32e82a50546083c0148027003a098c00285f702be18e44b8864d12ca14cc26786d107c2150450b805880bb143c57f4047808e019416c81130542009c06b804700ca0b6408982a1004e01cc02e800080e701cc3ac8f0280e708e43ac8f1e80bb04b409b8058808f00fc09e813b026a019416c81130cba0a84023800500ba339414b8d0e80d309bc106836b066d011e09e813b00ca0b641508047036e0b6408984b705ca18a409e813500ca1d6461f406585b2044c0db803f0cd60a8c1538027059a007410992fd0c064adc03e876907ee019409e84b709760b9431486c91136225443e881f193a092c3c484790eb20ccc1a4824711aa135c7534065807e0b647f492b726c64bf415185f3009f0c14189403f807e013c71c8ca505b204d430b404f807e07d401f82a7004e06dc16c81131fd2013c03985d500d20a743148f791ffa45f40328f8880e700742fe82210016086c494878a80d325347c0404f807e0b6402682a505460a9c09e82eb003a013c03390711f62077c46183330aa62ca2033c7232585013e00e876327b21e9c3c68ff50a0e146c28b8607062607843ce822107ee02cca5d403f8542009c01f85dd009e0b6409d811301aa037a027c027007e177415282a3081607cc2d685af08c20d142d0403f803a02a410d815a8057053408282851a8900a6034806705b2044c015800b0052009c0968135008201cc150803f009e304a039c02b0082019c09a82d9022606dc0148027158a2064085905305ca18a4078406980ce0b6408981b7005201cc04588190216414c03381b705b2044c039808b004e00a408582e50c5201a4136814d02a70a1409e8e88821703b425580868117009c32884ab05ca18a406d407380ce0b64015800b0052007410d807325fa3ff43c64073805200ac005806705b203b4153934b009e06dc08982e50c520a84013810b027601ca027c21b003a0c8c002804f0f1901ce09e8e7c80cf00ac0148027081603340af807307ae022c0b58153054e0a8c1528067149a514c2b6831307c216b441480050c02101c02583070afd05ae205808b0092098c0bb41538052057c0668dad25ca068c3bc833905ce1682039c0cd081613440338c371fde09842db82630209019e06682a705460a9494b85410bb2016497e8eb4805700a4039802b00ce03340138153186e13440afc2e70319054e015802900e6019c0fa414d9bee0a147a0406785ca009c0db82d9022618a4033881920a603c4966806881e33cec9b1828080cf009c06d80b9026a2b14033826c81b736b40338922805701cc0148027005603b425580e1010e033c328402b80e600a401380cd01b64c740fa8c370056129c0d192e501e228c43a5910281b700a4066840b00e6009c6d68651041609341308263094e036c5ae80f728ae1aa44ca40db9b5a02fe391924e80e700a42cb8027003a083c15382a3054a167406d85650ad601cc18991cd017e1e340a685dd02a612ac7de85ac82a7009c00e91cd0f1a05342ee848913010536186924e817f00742cb80db0ad600a42b291cd05460c4c20b80730ada083c15282a70b3a4bf49938829092618040a6846f02be02fc172815302cf06dc16c8629022502fe23783e509563ef447180030816150411a8fa5124e314459080bf1b26369c6ce85f91b09057e15282a7029a11bc01480db00e6124c97e801d0b2e15ac2b291cd041e0a8c2ce815f09563ef42a08c3e82bf00a415382a501b615942b5807325fa124c0a6846f003a165c8e68489187d054e3de857c829b00a406d807309264bf400e85970ad615948e682a3041e0a94153859d0a2e119c1eb87a705ca22e4013810b0c52044c16c915103fe16dc6cf410b9dfe0a5c6fb40db854a0a8c15082a7041e00a42cb801d08e2141428b850b07be036c99388290bee042c3bc875e8217057c2b840db805205341ff82a5054e036c2b7802907fe46f41c9818f0f0d036e15382a508e20f5c1ee8029029a18ac06d84af03e903de00e878d1f62259410c85a081b70b94166801d09a206dc16c8113044218a4303826d1f620a740f785790b3d00a62cb801d0282104492b80db0942129401482a705420a8c15280f708e2145c28583dd02163f542ce815302ce2d741aa4167828219f44b2896f02bf25ac3f74153828216b433e896502a625ba085c4a5094210442cb801d0016086ca59810b02a6056e59e878a82a7050479d83730da20d5c38485410efa4b72085c00b0436102c0a0841d003a042c13189ab00920dcc36883570e1215043be82568053036c2528028823b097c00b40db882200740a6801701b60b647f482e881b710440a6802983ea005a013c473004e0b9401480030932120406d811d1ab60eb445c86ab07463f84275414d854e0a94236411d804e0b9401480030932125c0178b348193000c240848d093205c406483ce805300a406dc02f004e11cc0db91510079019e9ae94890e460e42027c01d00cd00a6017802708e600a420a814d02a6090c153804f01b62f344d7818081b700bc1728473026204b408e80c527de036c0ba86050b0d013e2398029082a054c1218027003a048c3038453071e013c9018bfd061a0aaa0a9c14d08e600a401382e5002e054c130815b02622d743a2415b802e0b9400e82890fb2) (ReplayFast.packedGroup 6 0x147c30b801d0f1a3ec43b185a100aa0cbc06e401f808e030c121801f0e4625d200fc047006e04ac099800500c2058400f82b9193606da030c01d008e030c0924047806e04ac0998005003a02ec02380a904363294067878b0f1a2e4c021860b07d20b9401b8133025603ba023c03702664544002851f008200dc0678133017600f4060403f8bfa0efc9ae4037800a00dc01f81c8807b00f40708386807f00dc01f8047000a073a023c037008e00fc0618633006e00140e44047807e0014062803701860184023824280c300dc002801d0a3e10a402bcfb10b41011e927892e806f00fc002801d00d6011c03080c30cf619d4034842f043600dc046805709ba06f4177902680af06040618119025e01ac0028a4b12c6206c08980e700f2015c172862906a20dec1d885bf059205d486a808a811b007401f806b008e018403480c3043600dc217843b0cf604bc002808d1496258c073807900ae024c3ac90d68127044c0908244811b112426e81bd06361f7201bc0c3085e10ec01b812f26c64a042af807714961f744b584dd063501a60348061807e011c01b80cf225602dc002801d16862cb47cd87790de5011e02393c30139011e01f80610126329432e804715d20b9400286830bee0232049c03f00d60184054821b085e0014222867b030203140a38855057613740de87dd204e491c044c093139d01ae0a08b7a80c30184034c017029e00fa030c061007e001406780410fc5018601f80050016030c030816f007e030c0308005276a029c05280ab003a4a04301844925f60fe47fb8689098d018600293b5007e011c57482e50dc602f2023c03f000a011c22583d1008618045bd80cf225602ac05393b5098608b2023c01d007e001402385f700c2083c054865d085e14940a38dd7056e0394034864d022608dc644849308762a6c13489be80d34d8c940863b05521912030c047007e0c7c0344047807e101422284c3103212ac08f8005034a00747ef8061008e1de46b18964808f00fc222801d00d200cc0234061880a111423992790172001400e8ca50152197410d912b11d60e740308979011201ac3a882ef013e1b4418b826f067e171498f409f8a06106c2858406811b3414046828b1a1e0fac736408d9ce20a2c74c408b9dfe0a2c7ad4069800a1f8a01fc005007e0de2026c09118d500fe002804d0c2200fc0cb4059811a31aa026c005268900fe01f8005003a01643b4808b029201340898603000a13fc3b483a1003a3ff43c4940109b61d64517404d80b200fc3018005003a1da4045813f057e0fdc15d83a1013e085c133804d00724bf2026c03f000a0e843b4809f042e01240a4804d096e0b9419d8d05052201a46cd409fa48e1f744c1408b84ea180c1d0803b18d618846618a4b12d60bd43ee9357028a110497e8a751795016601f8603085e01f40058347248d013601f8603000a0e8400e859b01d252943eb8145027e0b7c9a8803b18d629644fe80550a1e146428d83f90c4a132c162403f800a234a017c4ff02c100a621e93ca804f101401582e4803710fc4504005805e009c002801b005200fc00b83ff158900fe0138005003600fc02c808b009a0b940b381f481173d041438f8080b300a409a81f48053006c00280270ca20134014808b00b2133a045c7bd072d00fe00d8005004e189c01f808b1b5a098c06d408b9816005c1ff404d80360014045840b009a098c00b80cd1b590136045840b000a006c026825f1b590136026808b0816001408e83fe809b022c205801b000a009c00e8651158a03ac02892f3019a031c02682610c12157c21c80a7042a25ba045c01b000a009c04580d30ca1022e00d8005026a016609e8b52807f19446058ac480370014013803f002e19f44f680590036027c25b80d504c6302c7f4822122a223a4a4f80d70692022a06bc0e922ba015206ac01b007e027c25b8005002e19f402888468037027c16c801a80cf0e1402a401b803606dc03382e5000a00fc00b811326c618a45ac401b80ce001401f801718161d6400d406780b21124002803f002e27b4026867d003a027c09e813101aa098c7098fe9238630b48a880670f120bec0cf875681ab0b940138b5d0055027e205834700b3001401f8b63002d00fe01f8b63003a00fc026931d1032180c4b2804713da001401380590092085c2058113036e027c17290530c5200ac0a9826c813f00fc02c821708160114024800d001600243018683009a00742248ff7263a20644b28047234e27b427d807301aa04a409e872301ae49e404481b7035e001401480271c320ccc0bb823307a60b2c1b4809f06722c8c4c389d502f6072c404880d06fa0edc42c88bb0a99027e0f7809f0381035e98e801d020d035601f89ed00b2012400e931d020e1012045c1fb1d0e0a146cf40738982454202cc03f0c060162032c1d503ae135202cc25f0441011e02092810892473201fc0050052009c01f804700b23cec2644059804e00a4002803f02d2011e06684cd186d00fe3de8005004e4b9479d83ca800b0014023840b007e197415282a305420a9c1078029004e38640af8059099e133433e8a6f0c324824107867d087a14ec1b989650a661b4413581cd0881016600e805d0a8201942e385cb0c062bbc02c405d8b3611841f0805d0481019632e820f003a29bc30c80650b36)) (q (ReplayFast.packedGroup 6 0x12ec1a481fa80630044133803080871974057818705761f7413c4031802a0014013d2f10eb2004200ac011063e0052011c6710dba18d42134015802a00dc08d81330022003c00280230096009c2ca8b43139e124c0188174804f001400780110046009c04c8818804f01ac002800f002200dc099811b0046012c2fb801d081225940138f9b036e010c33886dd17c628ec2d0404ba08617dc236865b01321a0a021c06b0046003c00885f7004e06dc33883270229009e035800f0022008c8218037026617dc00286af0d06497c32e9151238605b2011c015006e04ac08d8133001e00442fb8005003a0504061867b0876031400b821b0302406c04480230c9e10241b9871503b9008e30d861500c50056008863700220c7c00a8037001e19ec0c080110bee05041b98005004604cc00b808909be14ca00ac005001e00442fb80230086005422492811686124c65f40238066102200ac0370236003c0089043269604cc2fb8005003a3e6c01392930082008c24986dd002a1a0a011d45b01ea008c2154043801e00442fb80050ece1de44b28683041603d2013c01d239900460078037002204cc095802715d2112c1e880430c020a54040851107b22dec297801d0ab64732022c22f0fe900a620282e5005201142fd8d52808b0f9c1f68d508053101403c82e4804f003c01b8011025604cc002814f0003101417280010116009c1f48d55051634aa013cb8b1ea9000620282e500022e241f68b830bf500061f383eb000100460078037000a009c92a92eb0cba00a417292f1002204e4371802b005a0fac022844e8057180421e86828023003c002802724aa4d4c00e817900564bc43bc80d100520b94975828307ce00b40088143056e03b407285e500be2c1a022c28b0522339a016c1511552377a008c005004e00ac01492eb001e001492a9353003a05e4978877901a20b9401b81a906de00441c2829f0106044c1a887bb0c521f6a015c005004e1ef49784029808a13040138005005205e4007925526a60074978877901a2011425b8275095630540b08571037a197401686011796130c01b802b1a6a079429e8185142a164c0254045805200140139255028600ee15b8160805b12dc2618682805700a4002802724aa0074007935302f24bc43bc80d1006e19dc33e86010216101493c8bcb024e45cc1b74029800a009c00e800f25e21de401b8139010a023c8a8925526a605e40688011a4aa0dbc1c08010804f003c3018027009a009c00780050052227c01584b709864bf2015c00f004e180c028876c805300ac0138033001e180c00283a1006e00743bc80290cf6130c02884050286491c11091b9089200ec72d852f0ae202c46364029801e1df40158027000a016425b92fd140e00a404a809b168a179c49880451292228c0164029801e001425b92fd151200cc00e86030d063fdc1fc83a1006e012401491271cb613b42e788bc80b3003c3bc802b004e00cc3018005006e007402884050286491c1108449007601fc1ed403b83aa0d140fd402b804e003c3018005074200dc00e859503da130429a945b00a21de43be9247044202442d284051002050c812802b037e0dcc05682f904d20702015d247047a46e2013c00f000a0b94013805900c200ec262867b0a523fbc015809a8077018402c800f000a454425d92fd0076026a030c059006e04e48a8405980b2009c0078005006e07ec44f913d00aa057202cc02705ca003c30180050a2a01643f680690cc60fac030402785ca003c002803700e61ef401381390dc606dc31481130f5200ec1a782fa80770b947f792fd00e9009e03987bd001e180c00283a1006e00740468a8914ae024c013803b18d601dc03381f900ca3fdc3dd868280cb074c0324067800a1ef403381f8804f01cc0468093000a2a24007877905ca00dc00e8143140e0fb401380491fde06fc0ea87bd03f5024e172800f0c06001428a80590fda01d2015c02b07ce0252046c7bb001e4bf43de808c80e71ef403940799eb601e46aa407380e6023601b800f00ce07ec1a78349256d01ce00e8037001e00141d08779013601cc1728fef25fa1b8c0a182b701d207ec04682090225023657c829105c6170a03cc3e91ea901ce32e86030c4200ec02c88f5089207ec1c2805500e613d413c40738372011a034c66f1ecd01866ac829119ed011e301865d25fa02d436680ca803f11f431b8964801f001400f8163001d00661fb8fe6801f003c002801f126636bc1958037003a1e3410d800b008e040c00c82e500c204042fe89650c720882030c3e707d6096c09c81168033001400f8933003a1e3410d800b0eca1d9c7d88daf065600f400c85a0807b17f432282208033001401b801f126641c400e878d0ec6086c29d832b1b5e003c023856105820f644b2821900e60b0428c8daf01c2109400c84c3036e197c8be80ff03d5006649980af0032002c195825b028600f404781b703f61bd415e8a6c808f00748dc823d224d003e002801f126636bc01b801d001e1e347d8856b0ec638b43ec83352306015425d87ed09da07ea007c005126636bc19580470cce13a4007939b18f20562007c037000a10c4091800f224e3fa40ac871d147602442d886452049011e0028daf003a115c8c18122803f001400f851f008e0c442144047806e04cc0238005003e) (q (ReplayFast.packedGroup 6 0x496c45c4001800a003c0038015001a0334222844b0eb2000200ac0150ed2003c0068005003a240428f89d30036199c25e85708037001c00780050a3e02a400a801d1f621da4004800d0036147c1a9816103760e0415b83e08037147c23e86a7070612f41b04015800e003c0068005002a406c00b80cc802b01c42d04007801e002400680051b5e495432e80070d0617dc300800128aa00140078daf24aa197400480070d0617dc3008001002a16cc0174007800a003c6d7925526a605e400e800701a21de418e4007800a003c6d78007086605e40068c770146005400cc5b311a50056007800525e1001e002800f1b5e49540038437000245443ac8022800f00140078daf0cfa49540068003021e02bc80c82bf07ee0aec141865d26a605e41d0800918ee22e405182d3096200ac2d88006801f009400a800f00120034001800511720b4c01489330ef2006c00f8019021200ac0ab803103b2121c1b184ee8033006c0078015000a00a44998a57004a00642198c77032e16842d9834905f5007e00d800f002a001401489330ef2006452b800d0006009400488b905a61044a598c770b4200c42508349003d00c608481d50055006e0148005002a003c006801a800f22e40018499090e0b949f1805b074a0e3426c874319c20dac0034029801e1ef4014402b9a2a108c0868d968053006400a820b00120034002801d02b200a4015878d01c61d9c71687d90a2a060c29f86090fda0fd453794c6805700a42cd800d0006009400488b905a6006400a800f000a00743bc802b0212214402e843303ae15c45bc8865182100ae00787790c0600a42cd8009004a22e400c8015001a000c00280af085e03e40dd85b500560bec1a4834f043d00ae3088441084500a60048025002a001400c8159001a000c45c82d3083a082c00e8541027e184468a8c571b2e0de474f80af056e04342118675085e39e4015843310c63a542998e9110e6244c1b98e431d3218e44db40258f52003a00fc201032d006600f80190012180c341865b234e00340148025099a03e4526402580320054002800925fa007c012800e8053006400a800500124bf4007800d03fa00962d98196803f006400a800500124bf45448a57003a180c3418ff7001e0034001810904fe075400dc7bd03f9006600a8009001a000c0028933022e006415f801b003e096c08681111bca379c35988b8803f0054002800f003e16cc1bc401f8036007400a800512660064057821b0f1a003c004800d08fa1c8c8939454803700540028019001200340aa821d01f20de40068540803300540078009001a000c002810910a216cc00c85fd0c12515200cc015001a0014004800f0006042442885b3043a00642b68a4d0d56006a00cc015001a000c00281090012003c42885b3043a165c2128933003a006c3b186ab003215c200dc015001a000c00281090012003c42885b309a2082c00e801f28aa449c1a48200802b00340668041001e00240068003000a0054012844900361de422280c723be00d405380fd00660c94172817509321eb445c401b804a112400a800f001a001400e8bd700361ddc5e7401b80120034001801d0f1a1d8c00d82d31171006e00e878d000a00540b2802500520b94825801b078a246c18781aa803701041058609003608544b24029802a00141088009001a000c1f2806d00521fb421f851501e612643c84029803a1e343b28767002a0014108820b078a0fac48e897126b90096105928124064afc4ba85c701ed00560068e38801f00340078e39001e00240068003000a007400a92fd0f16009410d4015801e008c0c6800f0046007400a8fe91c6e180c306807c804700240068003000a00740ac87b50f1202bc10d4015841608641018235001e003400180050f6a02bc1ac8022801f001444f800f26c6010450e820b001a001410c83fd019a1114225867504060fcc2e982e5007a1012007c00507f90026007800d0052033471c8029001e0014004801d042200545574029801200140388038802b001419587650ece00fc48e856b0326235c13e82e4801f002400289331b5e0cac00e87bb0f161e1c3b2821b0c0e117c00582210c6a1062004c00d0006001433d800901ea1b74371801124aa00ec08740098072002433d800d0006001400787790f821b8c00a8109005201247f791b91fd214bc28a85a50402010c0cb402980061014014829108ca041200ac67b00230034066400f8cf6003406680110012082c00e800f002a2942012c0af0f69008e002801d0436011200ac00d0006001400e889f0f6a08bc057821b0fe90046105801d001e294400486770cf6003400180051fd2004420284ad07b20fe4312889f056e1ed2008c6770442002c17287230021002610586710cee00340018005003a1b7436f84a300464d8c11081090012002c0078a510c7e0b94008830d113e0aec03e81ad06261a6407d4011801a000c002801d0f12086c089806f140d003e2e9871d17c50036008800f001a1b7c00e9153013a003600a800f002217dc0028031001a49541108fe9136e009404a889f0efa2d144a485f10e26229441f83b30bd20ed2013c0d10ef24bc2006c015000a009c00780110bee19743418031000a00541d08037003a4d44110907f00fa0024005800d0cd2015402581270576013c228404b8286) (ReplayFast.packedGroup 5 0xa600140068003000e00240078005000600246d7800b1fd21824000839b0a2a31ea007c7bd01c5002e0018005001224cc6d7800107360cac006801d001638b422b91e30f1a3f9c927860709ea088403d81f706f1002e0028003001236bc000800b07361afc112400b8006001400489331b5e0004006801d0c0e1e3410d800b190a1454433400b80060014004801d1b5e181c3c68763000e002c10c800f0fb61f0404e400f801a000c00280091b5e0b0c114400b8006007402b400980020014001839b001a224400387bd003a000c49b87bb000a000400680090f1a3ec42f6800b067a03740c1851d1315002e00387bd0f76007400180090f1a17b4006800504020722004c001000a000c1cd80be800f0014001801d0f161da4003875507f9001e00180050bd5000e000800500060024007865d04f2002c00392f1167e1882003c011001e002432e82790166002c7f38007000a000c1d08001001a00743bc80150c42180c11085e30892004c286814b0cf60364223401582f22622009c0b30016188411082510892011a008c7bd001a0004004800f0cba09e4008800b002600140018653002a025c86984b30b99005600e800d00020024007865d04f200440d485b8802314d429c8866801f000c00292550c062984000400980023024007800922a1003e0048003000a0a0c0078011002a001c975817926a61da492a8357200600b41f382e50002003429d84010a32147482d4015801a209427280f9010d003e002800300120a0c92a801d04ea4d4c0bc8769001a19ec007801106ae0e044a982f2801f434c06482e48013000c00280210006001492a801d001a002400784cd00220e0407c805c8023000c002800d0145003e3b4801d0006001492a865d00121a0c2ff80190f1100260018005003a05e43b4800d086631dc05187bd07261e22003c00500060e84000800d003a17dc9a8817926a6495432e80070dbe1a0c219800904ea028463b80a30002003400284a103424c4486a82c907620972004c001000600149a8925526a605e400e8026800f001400093510132000c002800126a209cc003876900060014000935124aa19742fb8683050600749a98179001a1e248a880a3038e0d5ca5988d30b6a088c100400780060014000935126a605e400e820525e1000e000800d28ca000400880b7002d000600087bd000e003c002801d00061e2c28f80a90435000e0078005003a0c740008007001a00740668445087628e42dd84f728e614041704001800e003c004800d0006001400e80010de61d540f38c83041e1da43c485ff019a246421d8c770a82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32195 : (runProg 6 (evenMask 217) (s32195,get4 s32195 0) p32195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h64 h78 h87 h92 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u30 (R u22 (R u14 Z1527 14) 22) 30)
  have u32 := (R u30 (R u22 (R u14 Z1533 14) 22) 30)
  have u26 := (R u30 (R u22 (R u14 Z1536 14) 22) 30)
  have u62 := (R u30 (R u22 (R u14 Z1539 14) 22) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32195 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z829 u78 78),(R Z4927 u32 32),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1884,Z6032,Z1884,Z1884⟩,⟨(R u113 Z2554 113),Z7027,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z5248 u32 32),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z2056,Z6340,Z2056,Z2056⟩,⟨(R Z2782 u86 86),(R (R Z7319 u16 16) u64 64),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z356,Z4232,Z356,Z356⟩,⟨Z1305,(R (R Z5603 u26 26) u29 29),Z1305,Z1305⟩,⟨(R u107 Z2226 107),Z6736,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z7475,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4636,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1612 87),(R Z5742 u29 29),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),Z6896,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3198,Z7833,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z932 u86 86),(R Z4985 u26 26),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1955,(R Z6098 u64 64),Z1955,Z1955⟩,⟨(R u113 Z2616 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1175 87),(R (R Z5275 u32 32) u62 62),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2077,Z6432,Z2077,Z2077⟩,⟨(R u87 Z2823 87),(R (R Z7342 u16 16) u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z384,(R (R Z4430 u26 26) u32 32),Z384,Z384⟩,⟨(R u92 Z1387 92),(R Z5626 u26 26),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2243 43),Z6779,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2984 124),Z7557,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4771 u26 26),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1671,(R Z5763 u32 32),Z1671,Z1671⟩,⟨(R Z2457 u16 16),(R Z6927 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,(R Z5014 u32 32),Z999,Z999⟩,⟨Z1983,Z6186,Z1983,Z1983⟩,⟨(R u124 Z2668 124),(R Z7175 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z3988,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u87 Z1195 87),(R Z5347 u26 26),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2093,Z6608,Z2093,Z2093⟩,⟨Z2856,(R Z7393 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z401,Z4499,Z401,Z401⟩,⟨(R u92 Z1451 92),(R (R Z5653 u29 29) u32 32),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2299 45),Z6806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),Z7618,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4836 u26 26) u62 62),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1774,(R Z5785 u32 32),Z1774,Z1774⟩,⟨(R u49 Z2496 49),Z6947,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,Z5196,Z1027,Z1027⟩,⟨Z2020,(R Z6274 u16 16),Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R Z7282 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z330,(R Z4084 u32 32),Z330,Z330⟩,⟨(R u87 Z1237 87),Z5385,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2169,Z6713,Z2169,Z2169⟩,⟨Z2879,(R Z7422 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z488,(R Z4564 u32 32),Z488,Z488⟩,⟨(R Z1515 u94 94),Z5698,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2320 109),Z6858,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,(R Z7677 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z775,(R (R Z4866 u32 32) u62 62),Z775,Z775⟩,⟨(R u107 Z1830 107),(R Z5841 u62 62),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2520 113),Z6976,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4942 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1888,Z6042,Z1888,Z1888⟩,⟨(R u113 Z2558 113),Z7031,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z182,Z3800,Z182,Z182⟩,⟨(R u22 Z1105 22),(R Z5261 u29 29),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2060,Z6356,Z2060,Z2060⟩,⟨(R Z2786 u86 86),(R Z7327 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z363,(R Z4248 u62 62),Z363,Z363⟩,⟨(R u92 Z1337 92),(R (R Z5608 u26 26) u32 32),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2230 107),(R Z6748 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,(R Z7482 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),Z4680,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1616 87),(R (R Z5748 u29 29) u62 62),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2361 109),Z6905,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3207 u94 94),Z7838,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z962 u23 23),(R Z4990 u26 26),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1965,(R Z6108 u16 16),Z1965,Z1965⟩,⟨Z2647,Z7078,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1179 87),Z5286,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2081,Z6440,Z2081,Z2081⟩,⟨(R u87 Z2832 87),(R Z7373 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z389,(R Z4444 u26 26),Z389,Z389⟩,⟨(R u92 Z1395 92),(R Z5633 u26 26),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2249 43),Z6787,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2988 124),Z7571,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4789 u32 32),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5769 u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2474,(R (R Z6931 u16 16) u64 64),Z2474,Z2474⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R (R Z5019 u32 32) u62 62),Z1008,Z1008⟩,⟨Z1987,(R Z6234 u16 16),Z1987,Z1987⟩,⟨(R u124 Z2672 124),(R Z7185 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4010 u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1199 87),Z5359,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2097,(R Z6628 u64 64),Z2097,Z2097⟩,⟨(R Z2866 u64 64),Z7399,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z405,(R (R Z4516 u29 29) u32 32),Z405,Z405⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5661 u29 29) u62 62),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2307 45),Z6814,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3083 124),(R Z7626 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4849 u29 29) u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1778,Z5791,Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z6959,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨Z152,Z3716,Z152,Z152⟩,⟨Z1031,Z5202,Z1031,Z1031⟩,⟨Z2043,(R Z6284 u16 16),Z2043,Z2043⟩,⟨Z2731,(R Z7294 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z334 87),Z4104,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1254,Z5403,Z1254,Z1254⟩,⟨Z2202,Z6717,Z2202,Z2202⟩,⟨Z2883,Z7429,Z2883,Z2883⟩⟩,⟨⟨Z501,(R Z4572 u32 32),Z501,Z501⟩,⟨Z1572,(R (R Z5710 u29 29) u32 32),Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z6870,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3141 109),Z7682,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z810,Z4870,Z810,Z810⟩,⟨Z1850,(R Z5966 u16 16),Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z6980,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4946,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z6054,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2579 49),Z7050,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,Z3826,Z186,Z186⟩,⟨(R u30 (R u22 Z1109 22) 30),(R (R Z5266 u29 29) u62 62),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z2064,Z6402,Z2064,Z2064⟩,⟨Z2815,(R Z7332 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z372,(R Z4276 u32 32),Z372,Z372⟩,⟨(R u92 Z1348 92),(R (R Z5612 u26 26) u32 32),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2235 107),(R Z6765 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7487 u64 64),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z565,Z4708,Z565,Z565⟩,⟨(R u92 Z1657 92),(R Z5754 u32 32),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6916 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3211,(R Z7845 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z981 87),Z4998,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1970,Z6122,Z1970,Z1970⟩,⟨(R u124 Z2659 124),(R Z7117 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1183 87),(R Z5301 u62 62),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2085,Z6466,Z2085,Z2085⟩,⟨Z2841,(R (R Z7382 u16 16) u64 64),Z2841,Z2841⟩⟩,⟨⟨Z393,(R Z4468 u26 26),Z393,Z393⟩,⟨(R u92 Z1442 92),(R (R Z5641 u26 26) u62 62),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6792 u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2992,Z7575,Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4827 u26 26) u29 29),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1754,(R Z5774 u32 32),Z1754,Z1754⟩,⟨Z2480,Z6938,Z2480,Z2480⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1018,(R Z5034 u62 62),Z1018,Z1018⟩,⟨Z1991,(R Z6242 u16 16),Z1991,Z1991⟩,⟨Z2681,(R Z7201 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4036,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u22 Z1214 22),(R Z5374 u32 32),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2101,Z6660,Z2101,Z2101⟩,⟨Z2870,Z7408,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z437 65),(R Z4536 u29 29),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1460 92),(R Z5667 u32 32),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u45 Z2311 45),Z6822,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7663,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z750,(R (R Z4857 u29 29) u62 62),Z750,Z750⟩,⟨Z1782,Z5798,Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6966,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩⟩,⟨⟨⟨Z161,Z3735,Z161,Z161⟩,⟨Z1042,(R (R Z5236 u26 26) u29 29),Z1042,Z1042⟩,⟨Z2048,Z6300,Z2048,Z2048⟩,⟨Z2762,(R Z7302 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z341,Z4192,Z341,Z341⟩,⟨Z1281,(R (R Z5588 u26 26) u32 32),Z1281,Z1281⟩,⟨Z2206,Z6725,Z2206,Z2206⟩,⟨Z2887,(R Z7433 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R Z508 u78 78),(R Z4588 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1602,(R (R (R Z5715 u29 29) u32 32) u62 62),Z1602,Z1602⟩,⟨(R u109 Z2328 109),Z6874,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3150 109),Z7797,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z821,Z4878,Z821,Z821⟩,⟨Z1859,Z5978,Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z7017,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,(R (R Z4980 u26 26) u29 29),Z924,Z924⟩,⟨(R u109 Z1931 109),Z6080,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),(R Z7062 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,⟨(R u30 (R u22 Z1113 22) 30),(R Z5270 u32 32),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2068,Z6422,Z2068,Z2068⟩,⟨Z2819,(R Z7338 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z380,Z4300,Z380,Z380⟩,⟨Z1360,(R Z5618 u26 26),Z1360,Z1360⟩,⟨(R u107 Z2239 107),(R Z6774 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2976 124),Z7507,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4740 u29 29),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1661,(R (R Z5759 u32 32) u62 62),Z1661,Z1661⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6921 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z992,(R (R Z5010 u29 29) u62 62),Z992,Z992⟩,⟨Z1976,Z6160,Z1976,Z1976⟩,⟨(R u124 Z2663 124),(R Z7162 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R u87 Z1187 87),(R Z5340 u26 26),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2089,Z6480,Z2089,Z2089⟩,⟨Z2847,(R (R Z7387 u16 16) u64 64),Z2847,Z2847⟩⟩,⟨⟨Z397,Z4484,Z397,Z397⟩,⟨(R u92 Z1447 92),(R Z5646 u26 26),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2275 107),Z6801,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7611 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4831 u26 26),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1769,(R Z5779 u32 32),Z1769,Z1769⟩,⟨Z2484,Z6942,Z2484,Z2484⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1023 92),Z5046,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1995,(R Z6264 u16 16),Z1995,Z1995⟩,⟨(R u113 Z2712 113),(R Z7237 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z309,(R Z4072 u26 26),Z309,Z309⟩,⟨(R u87 Z1233 87),(R Z5378 u32 32),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6694,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2875,Z7417,Z2875,Z2875⟩⟩,⟨⟨Z455,(R Z4552 u29 29),Z455,Z455⟩,⟨Z1509,Z5683,Z1509,Z1509⟩,⟨(R u109 Z2315 109),(R Z6828 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7672 u64 64),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z758,(R Z4861 u32 32),Z758,Z758⟩,⟨(R u107 Z1818 107),Z5819,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R Z6970 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩⟩,⟨⟨⟨Z174,Z3760,Z174,Z174⟩,⟨(R Z1093 u86 86),(R Z5241 u26 26),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2052,Z6328,Z2052,Z2052⟩,⟨Z2772,(R Z7308 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z346 87),(R Z4212 u29 29),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1290,(R Z5594 u26 26),Z1290,Z1290⟩,⟨(R u43 Z2222 43),(R Z6732 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2891,Z7469,Z2891,Z2891⟩⟩,⟨⟨Z512,Z4608,Z512,Z512⟩,⟨Z1608,(R Z5734 u29 29),Z1608,Z1608⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6886,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3186,Z7819,Z3186,Z3186⟩⟩,⟨⟨(R Z825 u78 78),Z4885,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1870,Z6006,Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z7023,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4931,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1885,Z6034,Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z7028,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z179,Z3769,Z179,Z179⟩,⟨(R u22 Z1101 22),Z5254,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2057,(R Z6346 u64 64),Z2057,Z2057⟩,⟨(R Z2783 u86 86),(R Z7320 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z357,Z4236,Z357,Z357⟩,⟨Z1306,(R (R Z5604 u26 26) u29 29),Z1306,Z1306⟩,⟨(R u107 Z2227 107),Z6742,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R Z7478 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4644 u62 62),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1613 87),(R Z5743 u29 29),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2357 109),(R Z6900 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3201,Z7834,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,(R Z4986 u26 26),Z933,Z933⟩,⟨Z1956,(R Z6100 u64 64),Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z7068,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1176 87),(R Z5276 u32 32),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2078,Z6434,Z2078,Z2078⟩,⟨(R u87 Z2828 87),(R Z7349 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z385,(R (R Z4432 u26 26) u32 32),Z385,Z385⟩,⟨(R u92 Z1388 92),(R Z5628 u26 26),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2244 43),Z6780,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2985 124),Z7558,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z602,(R Z4773 u29 29),Z602,Z602⟩,⟨(R Z1675 u94 94),(R Z5764 u32 32),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6928 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,(R Z5015 u32 32),Z1001,Z1001⟩,⟨Z1984,Z6218,Z1984,Z1984⟩,⟨(R u124 Z2669 124),(R Z7176 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z277,(R Z4000 u26 26),Z277,Z277⟩,⟨(R u87 Z1196 87),(R (R Z5350 u26 26) u62 62),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2094,Z6612,Z2094,Z2094⟩,⟨Z2859,(R (R Z7394 u16 16) u64 64),Z2859,Z2859⟩⟩,⟨⟨Z402,(R Z4508 u62 62),Z402,Z402⟩,⟨(R u124 (R u92 Z1452 92) 124),(R Z5656 u29 29),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2300 45),Z6811,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3041 107),Z7619,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4837 u26 26),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1775,(R (R Z5788 u32 32) u62 62),Z1775,Z1775⟩,⟨(R u49 Z2503 49),Z6954,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3305⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z1028,(R Z5198 u32 32),Z1028,Z1028⟩,⟨Z2021,(R Z6278 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R Z7289 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z331,Z4088,Z331,Z331⟩,⟨Z1246,Z5391,Z1246,Z1246⟩,⟨Z2175,Z6714,Z2175,Z2175⟩,⟨Z2880,Z7426,Z2880,Z2880⟩⟩,⟨⟨Z489,(R Z4566 u32 32),Z489,Z489⟩,⟨(R Z1516 u94 94),(R Z5703 u62 62),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2321 109),Z6863,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3134 109),Z7678,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z776,(R Z4867 u32 32),Z776,Z776⟩,⟨Z1833,Z5843,Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6977,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4943,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1889,Z6044,Z1889,Z1889⟩,⟨Z2574,Z7032,Z2574,Z2574⟩⟩,⟨⟨Z183,Z3813,Z183,Z183⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z5262 u29 29),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z2061,Z6372,Z2061,Z2061⟩,⟨Z2787,(R Z7328 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z365,Z4252,Z365,Z365⟩,⟨Z1341,(R (R Z5609 u26 26) u32 32),Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z6758,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,Z7483,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),(R Z4688 u62 62),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1618 87),(R Z5749 u29 29),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2363 109),Z6911,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u94 94),(R Z7839 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z967 87),(R Z4991 u29 29),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1966,Z6112,Z1966,Z1966⟩,⟨(R Z2650 u60 60),(R Z7081 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1180 87),(R Z5290 u62 62),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2082,Z6442,Z2082,Z2082⟩,⟨(R u87 Z2833 87),(R Z7378 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z390,(R Z4448 u26 26),Z390,Z390⟩,⟨Z1412,(R (R Z5636 u26 26) u62 62),Z1412,Z1412⟩,⟨(R u43 Z2251 43),Z6788,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2989,Z7572,Z2989,Z2989⟩⟩,⟨⟨Z609,Z4792,Z609,Z609⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5770 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2476,Z6932,Z2476,Z2476⟩,Z3292⟩⟩,⟨⟨⟨Z87,Z3660,Z87,Z87⟩,⟨(R Z1015 u28 28),(R Z5020 u32 32),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1988,(R Z6236 u16 16),Z1988,Z1988⟩,⟨Z2673,(R Z7186 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R Z296 u86 86),(R Z4012 u32 32),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1200 87),(R (R Z5363 u29 29) u32 32),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2098,Z6638,Z2098,Z2098⟩,⟨Z2867,Z7405,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z414 1),(R Z4520 u29 29),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 (R u92 Z1457 92) 124),(R Z5663 u32 32),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u45 Z2308 45),Z6815,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7627,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4850 u29 29),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1779,Z5792,Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z6963,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z158,Z3719,Z158,Z158⟩,⟨(R u92 Z1032 92),Z5203,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2044,(R (R Z6292 u16 16) u64 64),Z2044,Z2044⟩,⟨Z2734,(R Z7295 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z335,Z4108,Z335,Z335⟩,⟨(R (R Z1275 u26 26) u29 29),Z5404,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2203,Z6718,Z2203,Z2203⟩,⟨Z2884,Z7430,Z2884,Z2884⟩⟩,⟨⟨Z505,(R Z4576 u32 32),Z505,Z505⟩,⟨Z1591,(R (R Z5711 u29 29) u32 32),Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z6871,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3143 109),Z7683,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z811,Z4871,Z811,Z811⟩,⟨Z1853,(R Z5968 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R Z6981 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z4947,Z883,Z883⟩,⟨(R u109 Z1924 109),Z6056,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),(R Z7052 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z187,Z3827,Z187,Z187⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z5267 u29 29),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z2065,Z6404,Z2065,Z2065⟩,⟨Z2816,(R Z7335 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z375 u16 16),Z4280,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1349 92),(R (R Z5613 u26 26) u32 32),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2236 107),(R Z6766 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z2972 u26 26) u60 60) u62 62),Z7496,(R (R (R Z2972 u26 26) u60 60) u62 62),(R (R (R Z2972 u26 26) u60 60) u62 62)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4716 u62 62),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1658 92),(R Z5755 u32 32),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7847 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R (R Z5002 u29 29) u32 32),Z986,Z986⟩,⟨Z1972,Z6140,Z1972,Z1972⟩,⟨Z2660,(R Z7157 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1184 87),Z5302,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2086,Z6470,Z2086,Z2086⟩,⟨Z2843,(R Z7383 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z394,(R Z4472 u29 29),Z394,Z394⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5642 u26 26),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u107 Z2272 107),Z6793,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2997,Z7576,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4828 u26 26) u32 32),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1755,(R Z5775 u32 32),Z1755,Z1755⟩,⟨Z2481,Z6939,Z2481,Z2481⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,Z5036,Z1019,Z1019⟩,⟨Z1992,(R Z6244 u16 16),Z1992,Z1992⟩,⟨(R u49 Z2682 49),Z7215,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,(R Z4044 u62 62),Z300,Z300⟩,⟨(R u22 Z1217 22),(R Z5375 u32 32),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6664,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2871,(R Z7410 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),(R Z4540 u29 29),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,(R Z5668 u32 32),Z1503,Z1503⟩,⟨(R u45 Z2312 45),Z6823,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7667,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z751,(R Z4858 u29 29),Z751,Z751⟩,⟨Z1784,Z5802,Z1784,Z1784⟩,⟨(R u113 Z2512 113),Z6967,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩⟩,⟨⟨⟨Z164,Z3756,Z164,Z164⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5237 u26 26) u32 32),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2049,Z6302,Z2049,Z2049⟩,⟨Z2763,(R Z7303 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z342 87),(R Z4204 u26 26),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1284,(R Z5590 u26 26),Z1284,Z1284⟩,⟨(R u43 Z2212 43),Z6726,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2888,Z7464,Z2888,Z2888⟩⟩,⟨⟨Z509,Z4592,Z509,Z509⟩,⟨(R u87 Z1603 87),(R (R Z5716 u29 29) u32 32),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2329,Z6875,Z2329,Z2329⟩,⟨(R u109 Z3151 109),Z7798,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z822,Z4879,Z822,Z822⟩,⟨Z1862,Z5982,Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z7018,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3503,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z929,(R (R Z4981 u26 26) u32 32),Z929,Z929⟩,⟨Z1939,Z6084,Z1939,Z1939⟩,⟨(R u113 Z2605 113),(R Z7063 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z191,Z3831,Z191,Z191⟩,⟨(R u22 Z1114 22),(R Z5271 u32 32),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2069,Z6426,Z2069,Z2069⟩,⟨(R u87 Z2820 87),(R Z7339 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z381,(R Z4424 u26 26),Z381,Z381⟩,⟨Z1371,(R Z5619 u26 26),Z1371,Z1371⟩,⟨(R u107 Z2240 107),(R Z6775 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2978,(R Z7511 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4741 u32 32),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1668 92),(R Z5760 u32 32),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6924 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,(R Z5011 u29 29),Z993,Z993⟩,⟨Z1979,(R Z6168 u64 64),Z1979,Z1979⟩,⟨Z2664,(R Z7169 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z3886,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R u87 Z1188 87),(R (R Z5341 u26 26) u29 29),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2090,Z6486,Z2090,Z2090⟩,⟨Z2850,(R Z7388 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z398,Z4492,Z398,Z398⟩,⟨(R u124 (R u92 Z1448 92) 124),(R (R Z5648 u26 26) u62 62),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6802,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7612,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4832 u26 26),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1770,(R (R Z5781 u32 32) u62 62),Z1770,Z1770⟩,⟨Z2485,Z6943,Z2485,Z2485⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3688,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1024 92),(R Z5052 u62 62),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2006,(R Z6266 u16 16),Z2006,Z2006⟩,⟨(R u113 Z2713 113),Z7275,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4076,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1234 87),(R (R Z5380 u32 32) u62 62),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6700 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,Z7418,Z2876,Z2876⟩⟩,⟨⟨Z459,(R Z4554 u32 32),Z459,Z459⟩,⟨Z1510,Z5689,Z1510,Z1510⟩,⟨(R u109 Z2316 109),Z6833,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7673,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z772,(R Z4862 u32 32),Z772,Z772⟩,⟨(R u107 Z1819 107),Z5828,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),Z6971,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3327⟩⟩,⟨⟨⟨Z175,Z3761,Z175,Z175⟩,⟨(R u22 Z1096 22),(R Z5242 u26 26),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2053,Z6332,Z2053,Z2053⟩,⟨Z2774,(R Z7314 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z348,(R Z4216 u32 32),Z348,Z348⟩,⟨Z1301,(R (R Z5596 u26 26) u62 62),Z1301,Z1301⟩,⟨(R u43 Z2223 43),Z6733,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2892,Z7470,Z2892,Z2892⟩⟩,⟨⟨(R u43 Z519 43),(R Z4616 u62 62),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1609 87),(R Z5737 u29 29),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2334 45),Z6888,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3189,(R Z7822 u64 64),Z3189,Z3189⟩⟩,⟨⟨(R Z826 u78 78),Z4894,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1875,Z6008,Z1875,Z1875⟩,⟨(R u113 Z2551 113),Z7024,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3462,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4939 u26 26),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1886,(R Z6038 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2556 113),Z7029,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z180,Z3794,Z180,Z180⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z5256 u62 62),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z2058,(R Z6348 u64 64),Z2058,Z2058⟩,⟨(R Z2784 u86 86),(R Z7325 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z359,Z4240,Z359,Z359⟩,⟨(R u92 Z1335 92),(R (R (R Z5606 u26 26) u29 29) u62 62),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2228 107),Z6743,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),Z7479,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4648,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1614,(R (R Z5745 u29 29) u62 62),Z1614,Z1614⟩,⟨(R u109 Z2358 109),(R Z6901 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3205,(R Z7836 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z35,Z35⟩,⟨(R Z934 u86 86),(R Z4987 u26 26),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1962,(R Z6105 u16 16),Z1962,Z1962⟩,⟨Z2626,Z7069,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1177 87),Z5279,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2079,Z6436,Z2079,Z2079⟩,⟨(R u87 Z2829 87),(R Z7371 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z387,(R Z4436 u26 26),Z387,Z387⟩,⟨(R u92 Z1389 92),(R Z5631 u26 26),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2246 43),Z6781,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2986 124),(R Z7563 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4774 u32 32),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5766 u32 32) u62 62),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6929 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R Z5016 u32 32),Z1002,Z1002⟩,⟨Z1985,Z6226,Z1985,Z1985⟩,⟨Z2670,(R Z7182 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z286,Z4004,Z286,Z286⟩,⟨(R u87 Z1197 87),(R Z5351 u26 26),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2095,Z6616,Z2095,Z2095⟩,⟨(R Z2864 u64 64),(R (R Z7396 u16 16) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z403,Z4512,Z403,Z403⟩,⟨(R u92 Z1453 92),(R Z5658 u29 29),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2301 45),Z6812,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),(R Z7622 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4839 u32 32),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1776,Z5789,Z1776,Z1776⟩,⟨(R u49 Z2505 49),Z6955,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3306⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨(R u92 Z1029 92),Z5199,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2022,(R Z6280 u16 16),Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R Z7291 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4092,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1247,Z5392,Z1247,Z1247⟩,⟨Z2177,(R Z6715 u16 16),Z2177,Z2177⟩,⟨Z2881,Z7427,Z2881,Z2881⟩⟩,⟨⟨Z495,(R Z4568 u32 32),Z495,Z495⟩,⟨(R Z1517 u94 94),(R (R Z5708 u29 29) u32 32),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2322 109),Z6865,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3137 109),Z7679,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z808,Z4868,Z808,Z808⟩,⟨Z1837,(R Z5858 u62 62),Z1837,Z1837⟩,⟨Z2522,Z6978,Z2522,Z2522⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4944,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1890,Z6050,Z1890,Z1890⟩,⟨Z2575,(R Z7033 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z184,Z3823,Z184,Z184⟩,⟨(R u22 Z1107 22),(R Z5263 u29 29),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2062,Z6384,Z2062,Z2062⟩,⟨Z2795,(R Z7330 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z366,(R Z4272 u29 29),Z366,Z366⟩,⟨Z1342,(R (R Z5610 u26 26) u32 32),Z1342,Z1342⟩,⟨(R u107 Z2233 107),(R Z6763 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z2968 u26 26) u60 60) u62 62),Z7484,(R (R (R Z2968 u26 26) u60 60) u62 62),(R (R (R Z2968 u26 26) u60 60) u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4692,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1621,(R (R Z5752 u29 29) u62 62),Z1621,Z1621⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6912,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3209 u94 94),(R Z7841 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z968 87),(R Z4992 u32 32),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1967,Z6118,Z1967,Z1967⟩,⟨Z2651,Z7103,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z231 65),Z3868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1181 87),Z5292,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2083,(R Z6446 u64 64),Z2083,Z2083⟩,⟨Z2834,(R Z7379 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z391,(R Z4452 u26 26),Z391,Z391⟩,⟨(R u92 Z1440 92),(R Z5638 u26 26),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2269 107),Z6789,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2990,Z7573,Z2990,Z2990⟩⟩,⟨⟨Z613,Z4793,Z613,Z613⟩,⟨Z1731,(R (R Z5772 u32 32) u62 62),Z1731,Z1731⟩,⟨Z2477,Z6933,Z2477,Z2477⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,Z5023,Z1016,Z1016⟩,⟨Z1989,(R Z6238 u16 16),Z1989,Z1989⟩,⟨(R u124 Z2674 124),(R (R Z7187 u16 16) u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4016,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1201,(R Z5364 u29 29),Z1201,Z1201⟩,⟨Z2099,Z6646,Z2099,Z2099⟩,⟨Z2868,Z7406,Z2868,Z2868⟩⟩,⟨⟨Z429,(R Z4524 u29 29),Z429,Z429⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z5665 u32 32),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2309 45),(R Z6817 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7628,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4852 u29 29),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1780,(R Z5794 u62 62),Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z6964,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3310⟩⟩,⟨⟨⟨Z159,Z3721,Z159,Z159⟩,⟨(R u92 Z1033 92),(R Z5206 u62 62),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2046,Z6296,Z2046,Z2046⟩,⟨(R u22 Z2750 22),(R Z7300 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4116 u62 62),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z5406 u62 62),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2204,Z6719,Z2204,Z2204⟩,⟨Z2885,Z7431,Z2885,Z2885⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4582 u32 32) u62 62),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1600 87),(R (R Z5712 u29 29) u32 32),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2326 109),Z6872,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3145 109),(R Z7684 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z812,Z4872,Z812,Z812⟩,⟨Z1856,Z5972,Z1856,Z1856⟩,⟨(R u49 Z2527 49),Z6987,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z907 u26 26),(R Z4950 u62 62),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u109 Z1925 109),Z6072,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),(R Z7056 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z188,Z3828,Z188,Z188⟩,⟨(R u22 Z1111 22),(R Z5268 u32 32),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2066,Z6406,Z2066,Z2066⟩,⟨(R u87 Z2817 87),(R Z7336 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4286,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1353,(R (R (R Z5615 u26 26) u32 32) u62 62),Z1353,Z1353⟩,⟨(R u107 Z2237 107),(R Z6767 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2973 124),Z7497,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4732 u62 62),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1659,(R Z5756 u32 32),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7850 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R Z5003 u29 29),Z989,Z989⟩,⟨Z1973,Z6148,Z1973,Z1973⟩,⟨Z2661,Z7159,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1185 87),Z5303,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2087,Z6472,Z2087,Z2087⟩,⟨Z2844,(R Z7384 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z395,(R Z4476 u32 32),Z395,Z395⟩,⟨(R u92 Z1444 92),(R Z5643 u26 26),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2273 107),Z6794,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,(R Z7577 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4829 u26 26),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1756,(R (R Z5777 u32 32) u62 62),Z1756,Z1756⟩,⟨Z2482,Z6940,Z2482,Z2482⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1020 92),Z5042,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1993,(R Z6246 u16 16),Z1993,Z1993⟩,⟨(R u49 Z2694 49),Z7223,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z304,Z4048,Z304,Z304⟩,⟨Z1220,(R Z5376 u32 32),Z1220,Z1220⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6672 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2872,Z7411,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4546 u29 29) u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1506,(R (R Z5670 u32 32) u62 62),Z1506,Z1506⟩,⟨(R u109 Z2313 109),Z6824,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7668,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z752,(R Z4859 u32 32),Z752,Z752⟩,⟨(R u43 Z1789 43),Z5807,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z6968,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3322⟩⟩,⟨⟨⟨Z172,Z3758,Z172,Z172⟩,⟨(R u87 Z1082 87),(R Z5238 u26 26),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2050,Z6304,Z2050,Z2050⟩,⟨Z2768,(R Z7305 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u87 Z343 87),Z4206,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1286,(R Z5592 u26 26),Z1286,Z1286⟩,⟨(R u43 Z2214 43),Z6727,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2889,(R Z7467 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R Z510 u78 78),Z4596,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1606 87),(R Z5719 u29 29),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),(R Z6880 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3153,Z7803,Z3153,Z3153⟩⟩,⟨⟨Z823,(R Z4881 u62 62),Z823,Z823⟩,⟨Z1864,Z5984,Z1864,Z1864⟩,⟨(R u49 Z2532 49),(R Z7021 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z930 u86 86),(R Z4983 u26 26),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1943,Z6086,Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R Z7064 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z192,Z3832,Z192,Z192⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z5272 u32 32),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2072,Z6428,Z2072,Z2072⟩,⟨Z2821,(R Z7340 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z382,(R (R Z4426 u26 26) u29 29),Z382,Z382⟩,⟨(R Z1384 u28 28),(R Z5620 u26 26),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2241 107),(R Z6776 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2979,Z7552,Z2979,Z2979⟩⟩,⟨⟨Z596,Z4744,Z596,Z596⟩,⟨(R u92 Z1669 92),(R Z5761 u32 32),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨Z2435,(R Z6925 u16 16),Z2435,Z2435⟩,Z3238⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,(R Z5012 u32 32),Z995,Z995⟩,⟨Z1981,(R Z6172 u16 16),Z1981,Z1981⟩,⟨(R u124 Z2665 124),(R Z7171 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u14 Z262 14),Z3976,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 Z1189 87),(R (R Z5342 u26 26) u32 32),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2091,(R Z6490 u64 64),Z2091,Z2091⟩,⟨Z2852,(R (R Z7391 u16 16) u64 64),Z2852,Z2852⟩⟩,⟨⟨Z399,Z4496,Z399,Z399⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5649 u26 26),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u107 Z2277 107),Z6803,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7614,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4833 u26 26),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1771,(R Z5782 u32 32),Z1771,Z1771⟩,⟨Z2486,(R Z6945 u64 64),Z2486,Z2486⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,Z5053,Z1025,Z1025⟩,⟨Z2017,(R Z6270 u16 16),Z2017,Z2017⟩,⟨(R u113 Z2714 113),Z7279,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z328,(R Z4080 u29 29),Z328,Z328⟩,⟨(R u87 Z1235 87),(R Z5381 u32 32),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6708 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2877,Z7419,Z2877,Z2877⟩⟩,⟨⟨(R u14 Z472 14),(R Z4556 u32 32),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1513 u94 94),Z5694,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2317 109),Z6856,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7674,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z773,(R Z4863 u32 32),Z773,Z773⟩,⟨(R u107 Z1827 107),Z5838,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),Z6974,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3339⟩⟩,⟨⟨⟨Z176,Z3762,Z176,Z176⟩,⟨(R u30 (R u22 Z1097 22) 30),(R Z5243 u26 26),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z2054,Z6334,Z2054,Z2054⟩,⟨Z2777,(R Z7315 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z353,Z4220,Z353,Z353⟩,⟨Z1302,(R (R (R Z5598 u26 26) u29 29) u32 32),Z1302,Z1302⟩,⟨(R u43 Z2224 43),Z6734,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),(R Z7473 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4624,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1610,(R Z5739 u29 29),Z1610,Z1610⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6889,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3195,Z7823,Z3195,Z3195⟩⟩,⟨⟨(R Z827 u78 78),(R Z4924 u26 26),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1878,Z6012,Z1878,Z1878⟩,⟨(R u113 Z2552 113),Z7025,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4941 u29 29),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,(R Z6040 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R Z7030 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z181,Z3799,Z181,Z181⟩,⟨(R u30 (R u22 Z1104 22) 30),(R (R Z5258 u29 29) u32 32),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z2059,Z6350,Z2059,Z2059⟩,⟨(R Z2785 u86 86),(R Z7326 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z360,(R Z4246 u62 62),Z360,Z360⟩,⟨(R u92 Z1336 92),(R (R Z5607 u26 26) u29 29),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2229 107),(R Z6747 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),Z7480,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4676,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1615 87),(R Z5746 u29 29),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2360 109),Z6904,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3206 u94 94),Z7837,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z959 u23 23),(R (R Z4989 u26 26) u62 62),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1964,(R Z6106 u16 16),Z1964,Z1964⟩,⟨Z2628,Z7077,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1178 87),(R Z5283 u62 62),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2080,Z6438,Z2080,Z2080⟩,⟨(R u87 Z2831 87),(R Z7372 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z388,(R Z4440 u26 26),Z388,Z388⟩,⟨(R u92 Z1394 92),(R Z5632 u26 26),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2247 43),Z6786,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2987 124),Z7570,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4788 u29 29),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5768 u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6930 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R Z5017 u32 32),Z1005,Z1005⟩,⟨Z1986,(R Z6230 u64 64),Z1986,Z1986⟩,⟨(R u124 Z2671 124),(R Z7184 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4008 u29 29),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1198 87),(R Z5353 u32 32),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2096,Z6620,Z2096,Z2096⟩,⟨(R Z2865 u64 64),Z7398,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z404,(R (R Z4514 u29 29) u32 32),Z404,Z404⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z5659 u29 29),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2306 45),Z6813,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3044 107),Z7623,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z724,Z4845,Z724,Z724⟩,⟨Z1777,Z5790,Z1777,Z1777⟩,⟨(R u113 Z2506 113),(R Z6958 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨Z146,Z3715,Z146,Z146⟩,⟨(R u92 Z1030 92),Z5200,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2023,(R Z6282 u16 16),Z2023,Z2023⟩,⟨(R u113 Z2726 113),(R Z7293 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,Z4100,Z333,Z333⟩,⟨(R Z1253 u86 86),Z5397,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2178,Z6716,Z2178,Z2178⟩,⟨Z2882,Z7428,Z2882,Z2882⟩⟩,⟨⟨Z500,(R Z4570 u32 32),Z500,Z500⟩,⟨Z1518,(R (R Z5709 u29 29) u32 32),Z1518,Z1518⟩,⟨(R u109 Z2323 109),Z6869,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3139 109),(R Z7681 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z809,Z4869,Z809,Z809⟩,⟨Z1849,(R Z5862 u62 62),Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z6979,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4945,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1892 45),Z6052,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),(R Z7036 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,Z3825,Z185,Z185⟩,⟨(R u22 Z1108 22),(R Z5264 u29 29),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2063,Z6386,Z2063,Z2063⟩,⟨(R Z2810 u23 23),(R (R Z7331 u16 16) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z369,(R Z4274 u32 32),Z369,Z369⟩,⟨(R u92 Z1347 92),(R (R Z5611 u26 26) u32 32),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2234 107),(R Z6764 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7485 u64 64),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z559,(R Z4704 u62 62),Z559,Z559⟩,⟨(R u92 Z1656 92),(R Z5753 u32 32),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6913,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3210 u94 94),Z7843,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z969 87),Z4996,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1969,Z6120,Z1969,Z1969⟩,⟨(R Z2652 u60 60),Z7112,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1182 87),Z5299,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2084,(R Z6448 u64 64),Z2084,Z2084⟩,⟨Z2840,(R Z7380 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z392,(R (R Z4464 u26 26) u62 62),Z392,Z392⟩,⟨(R u92 Z1441 92),(R Z5639 u26 26),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2270 107),Z6790,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2991,Z7574,Z2991,Z2991⟩⟩,⟨⟨Z618,(R Z4826 u26 26),Z618,Z618⟩,⟨Z1742,(R Z5773 u32 32),Z1742,Z1742⟩,⟨Z2479,Z6934,Z2479,Z2479⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1017 92),Z5024,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1990,(R Z6240 u16 16),Z1990,Z1990⟩,⟨Z2677,Z7190,Z2677,Z2677⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4020,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 Z1213 22),(R Z5373 u32 32),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2100,(R Z6650 u64 64),Z2100,Z2100⟩,⟨Z2869,Z7407,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z434 65),(R Z4532 u29 29),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5666 u32 32),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2310 45),Z6821,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3089 124),(R Z7629 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4855 u29 29),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1781,Z5797,Z1781,Z1781⟩,⟨(R u113 Z2510 113),Z6965,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3314⟩⟩,⟨⟨⟨Z160,Z3722,Z160,Z160⟩,⟨Z1038,(R Z5235 u26 26),Z1038,Z1038⟩,⟨Z2047,Z6298,Z2047,Z2047⟩,⟨(R Z2755 u62 62),(R Z7301 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u87 Z340 87),Z4120,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5587 u26 26) u29 29),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2205,Z6724,Z2205,Z2205⟩,⟨Z2886,Z7432,Z2886,Z2886⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4584 u32 32) u62 62),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1601,(R (R Z5713 u29 29) u32 32),Z1601,Z1601⟩,⟨(R u109 Z2327 109),(R Z6873 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3147 109),(R Z7686 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z813,Z4876,Z813,Z813⟩,⟨Z1858,Z5976,Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z7016,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z923,(R Z4979 u26 26),Z923,Z923⟩,⟨(R u109 Z1930 109),Z6074,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2603 113),(R Z7061 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z5269 u32 32),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z2067,Z6420,Z2067,Z2067⟩,⟨Z2818,(R Z7337 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R Z379 u16 16),Z4292,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1358 u94 94),(R (R Z5616 u26 26) u32 32),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2238 107),(R Z6773 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2975 124),Z7506,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4738 u26 26),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1660,(R Z5757 u32 32),Z1660,Z1660⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6920 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,(R Z5006 u29 29),Z990,Z990⟩,⟨Z1975,Z6156,Z1975,Z1975⟩,⟨(R u124 Z2662 124),Z7160,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z244,Z3884,Z244,Z244⟩,⟨(R u87 Z1186 87),(R Z5308 u62 62),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2088,Z6478,Z2088,Z2088⟩,⟨Z2846,(R Z7385 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z396,Z4480,Z396,Z396⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z5645 u26 26) u62 62),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6800,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u43 Z3018 43),Z7608,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4830 u26 26),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,(R Z5778 u32 32),Z1768,Z1768⟩,⟨Z2483,Z6941,Z2483,Z2483⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z5043,Z1021,Z1021⟩,⟨Z1994,(R Z6248 u16 16),Z1994,Z1994⟩,⟨(R u113 Z2708 113),Z7234,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z307,Z4056,Z307,Z307⟩,⟨(R u87 Z1232 87),(R Z5377 u32 32),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6674,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2873,Z7415,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4548 u29 29) u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1507,Z5676,Z1507,Z1507⟩,⟨(R u109 Z2314 109),Z6825,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3095 124),Z7669,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z753,(R Z4860 u32 32),Z753,Z753⟩,⟨(R u107 Z1815 107),Z5818,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),Z6969,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3324⟩⟩,⟨⟨⟨Z173,Z3759,Z173,Z173⟩,⟨(R u87 Z1083 87),(R Z5239 u26 26),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2051,Z6320,Z2051,Z2051⟩,⟨Z2771,(R (R Z7306 u16 16) u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u87 Z345 87),Z4208,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1287,(R Z5593 u26 26),Z1287,Z1287⟩,⟨(R u43 Z2216 43),(R Z6730 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2890,Z7468,Z2890,Z2890⟩⟩,⟨⟨(R Z511 u78 78),Z4600,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u87 Z1607 87),(R Z5732 u29 29),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2331 45),(R Z6885 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3185,(R Z7807 u64 64),Z3185,Z3185⟩⟩,⟨⟨(R Z824 u78 78),Z4884,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1867,Z6000,Z1867,Z1867⟩,⟨(R u113 Z2549 113),Z7022,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z931 u86 86),(R Z4984 u26 26),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1950,Z6094,Z1950,Z1950⟩,⟨(R u113 Z2614 113),(R Z7065 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z193,Z3842,Z193,Z193⟩,⟨(R u22 Z1118 22),(R Z5273 u32 32),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2076,Z6430,Z2076,Z2076⟩,⟨(R u87 Z2822 87),(R Z7341 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z383,(R (R Z4428 u26 26) u29 29),Z383,Z383⟩,⟨(R Z1385 u28 28),(R Z5621 u26 26),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2242,(R (R Z6778 u16 16) u64 64),Z2242,Z2242⟩,⟨(R u124 Z2983 124),(R Z7556 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u92 Z597 92),Z4745,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1670 92),(R Z5762 u32 32),(R u92 Z1670 92),(R u92 Z1670 92)⟩,⟨(R Z2456 u64 64),(R Z6926 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z996,(R Z5013 u32 32),Z996,Z996⟩,⟨Z1982,Z6182,Z1982,Z1982⟩,⟨Z2666,(R Z7173 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u22 Z263 22),Z3984,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u87 Z1190 87),(R Z5346 u26 26),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2092,(R Z6492 u64 64),Z2092,Z2092⟩,⟨Z2853,(R Z7392 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z400,Z4497,Z400,Z400⟩,⟨(R u92 Z1450 92),(R (R Z5652 u26 26) u62 62),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6805 u64 64),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7617 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4834 u26 26),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1772,(R (R Z5784 u32 32) u62 62),Z1772,Z1772⟩,⟨(R u49 Z2495 49),Z6946,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1026 92),(R Z5195 u26 26),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2018,(R Z6272 u16 16),Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z7280,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4082 u32 32),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1236 87),Z5384,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2155,(R Z6710 u64 64),Z2155,Z2155⟩,⟨Z2878,Z7420,Z2878,Z2878⟩⟩,⟨⟨(R Z483 u26 26),(R Z4560 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1514 u94 94),(R Z5696 u62 62),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2319 109),Z6857,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3099 124),Z7675,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z774,(R Z4864 u32 32),Z774,Z774⟩,⟨(R u107 Z1828 107),Z5839,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),Z6975,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3357⟩⟩,⟨⟨⟨Z177,Z3763,Z177,Z177⟩,⟨(R u22 Z1098 22),(R (R Z5245 u26 26) u62 62),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2055,Z6336,Z2055,Z2055⟩,⟨Z2781,(R Z7316 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z354,Z4224,Z354,Z354⟩,⟨Z1304,(R (R Z5602 u26 26) u29 29),Z1304,Z1304⟩,⟨(R u43 Z2225 43),Z6735,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),Z7474,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4628,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1611,(R (R Z5741 u29 29) u62 62),Z1611,Z1611⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6895,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3196,(R Z7829 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z828,(R Z4926 u29 29),Z828,Z828⟩,⟨Z1881,(R Z6025 u64 64),Z1881,Z1881⟩,⟨(R u113 Z2553 113),(R Z7026 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32195 ok32195)
