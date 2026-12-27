import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s23039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021517400522768) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 9371900839435329765406) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297862) (lf 116009482977316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 855774093315014692) (lf 17114718415) (lf 17114718415))) (node (node (lf 110512261177481) (lf 1008918479804039244) (lf 110512261177481) (lf 110512261177481)) (node (lf 130854635782286) (lf 7600959372857044434988) (lf 130854635782286) (lf 130854635782286)) (node (lf 1826967) (lf 129749620514876) (lf 1826967) (lf 1826967)) (node (lf 9372081034555501134010) (lf 1098979471933276216) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1243039678052057092) (lf 9371765723749927010320) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399027) (lf 1144016568390189114) (lf 34638710399027) (lf 34638710399027)) (node (lf 778319) (lf 8707745983091911983112) (lf 778319) (lf 778319)) (lf 3522847)) (node (node (lf 88521357598865) (lf 7379535382582227583000) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503794375) (lf 1004407179635572744) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 134148203708428) (lf 15638257831) (lf 15638257831)) (lf 3391835))) (node (node (node (lf 1597587) (lf 878294296917508126) (lf 1597587) (lf 1597587)) (node (lf 10994736881380184383522) (lf 9371720700947792756776) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12396576851988690042896) (lf 116009617293350) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880243) (lf 765703200144965670) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740152582155) (lf 123158389522528) (lf 24740152582155) (lf 24740152582155)) (node (lf 16308986035) (lf 9371873825534146887724) (lf 16308986035) (lf 16308986035)) (node (lf 14564368585) (lf 74770012012552) (lf 14564368585) (lf 14564368585)) (lf 2089087)) (node (node (lf 10671546503) (lf 918813496874467344) (lf 10671546503) (lf 10671546503)) (node (lf 1423205656064114732) (lf 7822347340931912024140) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 843877) (lf 93469226123276) (lf 843877) (lf 843877)) (lf 3244337)) (node (node (lf 1368227) (lf 927825094175735832) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 116009885581324) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 936826793187737614) (lf 15638012073) (lf 15638012073)) (lf 3342697))) (node (node (node (lf 11074183301) (lf 1008913530189774888) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 7822320299542938452008) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728707) (lf 1044951123436044330) (lf 1728707) (lf 1728707)) (node (lf 1135041812513980628) (lf 1062942977795948586) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671480967) (lf 684626316250775568) (lf 10671480967) (lf 10671480967)) (node (lf 134152767963284) (lf 9371846809433940754486) (lf 134152767963284) (lf 134152767963284)) (node (lf 1810635) (lf 738665108900970504) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 119307817394313) (lf 1143993478646005776) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325151) (lf 9298167932724164952142) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 91262686642188) (lf 1925315) (lf 1925315)) (lf 3244349)) (node (node (lf 10846928731713944436742) (lf 7379454321087469649950) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1663051) (lf 127558314950668) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 765702107344224292) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3277173))) (node (node (node (lf 11208417415) (lf 1135007172595253302) (lf 11208417415) (lf 11208417415)) (node (lf 129753983303844) (lf 9371954888128416448552) (lf 129753983303844) (lf 129753983303844)) (node (lf 729159) (lf 1044957721042681906) (lf 729159) (lf 729159)) (node (lf 66528306077753) (lf 104457765879856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114909770817679) (lf 7600815242275805528080) (lf 114909770817679) (lf 114909770817679)) (node (lf 9076626847213796245654) (lf 7600959380553625829434) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 1044909887320358920) (lf 8389402717) (lf 8389402717)) (lf 3162383)) (node (node (lf 14765260954) (lf 8264898033328603856920) (lf 14765260954) (lf 14765260954)) (node (lf 46734412161093) (lf 14965956656) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 114354578391052) (lf 15638241445) (lf 15638241445)) (lf 3440973)) (node (node (lf 31339370061863) (lf 7527109338470707314718) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898132676) (lf 1004392886789505044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 1062950677867495480) (lf 139104127590573) (lf 139104127590573)) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 918841536568459288) (lf 155659) (lf 155659)) (node (lf 128105521160359) (lf 1134993975838441502) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 116009483075620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906709713) (lf 1062939679261065252) (lf 15906709713) (lf 15906709713))) (node (node (lf 7379454317793297612932) (lf 1135019269370642508) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 167129056116776) (lf 9298059827641410191404) (lf 167129056116776) (lf 167129056116776)) (node (lf 1777753) (lf 134155384815676) (lf 1777753) (lf 1777753)) (node (lf 8389566525) (lf 1071984262045827132) (lf 8389566525) (lf 8389566525))) (node (node (lf 10268876933) (lf 837748703581650960) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124557991190806554) (lf 918844283200045128) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827023) (lf 8781587002582412951560) (lf 1827023) (lf 1827023)) (lf 3309861)) (node (node (lf 1319057) (lf 8264979098121896673304) (lf 1319057) (lf 1319057)) (node (lf 8486430125394151096454) (lf 1044957718224109576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 1099008059235991564) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 927848736225869854) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 9297978760649094119464) (lf 11611234443) (lf 11611234443)) (node (lf 15101206735) (lf 1004417077253636134) (lf 15101206735) (lf 15101206735)) (node (lf 68727597867093) (lf 828753594928267302) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887797105876965343236) (lf 138551552344184) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16443187379) (lf 9371900847131911159852) (lf 16443187379) (lf 16443187379)) (node (lf 14564270233) (lf 639585917098639368) (lf 14564270233) (lf 14564270233)) (lf 140204578824383)) (node (node (lf 10330428896601853558792) (lf 8265069165716397735952) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576148511) (lf 954875279242330188) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 129753110380556) (lf 876647) (lf 876647)) (lf 3195187)) (node (node (lf 55528088969221) (lf 954846691940007960) (lf 55528088969221) (lf 55528088969221)) (node (lf 114912455598217) (lf 116010422517772) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 936826793187835918) (lf 7315742763) (lf 7315742763)) (lf 3260781))) (node (node (node (lf 1105927) (lf 1008900885470511148) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 9371846801737359360040) (lf 33538393350181) (lf 33538393350181)) (node (lf 64327135043605) (lf 1098994318964588586) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 855777391849996330) (lf 8523800631) (lf 8523800631))) (node (node (lf 9346855575561) (lf 6862900443329807499280) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508531) (lf 8265069186607118663734) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056415) (lf 747672308155727880) (lf 2056415) (lf 2056415)) (lf 3318163)) (node (node (lf 1269787) (lf 6862900447727854010392) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 9372081009808703979598) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 828755793682972684) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 10847144912192639614982) (lf 9371702681051725103134) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772262603) (lf 122606285078542) (lf 15772262603) (lf 15772262603)) (node (lf 16980484331) (lf 1044925284241702948) (lf 16980484331) (lf 16980484331)) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 1008908582051905594) (lf 22541666230281) (lf 22541666230281)) (node (lf 11476983951) (lf 7379517379178834346028) (lf 11476983951) (lf 11476983951)) (node (lf 581655) (lf 1004410481391730744) (lf 581655) (lf 581655)) (node (lf 8523849851) (lf 129749620326448) (lf 8523849851) (lf 8523849851))) (node (node (lf 114359947894926) (lf 9297915697060171284496) (lf 114359947894926) (lf 114359947894926)) (node (lf 31339772715033) (lf 918836586618650682) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305045) (lf 828737102253850632) (lf 15101305045) (lf 15101305045)) (lf 3227925)) (node (node (lf 10551960965571011592206) (lf 6715389545532692463640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 87970057707528) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 134148203610124) (lf 16443547845) (lf 16443547845)) (lf 3440975)) (node (node (lf 57728185999399) (lf 9297996769550045495326) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970472097464516) (lf 122606553661476) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1648386740300103782) (lf 134151156957244) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 878294295977984016)))) (node (node (node (node (lf 1204357) (lf 1008889885857701912) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 6862963506918730334248) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523155985) (lf 1062972118612672548) (lf 44535523155985) (lf 44535523155985)) (node (lf 15973810384) (lf 8560118002699601379364) (lf 15973810384) (lf 15973810384))) (node (node (lf 1006739467) (lf 113260637388878) (lf 1006739467) (lf 1006739467)) (node (lf 1369121227708629008) (lf 8265060173910305767468) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5973385241) (lf 1062977070374420584) (lf 5973385241) (lf 5973385241)) (lf 114852565098911132447113276)) (node (node (lf 1220741) (lf 7600959357463881646096) (lf 1220741) (lf 1220741)) (node (lf 138001260109995) (lf 9298086864632337252424) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321745) (lf 78068546912268) (lf 6510321745) (lf 6510321745)) (lf 3326247)) (node (node (lf 123705863905425) (lf 7822320290746845429784) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259986953) (lf 116008006303756) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 936836692953399310) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 107212987891742) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 7600896320263237877800) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027432081) (lf 116009885630506) (lf 14027432081) (lf 14027432081)) (node (lf 13724936103172250566740) (lf 1044926379994873894) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1171471) (lf 1144052856904466556) (lf 1171471) (lf 1171471)) (node (lf 12416491669) (lf 1135001672419835948) (lf 12416491669) (lf 12416491669)) (node (lf 761931) (lf 7674512142180183867400) (lf 761931) (lf 761931)) (lf 1148553160883421374)) (node (node (lf 10330573028832560988168) (lf 8265096187314162008080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819325111) (lf 9298167931624653324364) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 90163980304396) (lf 1892581) (lf 1892581)) (lf 3178809)) (node (node (lf 10773348923200854310916) (lf 9298167903037351002136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035209) (lf 14160461836) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 1098956382189092878) (lf 15906726091) (lf 15906726091)) (lf 3244399))) (node (node (node (lf 2617368583) (lf 107213927415852) (lf 2617368583) (lf 2617368583)) (node (lf 59927477755949) (lf 9371864816135868874792) (lf 59927477755949) (lf 59927477755949)) (node (lf 102762974708232082422267924) (lf 14965768240) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783927) (lf 1062942977796046890) (lf 17114783927) (lf 17114783927))) (node (node (lf 44531361898505) (lf 711647914015047696) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 9298113876334496874550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 8560036922513145774088) (lf 1728667) (lf 1728667)) (lf 3178761)) (node (node (lf 1269899) (lf 9297870665461944008728) (lf 1269899) (lf 1269899)) (node (lf 12752191648) (lf 1135023662652391508) (lf 12752191648) (lf 12752191648)) (node (lf 7315693637) (lf 1044928579017981964) (lf 7315693637) (lf 7315693637)) (lf 3293509)) (node (node (lf 15503646887) (lf 8264916051025648255006) (lf 15503646887) (lf 15503646887)) (node (lf 8634004080183119200394) (lf 1004396184921784334) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639725) (lf 93469226270762) (lf 139104127639725) (lf 139104127639725)) (lf 3473785))) (node (node (node (lf 79790579942186610048679940) (lf 1135009371618508858) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040419471) (lf 819749698234925100) (lf 16040419471) (lf 16040419471)) (node (lf 1777863) (lf 1071979319209607224) (lf 1777863) (lf 1777863)) (node (lf 16980599027) (lf 1062957271447273520) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 8264916043329066860560) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058262908968) (lf 9298086856935755857978) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 14832804045) (lf 882780298319200264) (lf 14832804045) (lf 14832804045)) (lf 3424537)) (node (node (lf 86441664369572064459407374) (lf 8264916047727113371672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 950352988990685192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 1062950674377408524) (lf 7449944167) (lf 7449944167)) (lf 3391829)) (node (node (lf 57727649128485) (lf 7822338308443889827870) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028331806735) (lf 14966587440) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958123) (lf 6789149506826970382372) (lf 1958123) (lf 1958123)) (lf 954870333050617872)))) (node (node (node (node (lf 1597575) (lf 1134990677303123992) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 7822194198753371848744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395977) (lf 1004396186532397094) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 1062939679261163556) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 1008922877850550356) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357227327522) (lf 7822347323339725979692) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120901705) (lf 1099008066416705644) (lf 8120901705) (lf 8120901705)) (lf 139105000128732)) (node (node (lf 2080579607) (lf 9298059812248247402512) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998013082) (lf 9371954905720602493000) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8302034753247350751392) (lf 81367081844748) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260715)) (node (node (lf 319523) (lf 7822338305145354944536) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 116009482878988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257833) (lf 738668408241160206) (lf 15638257833) (lf 15638257833)) (lf 3211625))) (node (node (node (lf 4630814725) (lf 878296496611885096) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 9297996775047603634216) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 1004403883382341674) (lf 15101206673) (lf 15101206673)) (node (lf 139104664461525) (lf 828755793683021866) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731956871) (lf 7526956208386795044880) (lf 9731956871) (lf 9731956871)) (node (lf 101167016476820) (lf 837769594302578742) (lf 101167016476820) (lf 101167016476820)) (node (lf 614427) (lf 936836692550746120) (lf 614427) (lf 614427)) (lf 8389599329)) (node (node (lf 101715094462601) (lf 1008885489422041104) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564855) (lf 9372081008709192351820) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 1062939679260966924) (lf 1925351) (lf 1925351)) (lf 3326265)) (node (node (lf 11611185285) (lf 9372080980121890029592) (lf 11611185285) (lf 11611185285)) (node (lf 8560226109437932765320) (lf 122608297689100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 765693304540315668) (lf 15772246187) (lf 15772246187)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 1144021519279570988) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 9371873823335123632168) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002018649834406036) (lf 130856849883184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147449) (lf 101159096746032) (lf 8121147449) (lf 8121147449))) (node (node (lf 44533509398541) (lf 6715371526736136437776) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957927) (lf 1135007169977974838) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 828737101985349640) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195149)) (node (node (lf 14832378005) (lf 7379454317788934766616) (lf 14832378005) (lf 14832378005)) (node (lf 1614019) (lf 1144037459111116896) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 101158828245004) (lf 6778560549) (lf 6778560549)) (lf 3424585)) (node (node (lf 26940786663461) (lf 8264961087021922041886) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 122605076447246) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484301) (lf 127554087092272) (lf 16980484301) (lf 16980484301)) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 927851487487967304) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583311) (lf 8264979109117012951084) (lf 16040583311) (lf 16040583311)) (node (lf 2023635) (lf 122609505796156) (lf 2023635) (lf 2023635)) (node (lf 17114816747) (lf 882806686598266936) (lf 17114816747) (lf 17114816747))) (node (node (lf 1220629) (lf 6863008529720864587792) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 1008908579166224442) (lf 12416639129) (lf 12416639129)) (node (lf 1810637) (lf 1071931485487333384) (lf 1810637) (lf 1810637)) (lf 3359007)) (node (node (lf 8191210140077751713934) (lf 8264961083723387158552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 1004400582565707784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 114354578489356) (lf 6912794663) (lf 6912794663)) (lf 3424599)) (node (node (lf 31339370061833) (lf 927828392710619166) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465358) (lf 127558315409512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 765702100633337892) (lf 17114718415) (lf 17114718415)) (lf 107212048367632))))) (node (node (node (node (node (lf 155653) (lf 878288798956634136) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 1008893186003435550) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 122606552743972) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960233) (lf 882795691481890852) (lf 16040960233) (lf 16040960233))) (node (node (lf 6198790635083801870468) (lf 112161125761100) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130854635749518) (lf 7822320301741961707564) (lf 130854635749518) (lf 130854635749518)) (node (lf 2023623) (lf 129757338239036) (lf 2023623) (lf 2023623)) (node (lf 2072701) (lf 1044942872669356092) (lf 2072701) (lf 2072701))) (node (node (lf 10268876947) (lf 7379535378184181071888) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399019) (lf 9372080998813587701818) (lf 34638710399019) (lf 34638710399019)) (node (lf 1040479) (lf 9002893888271801679880) (lf 1040479) (lf 1040479)) (lf 3178789)) (node (node (lf 10805829785) (lf 7527109335172172431384) (lf 10805829785) (lf 10805829785)) (node (lf 13490512007) (lf 882780299325898760) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1062953972912341004) (lf 16040911015) (lf 16040911015)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 878304192522305566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 6863008542915004121128) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858317001) (lf 122606687060006) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 828753594659766310) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740152582149) (lf 1135030264486920288) (lf 24740152582149) (lf 24740152582149)) (node (lf 8929061901273685835922) (lf 8265096202707324796972) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564368537) (lf 828737101985054728) (lf 14564368537) (lf 14564368537)) (lf 8523800687)) (node (node (lf 6715326495144419672198) (lf 9298077826646756917264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 173731159187514) (lf 9298086866831360507980) (lf 173731159187514) (lf 173731159187514)) (node (lf 876645) (lf 10737811468) (lf 876645) (lf 876645)) (lf 3260721)) (node (node (lf 1400995) (lf 9298086838244058185752) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 122606955347980) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 801718803024461838) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178861))) (node (node (node (lf 13221666949) (lf 107213658980392) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898317) (lf 8265042157312772997160) (lf 33538124898317) (lf 33538124898317)) (node (lf 1990867) (lf 1044957720505810986) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 1098971775351783466) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 9297843639466133225488) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 918834387595395126) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 738665109706276872) (lf 2056413) (lf 2056413)) (lf 3219847)) (node (node (lf 119309428072601) (lf 9372080975723843518480) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819325111) (lf 9371954909019137376334) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 91263491948556) (lf 1990851) (lf 1990851)) (lf 3277117)) (node (node (lf 10847144912192706764834) (lf 8264898036627138740254) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5302231115) (lf 129757338238988) (lf 5302231115) (lf 5302231115)) (node (lf 13429788191944845590572) (lf 90170691289124) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 1135014320695902262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15839109290) (lf 1134999473396580392) (lf 15839109290) (lf 15839109290)) (node (lf 729111) (lf 1099000916571226162) (lf 729111) (lf 729111)) (node (lf 8121032761) (lf 107756703416368) (lf 8121032761) (lf 8121032761))) (node (node (lf 114909770817673) (lf 7822176171160722800656) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651826838) (lf 900822188109135930) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 1062924286098276360) (lf 6241820749) (lf 6241820749)) (lf 3375377)) (node (node (lf 14765211796) (lf 756688308335345688) (lf 14765211796) (lf 14765211796)) (node (lf 97926681079912863791333380) (lf 116007603634184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 127550328537100) (lf 16443613413) (lf 16443613413)) (lf 3457357)) (node (node (lf 26940786663433) (lf 7822257243650597011486) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769924) (lf 1004393986301149204) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139104127393965) (lf 107762877497404) (lf 139104127393965) (lf 139104127393965)) (lf 3277185)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848735823216664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 1144001175227400222) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 122606552842276) (lf 1712209) (lf 1712209)) (node (lf 15973843176) (lf 1071946878650023972) (lf 15973843176) (lf 15973843176))) (node (node (lf 7379454317793767399558) (lf 1144026468625399884) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369121227708629008) (lf 9371846803936382615596) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6510288981) (lf 1004410481794383934) (lf 6510288981) (lf 6510288981)) (node (lf 8389500989) (lf 1099005860212703292) (lf 8389500989) (lf 8389500989))) (node (node (lf 1253525) (lf 9297996761853464100880) (lf 1253525) (lf 1253525)) (node (lf 105015911276715) (lf 9298077857433082495048) (lf 105015911276715) (lf 105015911276715)) (node (lf 2089183) (lf 9002947931467330224136) (lf 2089183) (lf 2089183)) (lf 3162407)) (node (node (lf 15100813457) (lf 837753101628162072) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 1062972116733624328) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 666610814203101198) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 954870333990141982) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 9371765736944066543656) (lf 15772000427) (lf 15772000427)) (node (lf 14027448465) (lf 1044957720237375526) (lf 14027448465) (lf 14027448465)) (node (lf 13724936103172250681444) (lf 8560118003799113007142) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 81000834017446539126980612) (lf 139648916504696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12013838485) (lf 1008900882584829996) (lf 12013838485) (lf 12013838485)) (node (lf 1008925627771322520) (lf 639585917903945736) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1148555360443678942)) (node (node (lf 10330573011789929414664) (lf 927820696129224720) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 9298113888429124780108) (lf 69823216705591) (lf 69823216705591)) (node (lf 942183) (lf 765702099425329164) (lf 942183) (lf 942183)) (lf 3227955)) (node (node (lf 10773096719422698307588) (lf 9298113859841822457880) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107668906181) (lf 122607492284428) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 1044913185855340558) (lf 7449960491) (lf 7449960491)) (lf 3342701))) (node (node (node (lf 1006706695) (lf 1008900880973979692) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 8265060171711282511912) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 122607492284464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 882798990016872490) (lf 17114783987) (lf 17114783987))) (node (node (lf 26939175854093) (lf 7379409277394614468624) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638441930791) (lf 927841586850152502) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826971) (lf 6789149491433807593480) (lf 1826971) (lf 1826971)) (lf 3326211)) (node (node (lf 3959676955) (lf 7379409281792660979736) (lf 3959676955) (lf 3959676955)) (node (lf 12819308705) (lf 1008922872817385556) (lf 12819308705) (lf 12819308705)) (node (lf 7047258181) (lf 93462515236876) (lf 7047258181) (lf 7047258181)) (lf 3195205)) (node (node (lf 12282306727) (lf 7379472335485979164702) (lf 12282306727) (lf 12282306727)) (node (lf 13758980235) (lf 1004392886386851854) (lf 13758980235) (lf 13758980235)) (node (lf 15906726093) (lf 1062939682751217700) (lf 15906726093) (lf 15906726093)) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 1008913531397734458) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040419495) (lf 7527091331768779194412) (lf 16040419495) (lf 16040419495)) (node (lf 103367511432038938879508502) (lf 1004417078461595704) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389615675) (lf 130849266171952) (lf 8389615675) (lf 8389615675))) (node (node (lf 114359947894920) (lf 9371702673355143708688) (lf 114359947894920) (lf 114359947894920)) (node (lf 66524279136297) (lf 9298077849736501100602) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305037) (lf 7674674271766769500168) (lf 15101305037) (lf 15101305037)) (lf 3293461)) (node (node (lf 10551960982613777399830) (lf 7379472332187444281368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 122606285029384) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 97860561813516) (lf 16443547813) (lf 16443547813)) (lf 3457359)) (node (node (lf 57727112241161) (lf 900806794946347038) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298815684) (lf 122606687879206) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1648378493627318350) (lf 1098982773421408318) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 774698305241579536)))) (node (node (node (node (lf 1597573) (lf 1008913529116033048) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 7379472340983537303592) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412361) (lf 1071979317867429924) (lf 53331750412361) (lf 53331750412361)) (node (lf 15839592656) (lf 882795691481989156) (lf 15839592656) (lf 15839592656))) (node (node (lf 2885787659) (lf 113262784872526) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 918828890037256236) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 1071984269629177960) (lf 6510288969) (lf 6510288969)) (lf 139105067245805)) (node (node (lf 14295408773) (lf 7822320286348798918672) (lf 14295408773) (lf 14295408773)) (node (lf 855786745484361882) (lf 9298113886230101524552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517712) (lf 78069352218636) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162411)) (node (node (lf 15100813465) (lf 900803496411463704) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874309) (lf 122605076070412) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757367775272) (lf 1062937482520002574) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3162467))) (node (node (node (lf 4630618117) (lf 1135014319085289502) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 7822257249148155150376) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 122606955397162) (lf 15101206729) (lf 15101206729)) (node (lf 139104664576213) (lf 1062940778772791334) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43432789811215) (lf 6198790635077291409424) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187365) (lf 1144008871808794668) (lf 16443187365) (lf 16443187365)) (node (lf 761883) (lf 738678308946083848) (lf 761883) (lf 761883)) (lf 8523849849)) (node (node (lf 10330573028832560971784) (lf 954842293893496848) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564859) (lf 9371954907919625748556) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 855774093314916364) (lf 1925349) (lf 1925349)) (lf 3227961)) (node (node (lf 11611218085) (lf 9371954879332323426328) (lf 11611218085) (lf 11611218085)) (node (lf 128107668906121) (lf 6375833612) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 87970862825492) (lf 15906726059) (lf 15906726059)) (lf 3260783))) (node (node (node (lf 2617434119) (lf 1135001675037114412) (lf 2617434119) (lf 2617434119)) (node (lf 59926672416781) (lf 8265069178910537269288) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704470204565) (lf 122608297689136) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050111280365750) (lf 1071950177185005610) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 44533509398543) (lf 9297870661063897497616) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104703966975552176150) (lf 1008906380142968886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 765686706665242632) (lf 2056395) (lf 2056395)) (lf 3227913)) (node (node (lf 1532059) (lf 9371657641756916432920) (lf 1532059) (lf 1532059)) (node (lf 1556640) (lf 1144030862041350228) (lf 1556640) (lf 1556640)) (node (lf 7315693605) (lf 1062942977795899404) (lf 7315693605) (lf 7315693605)) (lf 3342661)) (node (node (lf 15503515783) (lf 774706005379743774) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 122605076348942) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1062942981286101034) (lf 16980484325) (lf 16980484325)) (lf 3506553))) (node (node (node (lf 79791760605864921497911300) (lf 1135014320964337722) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819161231) (lf 9297978762848117375020) (lf 12819161231) (lf 12819161231)) (node (lf 2023641) (lf 1099000916973879352) (lf 2023641) (lf 2023641)) (node (lf 16980599019) (lf 1099005860212703280) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 774698308798349328) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262794264) (lf 9371873833230728282170) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16980353237) (lf 936823494652952584) (lf 16980353237) (lf 16980353237)) (lf 3473689)) (node (node (lf 105014166282383) (lf 774702706844860440) (lf 105014166282383) (lf 105014166282383)) (node (lf 7822338331541218279556) (lf 1004396184519131144) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 1098979471933243404) (lf 7047274567) (lf 7047274567)) (lf 3473749)) (node (node (lf 31338833158153) (lf 918821193455861790) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197523471) (lf 122607493185586) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718439) (lf 747687702123823140) (lf 17114718439) (lf 17114718439)) (lf 1008895936393117712)))) (node (node (node (node (lf 1204363) (lf 1135014318682636312) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468488) (lf 8264916056523206393896) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388905489) (lf 122606686961702) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846332147) (lf 1071946878650122276) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 116561319755860) (lf 11476885643) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 8265069181109560524844) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5973286937) (lf 639585914816921608) (lf 5973286937) (lf 5973286937)) (lf 139105000063196)) (node (node (lf 3691192343) (lf 9371846788543219826704) (lf 3691192343) (lf 3691192343)) (node (lf 1126002723126591642) (lf 1135017065582624840) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976714764448) (lf 81367887151116) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326251)) (node (node (lf 352291) (lf 918817894920978456) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 122606552645644) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 747675607495917582) (lf 15638241481) (lf 15638241481)) (lf 3228009))) (node (node (node (lf 10000343173) (lf 900827139132686376) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 9371783751342576058408) (lf 59926672416811) (lf 59926672416811)) (node (lf 8265082710607389065360) (lf 116009885728810) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980549861) (lf 93462515286058) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671497359) (lf 7600743184681767469072) (lf 10671497359) (lf 10671497359)) (node (lf 134152768077988) (lf 9297996782744185028662) (lf 134152768077988) (lf 134152768077988)) (node (lf 104576584825608356753915930) (lf 1044923083607834632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 211114555015264)) (node (node (lf 88520954912905) (lf 9298167898639304491024) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325175) (lf 954876378753957966) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 1071946878649925644) (lf 1990887) (lf 1990887)) (lf 3391803)) (node (node (lf 15369347237) (lf 6346436652957855711262) (lf 15369347237) (lf 15369347237)) (node (lf 8560262138234951729288) (lf 116011630624780) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 81367887380500) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178869))) (node (node (node (lf 11208302727) (lf 927848737836482614) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 9298113868637915480104) (lf 59927477723149) (lf 59927477723149)) (node (lf 9003002017000365523092) (lf 134155384815664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440295481) (lf 1044936275599491120) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 44533509398537) (lf 6862945479326081286160) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107859607) (lf 1144014369366933558) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 74770817613832) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 10738679956) (lf 7527028270378879615000) (lf 10738679956) (lf 10738679956)) (node (lf 1630403) (lf 9372081019704308629600) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 4026925068) (lf 15906709733) (lf 15906709733)) (lf 3457353)) (node (node (lf 31338833174565) (lf 819742001653530654) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947140) (lf 1004407180038225934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484269) (lf 129753110380592) (lf 16980484269) (lf 16980484269)) (lf 3391869))) (node (node (node (lf 110512261111943) (lf 954873085252239432) (lf 110512261111943) (lf 110512261111943)) (node (lf 104465014505614) (lf 837764096744439852) (lf 104465014505614) (lf 104465014505614)) (node (lf 1728663) (lf 127550328823868) (lf 1728663) (lf 1728663)) (node (lf 17114816699) (lf 1044936275599523896) (lf 17114816699) (lf 17114816699))) (node (node (lf 46730922074131) (lf 8264961079325340647440) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515689) (lf 9298167921729048674362) (lf 1515689) (lf 1515689)) (node (lf 2072797) (lf 1098953083654209544) (lf 2072797) (lf 2072797)) (lf 3408159)) (node (node (lf 10805829777) (lf 819738703118647320) (lf 10805829777) (lf 10805829777)) (node (lf 1630279) (lf 1004403881100640264) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 127550328635404) (lf 16040927463) (lf 16040927463)) (lf 3473751)) (node (node (lf 57728186064937) (lf 9371873817837565493278) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929432590) (lf 130856850292846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2089199) (lf 8707628904894762926116) (lf 2089199) (lf 2089199)) (lf 1134996725959720976))))) (node (node (node (node (node (lf 90119) (lf 878294296514854936) (lf 90119) (lf 90119)) (node (lf 128104447402149) (lf 9298167906335885885470) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297806) (lf 1004400584444756004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960209) (lf 936838887815643172) (lf 16040960209) (lf 16040960209))) (node (node (lf 7379382255801213173892) (lf 112163273244748) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055115281) (lf 8265042159511796252716) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023575) (lf 130856849883196) (lf 2023575) (lf 2023575)) (node (lf 8389615677) (lf 1062957271447273532) (lf 8389615677) (lf 8389615677))) (node (node (lf 1220755) (lf 7822257235954015617040) (lf 1220755) (lf 1220755)) (node (lf 33539064487979) (lf 7822338331533634011208) (lf 33539064487979) (lf 33539064487979)) (node (lf 778271) (lf 8560226073697495678984) (lf 778271) (lf 778271)) (lf 3195173)) (node (node (lf 15100813471) (lf 7600896311467144855576) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 950373879711924232) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1062957271447273484) (lf 16577781927) (lf 16577781927)) (lf 3539291))) (node (node (node (lf 1089541) (lf 900827138461597726) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 8264961092519480180776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027448525) (lf 1004407181648838694) (lf 14027448525) (lf 14027448525)) (node (lf 9224480056519836713138) (lf 91263492030502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42334217707533) (lf 1144037463741677664) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416606373) (lf 954857687056285740) (lf 12416606373) (lf 12416606373)) (node (lf 15101272265) (lf 74770817318920) (lf 15101272265) (lf 15101272265)) (lf 8523735103)) (node (node (lf 1253401) (lf 9371864802941729341456) (lf 1253401) (lf 1253401)) (node (lf 173731159187500) (lf 9371873843126332932172) (lf 173731159187500) (lf 173731159187500)) (node (lf 942181) (lf 101165807632396) (lf 942181) (lf 942181)) (lf 3326257)) (node (node (lf 1466531) (lf 9371873814539030609944) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 14160363532) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 828740400788733966) (lf 1925227) (lf 1925227)) (lf 3195245))) (node (node (node (lf 13221798021) (lf 1135014319756378152) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723179) (lf 900812292504485928) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728659) (lf 1071972721200316458) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 801734196187250730) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600770206283894702214) (lf 9371630615761105649680) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638441930803) (lf 9298077847537477845046) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810587) (lf 7674584199774221926408) (lf 1810587) (lf 1810587)) (lf 3252619)) (node (node (lf 119309428007049) (lf 6198817661073102192664) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325087) (lf 1135020364117508174) (lf 12819325087) (lf 12819325087)) (node (lf 1597603) (lf 93461709930508) (lf 1597603) (lf 1597603)) (lf 3326269)) (node (node (lf 10847144904496058220550) (lf 756691606870229022) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214667) (lf 130856849883148) (lf 5302214667) (lf 5302214667)) (node (lf 13429720636300764741676) (lf 828752502127525924) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3342709))) (node (node (node (lf 1122313) (lf 900827140340645946) (lf 1122313) (lf 1122313)) (node (lf 15839109284) (lf 1144006672785539112) (lf 15839109284) (lf 15839109284)) (node (lf 680007) (lf 122607895019576) (lf 680007) (lf 680007)) (node (lf 113643491687329514818043960) (lf 114354578489392) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87970662170760) (lf 8264898028930557345808) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653868811560468630) (lf 9298059835337991585850) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 801715504489578504) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 14765260948) (lf 9297915701458217795608) (lf 14765260948) (lf 14765260948)) (node (lf 97926681115941660810297348) (lf 122604673400840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 129749620228108) (lf 15906676933) (lf 15906676933)) (lf 3359055)) (node (node (lf 57727649128487) (lf 8264979101420431556638) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062963875027697860) (lf 1004407180440879124) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298226494919463764140) (lf 127554087092284) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 878285499884830736)))) (node (node (node (node (lf 1106053) (lf 954870333587488792) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 9372080983420424912926) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523156041) (lf 1004407181514620964) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857723298000) (lf 1098968476816900132) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7379454317793767399556) (lf 954876383787122766) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 167129056116752) (lf 7600977387255553949740) (lf 167129056116752) (lf 167129056116752)) (node (lf 5973385289) (lf 1044957721847988286) (lf 5973385289) (lf 5973385289)) (node (lf 8389369917) (lf 1099008059235991612) (lf 8389369917) (lf 8389369917))) (node (node (lf 14295441557) (lf 9371783738148436525072) (lf 14295441557) (lf 14295441557)) (node (lf 105015911211163) (lf 9371864833728054919240) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826975) (lf 9003056017858387312648) (lf 1826975) (lf 1826975)) (lf 3211559)) (node (node (lf 1843361) (lf 9297996766251510611992) (lf 1843361) (lf 1843361)) (node (lf 57729259987013) (lf 1071979315988381704) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 855771899660582926) (lf 66527500509225) (lf 66527500509225)) (lf 3440993))) (node (node (node (lf 4630585349) (lf 1008895937332641822) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 7379535391378320605224) (lf 12550758539) (lf 12550758539)) (node (lf 14027432137) (lf 1062972118746890278) (lf 14027432137) (lf 14027432137)) (node (lf 13724918087124272316500) (lf 882796790993616934) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9887797121270128132100) (lf 139651063988344) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16443138213) (lf 9298167914032467279916) (lf 16443138213) (lf 16443138213)) (node (lf 778333) (lf 7674485120582419595272) (lf 778333) (lf 778333)) (lf 1148555360443547838)) (node (node (lf 10330573028832560988180) (lf 9298086833846011674640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216705567) (lf 9371900864724097204300) (lf 69823216705567) (lf 69823216705567)) (node (lf 942187) (lf 90163174998028) (lf 942187) (lf 942187)) (lf 3277107)) (node (node (lf 10773348923201055662114) (lf 9371900836136794882072) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128106595131529) (lf 122607894986764) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1062927584633257998) (lf 16040960235) (lf 16040960235)) (lf 3162479))) (node (node (node (lf 2617319431) (lf 1008913530458210348) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 918826691014000680) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762089264516544363790356) (lf 122607894986800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 936842186350624810) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361898509) (lf 7822131135164449013776) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 9298086854736732602422) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 747672308961034248) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 1302683) (lf 7822131139562495524888) (lf 1302683) (lf 1302683)) (node (lf 12752191648) (lf 9298167936022699835476) (lf 12752191648) (lf 12752191648)) (node (lf 7047258149) (lf 855777391849848844) (lf 7047258149) (lf 7047258149)) (lf 3227973)) (node (node (lf 15503532199) (lf 7600833264370896437278) (lf 15503532199) (lf 15503532199)) (node (lf 15772278987) (lf 1004393985898496014) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 91270203015206) (lf 15906726061) (lf 15906726061)) (lf 3424633))) (node (node (node (lf 40134926016521) (lf 102265521111098) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819193999) (lf 7822239236948668891180) (lf 12819193999) (lf 12819193999)) (node (lf 1777875) (lf 1044957721445335096) (lf 1777875) (lf 1777875)) (node (lf 8523833403) (lf 134148203708464) (lf 8523833403) (lf 8523833403))) (node (node (lf 1204243) (lf 7379472327789397770256) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 9371864826031473524794) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 8560117987306438590472) (lf 16980386013) (lf 16980386013)) (lf 3375385)) (node (node (lf 10551960982613777399822) (lf 7600833261072361553944) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 1004392885984198664) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 101159096745996) (lf 15369543845) (lf 15369543845)) (lf 3211601)) (node (node (lf 31339370061861) (lf 9298059819944828796958) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 116009886548010) (lf 1695823) (lf 1695823)) (node (lf 17114718443) (lf 1098992669026058320) (lf 17114718443) (lf 17114718443)) (lf 878304191582781456)))) (node (node (node (node (lf 1138823) (lf 89620399194136) (lf 1138823) (lf 1138823)) (node (lf 828755251310133384) (lf 7527046293573482151976) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523123217) (lf 1099000915631702052) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 936838887815741476) (lf 1990771) (lf 1990771))) (node (node (lf 2885804043) (lf 1135020368882270286) (lf 2885804043) (lf 2885804043)) (node (lf 63225878470707) (lf 9298077842039919706156) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120967257) (lf 1099005867393450088) (lf 8120967257) (lf 8120967257)) (lf 139104664527069)) (node (node (lf 1745045) (lf 8265042144118633463824) (lf 1745045) (lf 1745045)) (node (lf 1126004372998078634) (lf 1008916275747618888) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709622460577) (lf 936826793187459084) (lf 123709622460577) (lf 123709622460577)) (lf 3195179)) (node (node (lf 15100813457) (lf 9298059816646293913624) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 122605478772748) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757233557544) (lf 1098966279539032078) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3195235))) (node (node (node (lf 2483200005) (lf 1144021518340046878) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 8264979106917989695528) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085524113) (lf 950357389318963242) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549875) (lf 1071947978161750054) (lf 16980549875) (lf 16980549875))) (node (node (lf 9961593089371192508422) (lf 6346364587667236257808) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16443187349) (lf 9372080991117006307372) (lf 16443187349) (lf 16443187349)) (node (lf 680011) (lf 87970057420808) (lf 680011) (lf 680011)) (lf 8523849825)) (node (node (lf 88520954929289) (lf 9298113855443775946768) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325087) (lf 1135019264605880396) (lf 12819325087) (lf 12819325087)) (node (lf 1990885) (lf 936838887815544844) (lf 1990885) (lf 1990885)) (lf 3277113)) (node (node (lf 11342749829) (lf 1134990677303558168) (lf 11342749829) (lf 11342749829)) (node (lf 8560262142083443769540) (lf 14965768204) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 738671705970737172) (lf 16040943787) (lf 16040943787)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 1135014320024813612) (lf 4765048839) (lf 4765048839)) (node (lf 33538124849165) (lf 927833890268758056) (lf 33538124849165) (lf 33538124849165)) (node (lf 9003002018649834406084) (lf 127558314950704) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147509) (lf 1098971775351881770) (lf 8121147509) (lf 8121147509))) (node (node (lf 26939175837705) (lf 9371657637358869921808) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 9298167919530025418806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1663131) (lf 765686707470549000) (lf 1663131) (lf 1663131)) (lf 3293449)) (node (node (lf 12550660251) (lf 6346436649659320827928) (lf 12550660251) (lf 12550660251)) (node (lf 1507488) (lf 9372081013107238862932) (lf 1507488) (lf 1507488)) (node (lf 7852564549) (lf 1098971775351734284) (lf 7852564549) (lf 7852564549)) (lf 3375433)) (node (node (lf 8486322021408760414342) (lf 9297933719155262193694) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 1004403881503293454) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 101165807632432) (lf 15906676941) (lf 15906676941)) (lf 3539321))) (node (node (node (lf 79791760605869319544422404) (lf 1144016570873266234) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040583335) (lf 9371765739143089799212) (lf 16040583335) (lf 16040583335)) (node (lf 1777815) (lf 122608297689148) (lf 1777815) (lf 1777815)) (node (lf 16980598971) (lf 1099008059235991600) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 9297933711458680799248) (lf 12013707411) (lf 12013707411)) (node (lf 1515703) (lf 954865383637680186) (lf 1515703) (lf 1515703)) (node (lf 1810645) (lf 1044909887320457224) (lf 1810645) (lf 1810645)) (lf 3490073)) (node (node (lf 8191210140627843104918) (lf 9297933715856727310360) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 74772361117704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 104457765879820) (lf 7047274535) (lf 7047274535)) (lf 3539285)) (node (node (lf 57728185999397) (lf 9298077834343338311710) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 14966587452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911055) (lf 8560036937906308562980) (lf 16040911055) (lf 16040911055)) (lf 1008913528579162128)))) (node (node (node (node (lf 1335435) (lf 1144003925751349272) (lf 1335435) (lf 1335435)) (node (lf 1044936279962452104) (lf 774711502937882664) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750395921) (lf 1004400584578973734) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 1098968476816998436) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 1135023667417153620) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 927836089292013612) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901657) (lf 738665108095467528) (lf 8120901657) (lf 8120901657)) (lf 1139548161054703836)) (node (node (lf 3691241495) (lf 7822338300747308433424) (lf 3691241495) (lf 3691241495)) (node (lf 68723570860077) (lf 1144024264971583560) (lf 68723570860077) (lf 68723570860077)) (node (lf 1013431976714698912) (lf 1062930883167813644) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178801)) (node (node (lf 417827) (lf 9298077831044803428376) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 116009617113100) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241449) (lf 765690006005432334) (lf 15638241449) (lf 15638241449)) (lf 3260777))) (node (node (node (lf 11074084997) (lf 927848736896958504) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898341) (lf 7527172394363048755240) (lf 33538124898341) (lf 33538124898341)) (node (lf 696403) (lf 122606955495466) (lf 696403) (lf 696403)) (node (lf 16980549845) (lf 882798990016774186) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892722831) (lf 7822104113566684741648) (lf 13892722831) (lf 13892722831)) (node (lf 134152768077972) (lf 9371783759039157452854) (lf 134152768077972) (lf 134152768077972)) (node (lf 1827037) (lf 1098966279136378888) (lf 1827037) (lf 1827037)) (lf 3162371)) (node (node (lf 101715094446217) (lf 9371954874934276915216) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564831) (lf 9298113889528636407886) (lf 1564831) (lf 1564831)) (node (lf 1892547) (lf 1098968476816801804) (lf 1892547) (lf 1892547)) (lf 3178813)) (node (node (lf 8412490009117514285188) (lf 6715371534432717832222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769480) (lf 122608700391436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 1062930883168043028) (lf 1941613) (lf 1941613)) (lf 3195253))) (node (node (node (lf 13355786375) (lf 1008913531129298998) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 1008898683561574440) (lf 130303739125925) (lf 130303739125925)) (node (lf 729171) (lf 1004403883919212594) (lf 729171) (lf 729171)) (node (lf 8121131113) (lf 1062950674377408560) (lf 8121131113) (lf 8121131113))) (node (node (lf 10035389073414974177288) (lf 7379454313390888255504) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669479) (lf 9372080996614564446262) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 855758700152225800) (lf 6510321749) (lf 6510321749)) (lf 3260685)) (node (node (lf 120957017735316) (lf 7600815246673852039192) (lf 120957017735316) (lf 120957017735316)) (node (lf 1663171) (lf 1144052852273938552) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 104457765781516) (lf 16443580645) (lf 16443580645)) (lf 3375437)) (node (node (lf 22542605918217) (lf 9297978755151535980574) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 1062972117136277518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 101165807665208) (lf 15906480301) (lf 15906480301)) (lf 3416479))) (node (node (node (lf 110510650499205) (lf 1008916280780783688) (lf 110510650499205) (lf 110510650499205)) (node (lf 130854635782310) (lf 9297996777246626889772) (lf 130854635782310) (lf 130854635782310)) (node (lf 1827015) (lf 127557509644348) (lf 1827015) (lf 1827015)) (node (lf 16846315707) (lf 1062950674377441336) (lf 16846315707) (lf 16846315707))) (node (node (lf 46730922074117) (lf 819734305072136208) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515673) (lf 9371954898024021098554) (lf 1515673) (lf 1515673)) (node (lf 1826911) (lf 7674701293364533772296) (lf 1826911) (lf 1826911)) (lf 3440927)) (node (node (lf 1319071) (lf 9297978751853001097240) (lf 1319071) (lf 1319071)) (node (lf 5302198343) (lf 74772361216008) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 129749620326412) (lf 16577798375) (lf 16577798375)) (lf 3539287)) (node (node (lf 57727649128457) (lf 954849990474891294) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858300559) (lf 1004393987374891044) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958095) (lf 828752495148138532) (lf 1958095) (lf 1958095)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 155655) (lf 878304192119652376) (lf 155655) (lf 155655)) (node (lf 101716168335497) (lf 9371954882630858309662) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125265038) (lf 1004403882979688484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040927441) (lf 1044925280483147812) (lf 16040927441) (lf 16040927441))) (node (node (lf 7379454313395251101828) (lf 1135019267223158860) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369121227708629008) (lf 900814491527741484) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9076798002143725928598) (lf 134154579509308) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389566573) (lf 1071964470836232252) (lf 8389566573) (lf 8389566573))) (node (node (lf 14295408787) (lf 8264979093723850162192) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487963) (lf 8265060189303468556360) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843423) (lf 8707800026287440527368) (lf 1843423) (lf 1843423)) (lf 3227941)) (node (node (lf 1319065) (lf 7822257240352062128152) (lf 1319065) (lf 1319065)) (node (lf 13893165191) (lf 1004417075240370184) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1099005860212703244) (lf 15503777959) (lf 15503777959)) (lf 3318163))) (node (node (node (lf 872488965) (lf 918841536971112478) (lf 872488965) (lf 872488965)) (node (lf 12550774955) (lf 819747499211669544) (lf 12550774955) (lf 12550774955)) (node (lf 14027448521) (lf 1004410480183771174) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 1044926379994775590) (lf 2007157) (lf 2007157))) (node (node (lf 9887652990688889487364) (lf 138549404860536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416606357) (lf 9298113870836938735660) (lf 12416606357) (lf 12416606357)) (node (lf 15101272217) (lf 936823494652559368) (lf 15101272217) (lf 15101272217)) (lf 115457101795695841518534718)) (node (node (lf 31337759285257) (lf 7822347307946563190800) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 8265096220299510841420) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 10737909772) (lf 827427) (lf 827427)) (lf 3162419)) (node (node (lf 1351717) (lf 8265096191712208519192) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 14965669900) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 882783596854083598) (lf 7449976939) (lf 7449976939)) (lf 3244397))) (node (node (node (lf 882795696851320965) (lf 1008900880973791267) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59926403964941) (lf 9298059825442386935848) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 1071979318270083114) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 828755793951522858) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 6198817656675055681552) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 9371864823832450269238) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827019) (lf 8560027915313891016712) (lf 1827019) (lf 1827019)) (lf 3285391)) (node (node (lf 7969822186296669536392) (lf 6346391613663047041048) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325179) (lf 1144027563506466894) (lf 17114325179) (lf 17114325179)) (node (lf 8929278100447367282850) (lf 801734195516096524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 9297915704756752678942) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 134155384815628) (lf 13893214411) (lf 13893214411)) (node (lf 13429788191944442740780) (lf 90170691387428) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3252619))) (node (node (node (lf 22541129293831) (lf 927848738104918074) (lf 22541129293831) (lf 22541129293831)) (node (lf 12819194023) (lf 9372080988917983051816) (lf 12819194023) (lf 12819194023)) (node (lf 974919) (lf 1004407182856798264) (lf 974919) (lf 974919)) (node (lf 2056315) (lf 127550328635440) (lf 2056315) (lf 2056315))) (node (node (lf 114358941237384) (lf 756683910288834576) (lf 114358941237384) (lf 114358941237384)) (node (lf 1515577) (lf 9371846811632964010042) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 7674647250169005228040) (lf 8389369933) (lf 8389369933)) (lf 3178773)) (node (node (lf 1302559) (lf 9371702677753190219800) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 1004380791356112904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 130849266073612) (lf 15906676901) (lf 15906676901)) (lf 3408207)) (node (node (lf 31338833174537) (lf 837756400163045406) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472298815690) (lf 1044957719029415956) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1957999) (lf 129753110380604) (lf 1957999) (lf 1957999)) (lf 878288798419763216)))) (node (node (node (node (lf 1138821) (lf 1008895936929988632) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 6715389554328785485864) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412365) (lf 1044957720103157796) (lf 53331750412365) (lf 53331750412365)) (node (lf 15973843152) (lf 828752495416639524) (lf 15973843152) (lf 15973843152))) (node (node (lf 1138699) (lf 1008919579315667022) (lf 1138699) (lf 1138699)) (node (lf 167129056083984) (lf 7822338316140471222316) (lf 167129056083984) (lf 167129056083984)) (node (lf 8120901717) (lf 1099000917376532542) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366077) (lf 9003074061943710777406) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295441557) (lf 7527172381168909221904) (lf 14295441557) (lf 14295441557)) (node (lf 138001528610987) (lf 927851482454802504) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843297) (lf 9003074032256896827400) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 10805780625) (lf 9371783742546483036184) (lf 10805780625) (lf 10805780625)) (node (lf 40136939708425) (lf 1099000913752653832) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004648) (lf 882793497424855054) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473761))) (node (node (node (lf 1409392645) (lf 1008913529518686238) (lf 1409392645) (lf 1409392645)) (node (lf 15772115115) (lf 7527109343968265453608) (lf 15772115115) (lf 15772115115)) (node (lf 15101206733) (lf 1099000915765919782) (lf 15101206733) (lf 15101206733)) (node (lf 13724936101522781798484) (lf 936839987327369254) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9887797121270329483268) (lf 1144052854756982908) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16443138197) (lf 9371954890327439704108) (lf 16443138197) (lf 16443138197)) (node (lf 761939) (lf 666607515668217864) (lf 761939) (lf 761939)) (lf 1148555359906676926)) (node (node (lf 84628054252196339615170568) (lf 9371873810140984098832) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216672799) (lf 1008918474770874444) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 828752495148040204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 1008889887468552216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013001) (lf 5570527244) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846266603) (lf 1071934784022216718) (lf 16846266603) (lf 16846266603)) (lf 3211631))) (node (node (node (lf 4764803079) (lf 94568939716652) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 9298077839840896450600) (lf 33538393350157) (lf 33538393350157)) (node (lf 102762974726248130400632852) (lf 14160461872) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 1044928579018129450) (lf 17114783975) (lf 17114783975))) (node (node (lf 26939175854089) (lf 8264852992934283558928) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638307680295) (lf 9371873831031705026614) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056403) (lf 7674593206973476683784) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 1269907) (lf 711652312061558808) (lf 1269907) (lf 1269907)) (node (lf 1556664) (lf 9371954912317672259668) (lf 1556664) (lf 1556664)) (node (lf 7852630117) (lf 882798990016725004) (lf 7852630117) (lf 7852630117)) (lf 3260741)) (node (node (lf 127004935774343) (lf 7822194193255813709854) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893197963) (lf 950352989393338382) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639757) (lf 93469226172458) (lf 139104127639757) (lf 139104127639757)) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 107214866939962) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583339) (lf 8264961094718503436332) (lf 16040583339) (lf 16040583339)) (node (lf 1827033) (lf 1062972119954849848) (lf 1827033) (lf 1827033)) (node (lf 17114833147) (lf 1062953972912341040) (lf 17114833147) (lf 17114833147))) (node (node (lf 3422724115) (lf 7822194185559232315408) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 927843785873408058) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843421) (lf 855758700152324104) (lf 1843421) (lf 1843421)) (lf 3408153)) (node (node (lf 10551960982613777367054) (lf 7822194189957278826520) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377247941) (lf 1004393985495842824) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1044936275599491084) (lf 1892455) (lf 1892455)) (lf 3375445)) (node (node (lf 26940786647049) (lf 9371846796239801221150) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523139655) (lf 122606956314666) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 747687701318516772) (lf 16040943823) (lf 16040943823)) (lf 954852740864573456)))) (node (node (node (node (lf 1204359) (lf 107212585238552) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468516) (lf 7600833269868454576168) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750412305) (lf 950352991003951142) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 1044925280483246116) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403045515) (lf 1144027568137027662) (lf 10403045515) (lf 10403045515)) (node (lf 11289668611578869858322) (lf 9371864818334892130348) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510288921) (lf 1071986468652433516) (lf 6510288921) (lf 6510288921)) (lf 139105000128748)) (node (node (lf 14295408773) (lf 900799098364952592) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078618) (lf 9298167929425630068808) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714764496) (lf 765693303332175884) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244331)) (node (node (lf 303139) (lf 9371846792941266337816) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 14966587404) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 738668407435853838) (lf 15638257865) (lf 15638257865)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 774711505823563816) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350187) (lf 837761897721184296) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027399313) (lf 950360687853895722) (lf 14027399313) (lf 14027399313)) (node (lf 16443662549) (lf 801734195516145706) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956875) (lf 7379382255796850196496) (lf 9731956875) (lf 9731956875)) (node (lf 16443023509) (lf 8264979114614571089974) (lf 16443023509) (lf 16443023509)) (node (lf 679963) (lf 882793497022201864) (lf 679963) (lf 679963)) (lf 8523817057)) (node (node (lf 101715631349911) (lf 9371900831738748370960) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325179) (lf 1144026463994839116) (lf 17114325179) (lf 17114325179)) (node (lf 1876163) (lf 1044925280483049484) (lf 1876163) (lf 1876163)) (lf 3309881)) (node (node (lf 15369314469) (lf 1143997876692516888) (lf 15369314469) (lf 15369314469)) (node (lf 7969930299079227113608) (lf 116011227922444) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 765693303735009300) (lf 16846250155) (lf 16846250155)) (lf 3342703))) (node (node (node (lf 9597689991) (lf 1144008874291871788) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723173) (lf 9298086847040151207976) (lf 59927477723173) (lf 59927477723173)) (node (lf 8117540287063797563540) (lf 129757338239024) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147497) (lf 97860561813552) (lf 8121147497) (lf 8121147497))) (node (node (lf 44531361882121) (lf 6346436645261274316816) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730988573316399126) (lf 9371954895824997842998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056347) (lf 7674611221371986198536) (lf 2056347) (lf 2056347)) (lf 3178765)) (node (node (lf 10805797013) (lf 6862945483724127797272) (lf 10805797013) (lf 10805797013)) (node (lf 565315) (lf 1135030259722158176) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 97859890708492) (lf 7852564517) (lf 7852564517)) (lf 3408201)) (node (node (lf 1384489) (lf 9371720695450234617886) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 116008006680590) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 10737909808) (lf 15906676909) (lf 15906676909)) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 1144021520219095098) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040386703) (lf 7379535393577343860780) (lf 16040386703) (lf 16040386703)) (node (lf 1728711) (lf 122608700391484) (lf 1728711) (lf 1728711)) (node (lf 17114816755) (lf 1044932977064640562) (lf 17114816755) (lf 17114816755))) (node (node (lf 7748434236364146507923) (lf 9371720687753653223440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 9298113878533520130106) (lf 12416639145) (lf 12416639145)) (node (lf 16980353229) (lf 1062924286098374664) (lf 16980353229) (lf 16980353229)) (lf 3522841)) (node (node (lf 8191210140627843104910) (lf 9371720692151699734552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 122604673695752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 107756703416332) (lf 7449927719) (lf 7449927719)) (lf 3359063)) (node (node (lf 57727112224777) (lf 9371864810638310735902) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 104464342736958) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958119) (lf 765702099828031524) (lf 1958119) (lf 1958119)) (lf 89619862323216)))) (node (node (node (node (lf 1597579) (lf 1144021517937393688) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 9297933724652820332584) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 53331750363153) (lf 1004403883113906214) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846348531) (lf 765703199339659302) (lf 16846348531) (lf 16846348531))) (node (node (lf 909820593553129611) (lf 123156242038880) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16308953267) (lf 9298086849239174463532) (lf 16308953267) (lf 16308953267)) (node (lf 15101272277) (lf 765686706262343688) (lf 15101272277) (lf 15101272277)) (lf 139104597410012)) (node (node (lf 10671562903) (lf 8265060158517142978576) (lf 10671562903) (lf 10671562903)) (node (lf 173726931304492) (lf 9372081006510169096264) (lf 173726931304492) (lf 173726931304492)) (node (lf 1013431976446263456) (lf 90170691190796) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211569)) (node (node (lf 1351843) (lf 9371864807339775852568) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485861384) (lf 122606686879756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108474212521) (lf 78069352497166) (lf 128108474212521) (lf 128108474212521)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 1008898686447255592) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 7600959370658021179432) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 1004407181917274154) (lf 1745107) (lf 1745107)) (node (lf 16443547861) (lf 1044928579018031146) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671480971) (lf 8264825971336519286800) (lf 10671480971) (lf 10671480971)) (node (lf 134152365310100) (lf 9298059833138968330294) (lf 134152365310100) (lf 134152365310100)) (node (lf 1810643) (lf 6125057697579801018376) (lf 1810643) (lf 1810643)) (lf 3187075)) (node (node (lf 101715631349897) (lf 1134986279257047056) (lf 101715631349897) (lf 101715631349897)) (node (lf 2089151) (lf 1008919574282502222) (lf 2089151) (lf 2089151)) (node (lf 1990891) (lf 765703198936973324) (lf 1990891) (lf 1990891)) (lf 3195197)) (node (node (lf 1368103) (lf 6862945487022662680606) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 122609505796108) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 1062930883168141332) (lf 68726792233005) (lf 68726792233005)) (lf 3228021))) (node (node (node (lf 11208351879) (lf 107214598504502) (lf 11208351879) (lf 11208351879)) (node (lf 11611226276) (lf 9298167911833444024360) (lf 11611226276) (lf 11611226276)) (node (lf 778329) (lf 1004407182454145074) (lf 778329) (lf 778329)) (node (lf 8121131065) (lf 1098979471933243440) (lf 8121131065) (lf 8121131065))) (node (node (lf 88520417992841) (lf 7527028265980833103888) (lf 88520417992841) (lf 88520417992841)) (node (lf 9076653869361651925142) (lf 7527172404258653405242) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 936823494652854280) (lf 6510321741) (lf 6510321741)) (lf 3326221)) (node (node (lf 120957017735316) (lf 7822176175558769311768) (lf 120957017735316) (lf 120957017735316)) (node (lf 1613893) (lf 122606955683882) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 107756703318028) (lf 15638241477) (lf 15638241477)) (lf 3391821)) (node (node (lf 57727112241189) (lf 7379535385880762466334) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114897932) (lf 1071979316391034894) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 1044936279357980728) (lf 139104127590605) (lf 139104127590605)) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 109964249989192) (lf 110511187435657) (lf 110511187435657)) (node (lf 130853293572238) (lf 9371783753541599313964) (lf 130853293572238) (lf 130853293572238)) (node (lf 2023647) (lf 127558314950716) (lf 2023647) (lf 2023647)) (node (lf 16846250171) (lf 1071957873766400056) (lf 16846250171) (lf 16846250171))) (node (node (lf 1243006692703223812) (lf 9297978747454954586128) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1531963) (lf 1135009369001230394) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 7674728314962298044424) (lf 794719) (lf 794719)) (lf 3473695)) (node (node (lf 15100813471) (lf 9371765728147973521432) (lf 15100813471) (lf 15100813471)) (node (lf 13893181639) (lf 122604673794056) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 130849266171916) (lf 15638257863) (lf 15638257863)) (lf 3359067)) (node (node (lf 57728185999369) (lf 9298113863140357341214) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967695) (lf 950352990869733412) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718443) (lf 90163980402724) (lf 17114718443) (lf 17114718443)) (lf 1144003925214478352))))))
set_option maxRecDepth 524288 in
private def p23039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66c0eb87130e2a1afc36187310e1a0bc40e0800507d6339c156865f1a1518c62da8ceb0a52333c2bb8d09059633f466b819b06f218c435f871304460254775463199d6333c1638ce719e60ab4685873d06f218c2047c08f0e261afc39e8ed319ce0ab41bc86c6811f3ba404785b5199e335c0cd8379015a075c10f82231daa14a42d58cfd1d663424775c27919593ba67698ce706f21c2c35f873d055a1b1a769c08f0b6a335c0cd83791da61c343618715043e3b7e1828cf29da7023c1f585b5199e335c0cd8379015a075c66f81c31d660b3c6568cfd04f234242d582230f4f3aec38943eb8b6a333c66b819b06f202b40eb85290a5615d41118d050e2a1c5c10786c30d8a33ac386872b058e0fac0e046bd8d7a002a2daced319fa1e9c0cc8ed319fa16d46758379015a075c66f826d195a3b7c3674ebb8d7e3aea769ced30d7e1c2c2da8ceb015a075c3e08ccf040a09ac3084ed98d120c82769c379015a075c66f8ebb8e3a0a223f5c0cb050d1f0e0cc82c705311b3e3e0805119fa1f0c0e246c18e161f5c38e82868b6b1b3c2da86c08d9f02b410786c10b661832360ccf30d9e0a94673830119fa0ac465880ef015a06cc17f820f1a0a0804667857503320de40eb8cdf033e08c446c826d011e1c3465680e7194e1b0c02880cb0fd600bc360800a8d9f1b3c75d8ed2997305cc65c4ed3815a0804667819905660ac46858cb10c2e03bc14e4ebb815a075c1008ccf041e34142ba87290d861c3446cc19903860714167805119fa09b4656437986f2337a3e1c57704de34223e0c1990596070c0e0857700a234241388cac8f4f099c66746e98f8e1e9a36ecedd051d02b666f80ad06f3329c1278cf2815b33cc3748d0b015a0de4012804519fe010465886890db91bde3eb87268dbb11242aa8ceb0dba1cfc07786ce8dbb185c367c2a519cd1a5e36786f686f302b46758cf30dd2342c34b8cb10dba341c2a7868f054a339c30b80ef0f82329c01783250e7e1d143d583788f83158430947bf89a60f9a39fc62f02021b243e143798dba1a5c65886e91a16111c2248cff06b20de41e98ee88dbb1a5c65880ad19d633cc3748d0b033e159c0de825d054a335c673819b060a185c077829d1db21cac3e387168d2f02b41588cea8a4f1a5c261869e815b1ba46858ca70f8202b429185270aaa33fc75c825d19ae024c11187130d7e1cf4363ccf31a1618c63448324815b33cc3748d0b0d121f042b38ca719e61ba468588d90c621cfc12e82ab19ae32c40cd8093005e0c9439e87410e861afc36286c70e261efc36e8223015a14b41e9862f088e112467f8a8f86b20de2318ccf30dd2342c022804119fe32c422483250e821b143df865f0c61236617386e919ce236439f8041057923660ce87c119e609747698cd68f831f04022835919e61ba46858d070d1e2a3c0dd854f1d760f4c1bc8ecb088e128477582ab19ce185c46c862e9dd72e1475e4ebb99e61ba46858d070d1e153c1928ebb0e853ba63748d0b19e6341c347854f0b8d1f0667986e91a16341c347854f194e33fc1ec87c11d771b1c3d485c68f8333fc6538d070dd2342c2a78cf30d1e3aec65882ab19ce185c3e0862b8cbe18aa773c35706ce18bc3a7c74f1dc71ed43e04ebb87b200cc1ab868f0a9e112419283671d761d02547ccf30dd2342c75c873f19fe01046588449151d3b4e1828ed91d9a0c8246cc7bf0d8a1d04192473f833e06f42b085670c251ba66798ca711b2337c15b82b3055a32c46758ce7005e0674077831f0e7a1cfc3a086bf0d861b14393871f0dd23b4c14482e901fd23667718ca719be0acc1568ceb19ce0c0467e826d04ce32b40738ccf01960784163833911b13b963ec871e9dc7335c0cd82ad19ce33cc65383051d9d1b5e36b82228f571b343d54ee18fae1c2a2d8c6c50e1d16be2d785b109b13b6676c8cde9dbf0a2476ec70b0fae1c7276cced9194d3b6e1c585929db3024c11c821e9daf1f6438a4ed5860633ca769c0ef052d3b460a983169d9f024c121831f043e3b36763873c9d970d64022856d06e93b2638586bf0f2e163a375c19903851b2636486ea951f329c67f8b851a0e0f941ec825b151e13d422d4ec78fae1c4a762c70d0fb21ca2761c19d000e012414d82c303a90fae003829a87cb0fac26083e49d833a8c0b14ebf89423af627a84588daf1b5c3894ebb8f8e1d3236bc6bf0dad3ae60cf80450ada06f275bc7c70e0d154e2a9803503613ad62dc809d04611b5e36b80ac9d67066c02881c49d631f7c37c4eaf8ad20dc2756c46b0dfa1f3c3bc4eab809a15d40e24ea988de11b40a8809d09b13a9e30e855d0c813a762fa85468fa3141c28a86ab09a610023adc7d10a331ee43ad44358a0e129421a8518976f0a9c0b2467f83ca076466343ab8a123a721d0c3ab0742121a33ecbb71772121a30fc48709b2187c2a386790ca50efe33f867d0a8d0ee61df847107713a961ac84530ad20de2751c14f02a2008a750c78b0b2b1f743b845938b2a14842c943cf879e102274fc22706313a761bf84069d3719ec3574e99878e0f8274bccc919b207a46704e9589f605923b6c1310bc31be43ef86ec862b1d2c3ec876c86270c5426b83128bbf16a42e145cf8b9e177c2a345d18ba217842a344ad82aa05d222fc43d08be12b42274e93829a05d2748c11d02d5) (ReplayFast.packedGroup 6 0x1a6a084c2a9062d040e0848103004514863ee87da87430e7c1c1c77106f31f743ab431f889e04b414cc7710fba1bba110c7710fba1bea0e1c57b0d550706276851a835f125c2894039807206ba0d8c4a109ea115a0d4c4f106d2115a004c0730e161f5c36840078b0e161424340038a9219742c74001811e331466f87c30532337c0e18ce7011e33140cb8001000e333c0018d0503e21c3438187d70e261c9c0d4829d00121afc0d841a999be023c66280031a0a07c438687030fae1c4c0038ccf00020a640cb852d044206c2001c379038233ac14c81a919620c7c00141b199ae09a476740038386339c0478cc5032e0e8414e80030362155c1c143a18386339c30b8383856a342a18fccf305320c7c39541a986f20a640d48cfd0386339c0478cc5032e00d407785530362341c29085230a4a0a7439687b50f66180c1d08d0886f333cc14c86c48383337c0478cc503da0702165c7910de90706398870c800f337c0478cc503b2070c67381a919fa0b3c14c81970e1a1c0c3eb870b0e4e0704003829680030a6466f81a919fa070c673808f198a065c1658cad0002333c13b82691a12335c2d58221045f1c543ec871f0519000616781d9050e1c843e3822f00010b2e66f81a919fa070c673808f198a065c1658ccf059e076402882871dba0702165c29919be06a467e81c319ce023c66283791a1209ac66b80950d7e1c543ec871f05950de60cb86a5051a1c8438e87c70fae1c1c39587ad06f206c4001829d0a5a14ac2f443798a42148c2f442cb851a337a14cc1a919fa070c14c8ce6845f14940cb822e85330c04679422f8e560a620d4c08f198a08bc66b8383035108be117808f198a099c66f81d9199d06a6117808f198a065c0d487c70e2e337c0ec8ccf04ea09cc3e841a983521c1c0478cc5032e1e6a0d4c72b0386339c0478cc5032e14940d48cb101de3b7c14e41a9811e33142ab8d0b0ab233fc11781a90a46065c0218ea507a6329c04986d6845f023c6628197045e333c133827504e6337c66b8d09195a08d43d387170f8e1c1c3864001832e1c1c38781af00020702117c2cb045e335c0478cc50e1a1c243818cad0fae09e436c8d08859708bc66b808f07063312117c1c319ce023c662826f19be34242bb88d90e161f5c38187c30e19070e0478cc5032e08bc6758cdf03da0de465c87030fae1c2c7628ccf038633f47698cd704da1b3c65641c39d8a333c1bc8cb90e061f5c389870b045e33ac0478cc519be07b40cb82cb0f82070c0e08cd70a521b1a762ced319ae09a46568ca7045e33ac0478cc519be07b47624ed3845e33ac66f808f198a07b411a873119713b3e65680cb194d3b1612580cb19720a1c75dcee50e0932e61178ceb011e331466f81ed0e192e1e331858e970b026c26c479b8f3606c236cc5ab0db11f466848cad0f4f16ac3a8470d811e33140cb87a68e1301440cb870d038a148429481ad0e121d42386c1970e161c343eb87d90e061c540d685230ea11e9e3d381aa8f8b11c423987d08e871ed43a14751812a088a36cc5770db11cf627d86988e5313cc34c47099d8e1c0a366cec704450e8635285e8870708fc65342d98706008a117c1a5011e33140cb8b85170e337c39e81d703b207c46678d0505b216040ea8015002e018411782a3054e0aa429a853f0c4232c468586cd006a155c0d887090b461e1c1c583a10ea233fc1b2c35708920d92117ccdf011e331439e81d9199e075c16c81a503e234142c081d500be32b400c819705fe0a8415382a9196233cc68580350aae1f141248cd7036208bc38385470f8e156c3a087291a0d1f160cb8235012a087c38b87c70e0e06c23e1c24b194d1e9e0478cc50f3700c4653473d854e32c40478cc5032e337c6798249006a06ac398c7050fb21c7c14440a78122032c053472985fe33cc34783208d9b023c6628233046a08c466b46c58e0e0c7e3e38741063d1afe0cb8235043d0fae2e685468403010c75240ad8d9a1f12047c08f07d614a429180ad040a34141008ceb06f2075c66f85b585121c8436286630f36163a1f5c0ad011e081468286bf0ae234241f585b519f91afe67980ad011e0814682820119d60de40eb8cdf0d7e0ab468585490cc20a242c787210d871f1c3cd45b584ea023a1f5c5b519ae3b541f546bf8b6a335c673830507d702b466f85b519ae066c1bc81d70f4e0882047c3eb054a023a181c19b06063b3a047cccf015a0fac1078d050aea16d466b819b03ae339c39487150d861c340e18eb3059e32b467e808f0b5609e4684408f99ce333c05681d70b6a335c0cd83eb041e34142ba87290e2a1b0c38681c3059e33f47598cad038a01243d787130d7e1c74047837919be09e4684828b0bd6031c1f68cb901891ca666780ad07d6083c68285750b6a335c1bc81d71dbe066c110821f0a5a001400481c51d8a0a721f5c5b5199e335c0cd8379015a075c67583eb0e62339c16381c30e1a1b0c38a872919e60c143e1852d04411cc61f585b5199e335c1bc80ad03ae33cc1568d0b0e62341c2d4868f0db21afc39e83248e6302b410d86031a12337c2da80ad06f2075c66b8ccf07d616ac75d86d983361c2c38981c50d8f001411146318fb21b621f5cccf0aee342429485b519ae066c1bc83eb0442088c76a80951dd633f21f5cceb0c6202b466785b519ae)) (q (ReplayFast.packedGroup 6 0x3bd608a81629de7015c0424ef182323bbe05987ac9ddb19ec3564eeb8ed61bfa3dfccc509b119362ec87bf0a490a7e326829f0c493ba6235851907393b9e1e685ef08013b9627787c29dbf0e7c1c1c38308951da637e87690f593b5646c86aa9da70dfc2014ec387960f8a755c11b05da04c274ec37d07ed1df62c7877d0f31342e07c81628fc71764309477387b61d8e3b1877286f30e641bc83da8fbf129428f47dd878e10023ecc4ef0a391f5e25c83f68f8305343e047cf82a6057a3e6c66f0d5d1f1e27a81150c7a1c540b146bd8d7a1b9a3dec66f0d550fd61e183f4836f06dc0da8a8e8f7313a428d470f85d21c3a3dbc03b007e115a3dac3db07ea1d943ae47ad8a02342a3d2c5ad1d391e862aa8ee68f2b06847614707884e1c1a203c509080d1c9e27f87268073156401c475183321d4233fc1e30cfd0a760f58eaa82db14140b6429b833a0a6a14bc19d0539088e0ce8296838b06640e241c9833207220cdc19b0445087e0cd821e844b066c112436386ae0d8a1b3c35706cd114621e8450835b065c0d643f78a020fda227c43d089d112e21e844a82e314140b841698a0a05a20b7c50502dd1a9e28186a687f714041fd43f58a020fd21fcc50107f106ae0cb81aa8da71f1c36947338f8e1cca3bec7d90ef91e4e3ec87bc8e971f643a547058fb21c123c3c7d90f491d8e3dc87628dcb1ee437245df8f9e177a3c2c7cf0f991b363ee86cc8ebf1f743af47798fbe1de23a3c7470f6d1e0e3a387a08ea71d1c3a946d58f0e1b523c0c7b50fc51cd63da87348a5f1f5c29746bd8fae1af23bfc7d70f591b863eb86e08a5f1e4c297477d8f2a14ba25dc78509751dee3c184ba8ef31dfc25d46cd8f0212ea235c77b08d51b2e3be846a8bbf1de4235400b8d96002a2d4c2450b52066c34585df0d9a1e8a767c575038f06640e34ec5823a05ae282816a9d7f125c289c4ff0a25115625084f108a9070e28581c29d7b19bc50a41b1887e06c23d3c19b0f4d3a6e2858e9a879f14241e7437186b20dc21bbc35906ed1896221862481ef111407b41bd833e06f20eac1a103a91476283851c8a37141c28d45178a0e145a22dc43f08b5115e21f845687a30d741e8437386b20dca1bac35906e9100e28484028a3f141c28f438986b60e22118c1a30461101628484048803142420044098a121022355c50b0d551abe28586ae854706941514e938a1a3a4a0bac50d02e905de28681768d5b142c35646b18a161ac275ac1a31d693abe27787578a0e062c3ab4ea5807e0f8a0bcc50d02f10d2628585fb06921ac274bc14b064e337a748c4c309ae058a685c16909720fda387c11b035f125c27f81310e1e06ba368c1190da11a7e34f8cc49a13038c0454d0782360b520e1c64f0385341634f8cff0d35116627a843f022a116267fc5c911b133f62be85a28d3f174c31d869e99d732946a181eb1af5339e1d284868e9b1714374c6e90e990de61bc875e99bf141408c816a99af0e8c0454ccf8de204c2662c6730ce2151a3acc7cf0eb132f62e98cb0997301bc4764cb18b92151a656c4ed0f85070628381c08e571f1c3954ca78b1619923aac7650ea9113621e844c94430df41ce4a1d8cea287250fc55b0a8d04b608c812c943b0d1c50a4a1b80d204c250cc505065e3a42383c37f0e0d285e1ce85190de51d963ef8764826701a4036896a825304cc2318128942b142c50a4455887e11520d4c43f035128562fd86ae9427389c0ff8e96937718dc2a346d79376063436b470d822e1c3236bc35306721b5a4ddc9bb1435284626184c5062d116631e8458906f141c41b4a0f9d4605724ddc6d7143a1ae435b8a1f14422556285866f0ca20cec35648d7887e3afa39dc7dd0e7520e621e8361089520de253851a8bff17fc46c477789f6054c3848771856a057a36bca1d10721b5c50f86b91436141c277818d0a3a146c21c87c3085e127c25388d70116284c50a8a1912aa01ac1b08629196e3abc65e46d7943a283c32384fb0dae286c283818d0a3a07042398489094a127c2538a131432255421e811b05da1dc4510866f0d36181435547718a0e140c3b888d700d610a40988a170dda0df437cc7df0eee11aa36bc4fb141e287441b8839092a1adc510850b0cde1a6434d85630bb2172450a84df0dae26ec46c86f90d5a052c19b8a1091b3192c32785468daf05f428586d70682121435647db85260b423e8c43f1d791f0e2838433094a145a3e0c4fb02bd1dae3dc876a8f6713e42ec879b88620f9a3c8c06b02611ca631e87288df3141450e86b90d6e287c510866f0d561ab42fc8327142e3a4437c87df0f12144c207852514291dc650e86b3143e13b43abc4390a391c5e1a0850d0cf61c5c356474986620d32397c44309b1101e21584068e5b11a409544ad8a1a12b2393c493083e144a38bc47f090a12b619a84ac8e031d24380471589ae1a62389c7cf0e5d1c3e3c686f18f9e1bc2386c10700451c2e27d87098cea1a62383c5f908011bd6285834102ea135c35646d982360ca436846d78a160d04749452d8a5a1be2368c49709fe052c046816a8d9f19e433b85468d8f10fc27884588d8b10fc22c445586d2115235fc43f08a902362f0812c8117022c006808c8b0f19bc27686988b0b13ec34d45538bda17cc2a3452d8fbe1e2218fc491087a0c7a292c4f70bb2) (q (ReplayFast.packedGroup 6 0x168479c43ff8c260ffc3054fa18082011422b4f9f89ea1afa7c9c4251f253e760a981628fc710b43f142d3833206741694f6d9eda1e2a25ac6ff0ed61bf428280b306fa177c25a83f69f37054c0b045d18ba21a6a262c4c3098a0c627ccc5a107793e5e2fd86b10d5e11cc32784c308ae1b142b486ce835312840d44f95829a05820b2c8d90d61056e0ad84c502c93e4e2fc83c70c2210042cc859d09063d1a2ffc6ad0bfe1aba7c8c41f071d3e3e21385f90c213e362d086109f1705540bb4f898d6a26da3e0c17d0f813e1e19a81768f3f06241a946d58daa1e7a7c2cb4f0d662d327c1c3c307f13e065a686b716a93dfe2ed869a9ec7046c7b1448f891e12644c846f59df6146c23984750de93bee26284c306823bec1a086ac9ebb17ec30544eb89d63d72774c50106fa3ba228cc51908d53df624e806b1d553dee24e80651d553de603283b69d8b0df475643df89c60d841ef408d823a02347624f7586fa3de2721ceb70db537de323864515b91f2e3e58b030d6e2bea3e5c6b30d722bf23e4c32b065e279a11ac7c9046a1f2c71d82551a8908d611a824b0492352a3e5c23d047e356a3e4c7c91bfe34b41218df68f931f24695824f1bf11f2611c82371a611dd67368d690486390a1c8c4951ee903ee21e80fb0ede1dd42ca86f90d2e1f2c09783910cc9117e55b86b71579114608c808d19bd0e3e03581ae81f710f422f8451071e04bc37686970df21f5407d438f871e0e5437c87c90cc93de60358f009eef047408d894e9eeb123c24e89a69ee715fc2be84869edf3dbc2014f719352125c5a54f6f84f210027b6c75f07b92a7e2ae8a9e9ed72b444ff832f16a93da65ae832f141111361b0844c9ecf19143238ad69ecb250c35b893a9ec704644ed4f61885214727afc3331d3d3d76217851c9eb3063428e4ed79dae1c7a79cc37f084e0ef20d8c1531e71044e1b6811303613d5e31d85268c9b13b4217864c9eab176474c4f438d6625ca79ec5f90fb93cc62968f4c9e5f13dc2ec83e0997301a465c43318662013a794c43101cd3c862f08f109e3f158c46c4aa7801e021254fc55b0a4d002e0c6800a8ddf17f4308400b80162a543774a978672013a54ac2f51ea11bbe0be8f230ae61bbc4b88f2113a229bc55781190c920cbc55582ed0fa629e478286fd0de21c4c50d8eab05aa1b5c032806b037e0bec54288f58b42086a377c6ef109725dc35b89728ddf1bbc55486b715491bbe37788f50fa62a5426e84fb1e9a212c20585250bb2134c29383e10c4e0d7c225876f1d623d0c35b8a751e2229fa54ac1190f121e3475886f11e862a541a7832719be052c35b8a7e94370bbc50d4a9585ce0bec79e813091eb3cc435b8f2e8fa719d438583330fa5212e7a6841d108f2a5c35b8a928fa7054c18b82a91e9d1bbe79386b71e5115ce19f8ebc878b0d7426c42f785ee0f121c6c56b0c81002e005838d078b2ab455786b315550e3600582f785ee2ad435b8ab086930bec10d42f78d721ad4559400b80160b2e328834881fb17ec358404f85ee0d3a005c00b12e225d435c8972801705f400589d113aa1ae4798400b9e46141408c800b009e2a8c7908aad14de2a14555843d09ca0bb4323806b0c5204c437686ef05961be42ca87d3089603ee1c68664809f002c08c8f23009e2a9c78f8aa5150629b427080fa809f04640c484dd11ea3d4c0278a8914e62ac407dc41f00d60bb40d7404f9eaa107c35c8a8680170464282850b1e460e2c54a884710962a8c7908aad14de2aac21e84e505da191c314831f01fa03ec7a98a79029619ac78886fb0dfa165436687850de2177c22583c10cca04c402787070a9615cc0348a9b0b220f143c1800a952b2a5455386b915492a56285818911ea3d4c7ab8a7d14e63c4475887891e9a107420b8a95153e0f1c3834f5782323d5420584171eae3d6436b4f5780d23d5c17782e914e13d6e193834e9eb3168430885f90d722a727abc1310d721bb47588f429eab3d343c48eb10d723d0a7a9c3370bf63a6a7a8c339069d3d3e199834e9e9b13742894f4b8bf210027a4c5f90d613d1e36786aa9e8b0ca40a587891d623b127a1cf3114e229ec0a5832919bd23d647a86b91e4d3d062b18f3f8b5a151a79ec0690dad3cee03482ef035d167e2cf836b07693cde0078f369e7319ec18b4f3789f23b02787c0b31e1e0fe279ac14b02d13cce0b4814902c53cc60be89d29e5f05f44eb4f2d816605a2795c4f909b13c160a58f049e53062447b4f27831223ca792c00d03a93c8e791896f092e2a8a791c491091625c2790c18911e11c3e034870e9e3f06244774e9d8aca0dd23adc75b0cc91d8e0598e9c87bf112c3b183de9e3b19ac3bc4f139e2605a278dc37f080133fe2e98cfe9e0f13ec7834179816605b2060c37d07e902fe0bc80bf0182008a777c37d1ddd3a662128e989e3314b4289456d8ada2a3a78bc41d0a253a9e15c8ea705811e3e3b5878e9e2b11342ca878b0a253c4e23483f69e230ca40a58ec49e1f12e40b447b9893e1ee2786c05b042d3c2e33a869a9e13120c2044f078c4e1a621d0c36109c60e842264f05865a337a781c4fb02c13c0608c80b302563bfe37887689dfb13bc0b04efb890a05d2769c4271da51f7e21987de9df30df405987690eb20e72396c39f073a11243964ef7894a146a667cccf0ed1) (ReplayFast.packedGroup 6 0x311c144871d0dc21c8436986c30e560c1c19c83270a1614341a58c3905be02d44e48a2b059201c205ac233035a00d412f81b3064e0ce426484cb1ebe155c18d8305060e0a2439086c304c60d2c16f8c390de6311c38e86e10da61ccc39585070a1a1a8c05a89c30d6e271205ac3050a0e01c44df8a2480e32d7c27e811d1e220a5416386fd183209cc2c0879517a2075404880cb00b602d45b983f3004e01cc038849b0bbd0b7e61c8b5f09fa142c2868c430cc60b7c52a89c5144e29947b185930936337c3248ec48de7180c13c827518862f4460c80cb1fa10c6e18d87430e460a222abcc511866024c2ab8c4b060a087c766831b8a16141c51a8a3b0d6a0c820d6c035046608a437981ad03661c0a0d6c6f3045200d411984cb097a06b418d8c530e621c1218dc34b04da099c1378bc917d62fec18d8bf0835b1bcc1148035046606b4381c7eb1806314c3818fd88fd7288c382c5090a1a30347ec87050e3e1fac1438bdb018e035406280571701288e136826704de2ee4511828917fa1c8475b8fd89773304c5ef8fd91d761faa511c2890e423adc2d88fd917262f2a0d6c6f3006a08cc12e834f04da099c13784c9097a1a6c0d68c5118ae1a2c5d541ad897a132434d81ad17ba325c616831b8196014451141ad85121c842d88bab0d160c6c5ec8b9303592eae2858507172f297c53386b714c52e5626584bd1de926f625e846f05560ab436246f3864e13242658f5f172a0d3c33ec50b0a1a0bd433e86f3137a0cb45154b95864e3eda398c2b102c5155e1558a328a9b013417241c7809a071a18dcc8504de31d20d6cc2304ce31d20d5c5ab0335051e2b88590806b2e9c0a38233035a00d439881aa806b155c5e3854d178215645de802b006a2d9418d8b94835b1cc40d647038e063b84136826704de2f4c60d8c59172701441724a2f8d16170a4dfc6b705e11ec617d82168de7142c286832b06520bec4e4467d8a1614344df8a2f14750c6e2298fc6828f051c5cd42e58aee0712171c10b030e3f7216fc66305e60a2439a8722851701442ba81c4828f08cc23f850b090214340d98b97028e09745d382df05ca27241458bc504de09ac5dc832914560bd4171428b8a16142452c850d13922f0c5da85a705162e7c133826917722e4c18080b307e22eac4758bbf01c63faa145c50b0a1a27242bb85e90f621dfc2d8871d0dd63f9c14542e5846606cc0a38ba704ba2f0c16f8fe508fa11fc240846f065a19f4136826704de2e4c5cf8bc500a215dc0e285a70e223f3c3a380b30bd50b7e0a381b30a0e0b7c1138a3485bf051c5d3825d172e06cc119822706361bcc7f586f316ca0b9406380e11726012c16f826704de2e7c5e28a238aee3f3a16fc50b147614344df847f09022ee41978a2305ea0b7a172c50b147614344df847f0902236c0678b9304d209b41728bb9145f0cbc51146f38a12143407188db1fc62e4c04c8fde8637142451884c7097a2efc1f38a2e828f2e5c0d984cb099214345d1814700ca2ed451980f9055604ec18d8bab1fda0c144df89570232125c09586f30dca3fbc0c488da9fdf14245188fe3082e0372519c4cb0bc712f40b14147974606cc26584c90a162ed41318fef1fe2178c0a382ab06362eac7f6830514761adc51b4147975a3fbc5b284c9090212f42378b95028e049c34c89648bc72f1c5da8ba3036606ec0dc84cb099212f423782a505620c6c5d58b950d8a0c145198a390892178c5478bbc9fe33fbc5e3868917693fbe5da8b651746132c264848108de0acc15682b7028e2eb418d8bab172a049c18289569fd72ed45e18b650992120425e846f05560ab41528b950d3a2f1c0a38feb17593fb65da8ba309961324283831b17560c1451a4a2f881e28ba7f5c68f024e25927f4c7891e993f9e285850714c23c4475887891fce12545324fe78a16141c530850914b2105c26484bd0a26138434d8a669e9b122c7a64fe58a1a141c4e1850b1392132425e86b50d36271a7f1c5090a1a26fc0598a309fc323ac47286b511d1295661c85090cc629527efc05701893f7626584bd02bd3f6e085815a9fb300c40d54fd79fae31b462681f1180d3f5e7eb8c5503ea300a7ebc1ed03f6303a7e9c0931fa53f561d48eca9fa716ac76bc28b1dae066a7e8c0510aea3f3e1458edd03893f36049819a9f97061c0ad4fc986fa104c1fb44f18bea0e14200436f89e20f1c21285d506de0f823dfc4f70f7d3f1e1d6855f007e0dda1efc48d07bd03ce079809700453f1623084690a2614b40b54fc389f2058a7d6cd5b1bfe09647344375807e157c1d68374821b043422b4dfb8346067c12f4cc98aca15a42934cbf999207c40f281fd197d33266fd81f703be33226fdcfad198137e670682551ad134de69b8e171af6092c7334d379bf2358c1248d369bf309541278e0681eb0b0407a82a2848337ec6fc8d4b048234c26fcc2471bf137ee6be8e19047e394211ec23d048609546fd423d9aa608f469c4fc181c60d4a7dfc1df03ca37fa7dec353069e0bf40054fbb8276020a7dcc66f09f63dfa7dbc2fb069d3ed63318d6c9e63122c7984fb3832607027d8cd21047a347a7d7ce151af2092c7324df984b237e27d6c1eb1bdd15f62be86529f2b05f47ca4fab87f23ea625885129f4f05f41a94fa59b0219746bd4fa38d5e1ac432786ce9e73)))) (q (q (ReplayFast.packedGroup 6 0x9740e442c5845e01e417a84c909963d7c01a84bd03e20b14171834b191a1a6418389e885c7069c10f42d3899212f4379869d13d10b1601a807905ea069c0f882c503b208bc26484cb1ebe075c5df821f185e132425e834b184a1a6434489e8858b075c3998bbf18fd08be5e38078843f075c5f481d903e22fac5df8bf883e7075c5f081d903e22f8c5df8be68393310c1818bc082530974301827c80f300d40eb80791fae2f0c2c0810f00b63d440ea410f821e04a460181f316ed04a60fc81ed16d9043e6268c0703de2dea03cc03503ae08cc0dc8f5118aa01e412e810f025230e45d680930392304c3ca805b03aa160c5c085ab03363b1c38e828d01962f5413983031821072661c80930c0631c42d5819b1d8e1c7414680c70196035406c8bd516f631ac02b83b1010d04a60948a32835b180c1398bdd045e2d9a094c035021e07840fc81fb00f209747a88c55055607241758f5b0992132c7af803503ae142c28381ad02520c1422f41c9855600d408781e103f207ec03c825d1ea2315426484cb1ebe075c285850d03922ae44ed8adb065a06b4182812883930aac01a810f03c207e40fd807904ba3d4462a84c909963d7c285850d05d2072419382c50f920d345bc813b136d072601a82e90992132c7af81d7035a04a418282e3131504a662f8b7918c204a460e41ad987e2dcc60c8c43025309cc5ee410f80f2097401a8f5118aa08cc6198ba7012628cc15582b71896316c182821f035a1c6203cc07909960adc2f14095898e12f41d683750f36022a03cc0351ea231540dd819f046612f42378079088e26f435f86c5021e02541a781c9025231bc0f08c2c8393099c13141299826288c381854f0252317460f861703c618bc5bd8ee306ea1ea41e985c68253075c0fc81e1183a2dbc30b83ad0c5e022c77180c70e460a3204ac46f097a1afc1ac847f0992189436284470d3a00d462a84cb1ebe08cc6268c5b18ae312c347854f0c2e27a43178c530f7602b4770874506420c14619822b0452099c2a3870d183615bc02482c7039101e601a81bb1ea20d3c19384c9097a1a7462a84cb1ebe0f5403c8b0316be00d426484cb1ebe12f434e809518de15bc28583550a5e04a41698b548a5f142c28384fd8f962bfa169cc6f06aa15bc26484bd0d3a142c283850d025228345ad8f110bee183c758840b1fd104a6283850d0252281435b8a08825319243368c730a9e00d4119811d1e221bf438086f10e261f8416882d505a61a9c149861703c6169c15e8b7b0b8603e409d87a30252206429740958a1213f428585070a1a0bac57f8b5d14122d5c5a28b511e2219b4324814b023a1374245843d01290f56193850909fa142c283850d16c2313462d8c570d1e197c5af8aff16ba28245ab8b4516a23c4433686490296047426e848b012b1bec37e86cd0bbe0fbc7e24079899212f434e8c5503ae01e40ea8c1314461c0c2d183d5183e31bc0f1854f16f60ec4307827904de2f3461c80950b510f5660984c7097a07e40f08b6f185a3f1c1d8865f184e0f8461483d5166901e626484bd0d3a31540eb83f30e86304c51185a30f5607e40f08b6f00f2197c5de8b5e8f57304c60f81e316f6015c03b83b1179a2ee40698c6a8e870fcc119805b04e609d419287450e861eac391828d145e07e40678bd4945f2e345c58b8f0b4e153c517470394461c0c34781e118dd2c0e581868f18de07ec0f086f30b0230b2581cc73144607ec2c086f293d3142c2868c5915762c0c19789e898b3142c2868c5915ba0ca45064c59865a0cac4ee4c5583ae314463281fb03f2078463f8b7f177e308a623c50b0a0e22a4615c8b10d6e228a613cc6903c2309a5e6cbcd03c22f52609cc13183e07946364c1383c207ec6154c1198ce07ec6464bfd83de2fa20e9c53d03a6008a5fdcc0316ee07dc62a4bdf98161a2460a4bdd8c062f2413f8bd38b0207525e8c47d08de160430483b70b452f2602d805704fd2f1e15a8a32978b132425e869897872f0c6268c0303b6306a5e1cbc317fa07b460f4bc383c207646034bbf8b02016c0ea4bbd85d226d25dcc50b0a0e3d9449f4b81992607ec6384b6583fa2db25afc50b0a0e2b6456a86b715b929561a58bf0944731cc0f08c2e8f2b288c3ca8b88944707f40fc8c6c937f1fac60d8b7703ba300a3f5c7eb03b2078c5b647eb96de07bc5fe479583f607f45bd4733981631440ec8c228e0b0ad40b14703985a1a3c61746f399221a3c64a45578aae2dfa370cc0b0d163042117cb65171a2dcc065822f0f4d155e3458b8a87e70fcc644868719050fce345868919310c6e3458c5685930b24628430798fe1a2464a42df85be0c1c5fe81f118550c1e0f281d9181d0b7e6018c5503be306a164c68918b50a5614a86b50d66297214aca630d6e297a143c0e30c2106b63a18ed8806b06b412f803500e3132c25e8730806b0d3c01a81ad04be06cc0dc84c909963d7c119855700e230f404982951dae0a1c29485ab0e4232142d8827904ea2f647598c22852b132c25e80c7019603545fa8bd916fe015c7dd8162816b297435a8a6480e306b412f81b300e2132c26484bd02c2058c1a582b705561a6462e8c630d12197c5314071846600d426484cb1ebe06b412f81b30aae0c6c1828bef046613242658f5f006a06b412f81b30aae0c6c18282630de6) (q (ReplayFast.packedGroup 6 0xb4e169832d065e23e25c5c05701052e26299853f0c812e0608c8f2c906f13d4159883688df11bc26c4b7f863a262238cc5050e312dee19b879e894713ec25148d789ea20de46b883696f3158c3204b618bf22d825b9cb7314bd2dde37e86f10de90e1e1c3840896e73c8437a4b6f844e0a025b6c3c10e452dae16f827e96cf02641414b6589ea116a5b0c1971f1e134c1e6859b1da92d7e19b8e9a86030ca41804b0392161bd451c4ab58312056a519ca3304392ab6589806b126929560c4835494673c340424a2f866e0d42511c1cb169217f41414a1b8b7e02941ee4723884e1c8a507c4731dd927a602d8086937f0bb409649bd866e061c17e834c906f3b2c22d4819833e0ae23f5cea31e051f2608c80f91e651eee3d58a0e8f6b1eac1b946cf878602cc0b48eeb07ed16a6277849f0b5116762cc859d0d9d116624f8458868f0d1c33d81531d3d1eae088815a8f5306cc10a47a386b6110424341b7836e08723cdcd69089234623cace631cda11246dd47438cde1cce2fd86aa8e5710f427186cc8733126427383610c520e0e1c183988e4717f478d471982963c7230ec2c1057218741514715868a3e2a383c4f502a6113608a815e875717f41d5412189c61132078c12101e2008a381c1e51fa11bd624e8a1a874312341d045c7893a171a379c2391f991b8601d8fba8d8b0e447b84569893a3aaa0d6c56903591a7627d8f9a891f1274247468f89f23b0a0cbc50b0e0d00e60cb80388cff122c26e8f148307047c0c1443589de10d210fc49f043d19f62538fb28ccb061437a4183830612b2317c64f0c961b3c2a986ae886b062c21a462587861ed22f1c2c10572187432045c78c8e0bb433245c386b213d42d4c11508ad162673e8d6d07b239e22abc1891fb514be27c816089d30d641ae84f908620f8a087c187021d04f609e835489971c540b044c9867e0d4a086c4f50219131e34084d8897b142416244a38bb60584240c4d70d3501fe21b807e860732fc181867f1bea07bc668447f80d206ba23ec4d7098606240af445f8b42182a229c43107590fce17d835487bf069c120825704790c3618684d887ab106c1ef42c589f60d7422082c482f30cb40bc43ad86b20d74797410d8946043203fc35906b601fc25483b6863710ac18d432186b20d7427b85d907d10c6e1ae835b1e950c1e2ed8526860732fc6708e0703ba389a180c14b05d73cc40b542e389f60b1633a829582a61362117c33306a5087e2748456835b114c1bb410f89de20da038c07106aa043c038818706a9043e01a81f3060101c6038803505f61b5c087834b0589043e25e84c900e20bec01a86d7014e1a6415484cb05c60c5c33e40a78a16141c14a8bab14ca1ae4530407183e600d40388bc305fa0bd410f89be80e300d426484bd03e60bac053810f0c061a6c0388302821f075c17580a70b02043c17a81d50032068426484bd035a1a6431a863b19621a6a0d6c2eb03ae029c2c0810f05ea075402f81f3006a0c0c038855b0c1206b42d9828106962fa41178bf08607142c2838ab515621adc556407180e21b842ab81ef063501c60388c50835b0bac053858103ae043c2d182f505fa07cc01a847d08de0edc30785e506d23ef4005826717e22ff40d642eb85d60bd417e81f3006a087e10f8301972a002a175cfd71ea20252171cc0d18ea092462942df8bee17c42a342d3921a0ca448042c984ea086a162cbf117ea09245f4429d83320a7214bc05b010508be0f78b6a843f087c5f840a7814e2fea114c1a30462150401141f383922e9c5da8249173507260e48c03049e302a0e9c2b50d310726125825518a106e60a58cde8253158410880f7807a06f204ac20b177d01e611c8fd2806b132c25e80790e0a00d2038cb7f03de302a01ac07905ea13242658f5f178a00d452a8c53059227a201ac09500f20bd401a81d700e209943f580a70b02156c0ea8bd10bba00345ca8a8e814f029c5c481ef181d029e0f88b64812b01e417a84c909963d7c1178095014e2fc426484bd0696314c34c89e8814f08bc1648095845e01e426584bd058a02543988bde812b00d40eb807905ea029c5df82c5045e0bf426484cb1ebe142c28384bd08de1a644f480f70696303464782b102521b145f28095191611247c08b5081ef01e417a8035043e0ac47ee40a781ee08bc05381c9097a132403c869906960bd42658f5f006a087c5fa8bef0a5e0a941828bf281ef00d40eb822f00f2029c1a581f305ea016c0ea827303920b145ef82b10342132c263848103720a9407b809f03a507ce01a8beb03ca2fe20e4c4bd099201e434c803508fa11fc0d1822b04ce09bc16f858903760a9412e862507e6311c2a340a7858a08bc03c82fd05ea00d40eb84cb090207240f28229014e30340f98c24845301e417e82f5006a075c26584811816308c0f9c19f03720a94158805b01ee0754169822903a503b62c181d4814f00d411782c50392079403c82f503ae08cc17181a3045201c416f8b9b00b609a40ea8bcb0a7a032c14687210e3e1cac31880ed054e07cc01780a681db305415f8c050076185c180802301da0a5a038c07100f10b8e03c82fd05ea00d40eb84cb0902097c0cf81b9054a0ac407b82d3173e0c0c60c42d380b60754041858303a602dc14041c980f20bd426484cb1ebe303c63f8c8d05a6) (ReplayFast.packedGroup 6 0x246420c83bd073d190e0a584df0786103c28987891d621d94788839f01662f142348168873f0b2c47f408d830e062435b86b9092a143c046894313721f2c59c8119029613e4321873309622d241e3842506de13c432c8b1f00d60e7c37e888782d202c4202439f916222bc3ac86f1026204ac33180f9073a0e7c1bd835f1dce26ec22d465989f21962258c1190d6e1ae424a80b302d21bf437f8eb105a21bc43b587890bce1bd475f8a6709623f24430cb1f085a3e32399c4f90816105c20f8b49163e0f1c32cc36907c5190e0a586b7030e1ae44dc81190312250c5aa84dd0602190c1758f3b064e013c53346438d6e1ae420b841f16922c7c288c3c70e450c0635b86b916aa052c08c8add1bee0bb478883290dfa0bac3788713083e15a437a82d5163e019459e8a66811b0b2c04641af82d23c3c25987650f123afa046c1af030e062435c8bdf011a248c575899d158a3c4419482ed0c8e1bf437887130ad21bd416a806500d6293c0df8b03161502360c381890d721b440468acd125a2bc44d18f11022a1bf40d486f11efa2c42046c6b90312061c368808d17be125428880b30cb211cc32183010e662afc55d84b51e691cce0598733131a2b94035837d1dfe15a2399c4951e2212d43998f110dfa1c4c378878506520bb42b486f50db20b5403280f9037e06a43638a470c4e0bec10d858b0b8d196635c8189030e2f7c368808d0a2202cc24a830110c22afc4be8abb00d6052c0b48be30cb212d2430c0b30602061c35c849510c226341768ae500d62ef2430c0b3092a3c4437f8eb10ed61e247d587cf8bce3032399c3011329144624a8505121623fc7888647022a3ac438081a90f122464289837d095e1b2a046c51101191b465568483181d023624a892d15e2268c20f814b162206a4566832905da03e40464511882e104c48c8301822a06a20d7c2cb035d0b4637f8eb10ed61e247d541af830e062435c8bdf035e248c5758ac51112221c595814b06520bac20b841f16462d8458541af8d72061c5ef8189035e23fc4be886110c62aec568814b09ba0b447a68f3b0f1228a47588f930f9e05a2168c417083e2b340cb8abe835f1ae40c38bdf031206bc333830109062ab416886470d72125428887330da2268a180c18703121ae45d58c0f05a30c041f682d105da2c4c4858af7016613747a6847f0f1228e4608ceb105f63d6c0b74b1385da191c24a814b1e220ca417586fd126a1bc438984b50ad21bd416a8b1300ca2cf452d4bab8cce191c35c84950a221ccc6078bab1345303e2fc8c0d867e1ac25d5c2ed0c8e24b4578841f1e220ca458886fd0de21c4c2b486f505aa019452b8b3d837e2c0e2d083488e67141420b890b126a052c788843d0df61bf42ef83ef0d9906be35c818717be06243998483155a06bc168c98d065230320d7c483155a062435c82d1035e0c02556c3c7084a3d2a180caf106022cf21dec32905d506be176848308e612540d7893515ee02cc0a58be300ca2ab4034842d077a168452d41af85da120c2398647092a141421e84dd1e9a06bc3c4878d00ca3ac437c86f11e220df45818ae50b4210b41de42d18906062435c840b05a23cf436842d18a22120c23981890d72105c16889348da3102c2418473125a2bc420f8f1116221bf437885690dea01947cc8a5685a3102c176864709f2125420b84131216246478883290da21bec37e80f90b2a1bc43898163175615a416884d50c4e019414983e707c60ef415f85dd0b423ae2606c98d118626ac4d1814b082e0baa0cbc3c7032d301e27a8c05822a3e725d5c4f90896113c1af80f917560f8a05ec37f0179300e03781ae96df16345104a8f8aca2a3a0d6c26d04bd010e1f4804303591ebe3a3871086870d0c5b747878f0e1eba5fec25107b92fee0858e9497f3078c2a647eb8f561faa5fac1a503460c4a203c1151d2902f605e85fd080d2fce1be840d07352fc61408bef80be07525f5c5650ac61afa5f4c1530a5d2f9e0858fca97cb13e426a8ea51d452f8e08c876d02d12f862a38637053d02de07480eb016e015c0114bdf823204744be47c595ca1f145754bdd926a24641b089228f9f02cc56647b7829605e21b6c4ef0f9d011e1b687b71f42011a5eac0b31b25145e28b85f908521304261840109061aaa26cc985081a2602060c40d018111de23b84d887cb3f1c1f24bd1886e184a3a1c66f0e8518fe31f88d883970d0c0e582828b7302cc1e185b8979b13ec7ce4bcb86f6177a31dc63b0c6a151a36dc5b10db510162fe84048b7305bc7758bc487a316e41e84bc7877e13625e2c41107ed1d8e20d83c30ec52f0e277818b1f350b661ad82d897833ac474b47c586c22bda28bc5f908523d843e2851688cb14141e180b308221b3c0b48465177f1b3437d4bbd86fa333a5dcc3c30e55002614e804d00111d0e27d8742975b045431f45e38582158c2f147439a0a1d0a5d5c4d502c518fe31f87d087eb0f0c3b2877908ca0fd2003c00703a9131e2a1854106ba131a5cfc33f01f915b64af806d117906de1d483a7036d0dce022856c86e30dcc1b88ecb007e157c10e4b9b8c0a1aaa3bbc18d06a904260a984fb0cea1ddc1a581090e112e560a88f0281eb03d415d4b8f89ea058a5c6c5b30461283e507832d06522b5a507cafd065e2ada47cc337141e146a30dc61b0d01))) (q (ReplayFast.packedGroup 6 0x183431f84171d7e11fc3c4864b944e299419784688c7f2d1c35a8b448c1b250435a893e8a13138426e8b5088ef01a41748130875702cc24b81190f1a1bc43c48eb100d20eaa234c7651d6202cc0b7816d08d21f5a1f0c5fd08ee134c21287dd09e20d6c1df85d507c2157c30644778a120f1c21284770fb918be2cd862e8c7311cc2e1863e8c5f165c2a343c588820f121c6c38d0571173e2ec842d07c106960d288188973137422543b58b420ed2211c3c708461962241c6b7137110fe27c84d507d10fe620b8f0e87eb13e460243b99e1e11a41fd43ab8f9204aa1cfc3c708463c6a1cec64b0c9e173c34d438f89f617641e3842507cd0e162ec86ad0a49074637f8eb10ed61e247d483f6811b142427884b0809f02343e9839f011a13ec0c486b703a20e1440087ff125e14241c78187073e062435b8385118a0744497890d0ffe200404684fb092a249426f839d09a6013c20584f10d3d013e08c85130f123ac43918f110372246c4808327009e0d3c47582e718050e760c486b7070a0e7c49284df030e23140e8892f0ffe200404684fb092a1a6c34c85db0ba617241ce840b0832246c31a87a50a8e165c308439d823224340a585130f121e3475886f10bfa06e40b48327016218e41a7438583a202340c3839f09f61adc1c2898f10ea21dc5798509073a0e3e2ec8525078e109474c84cf09ae0e3a1cec1190d6e2bcc24a8aed09be10742898f3b0f1a28ec378839d09a60eac54b8abc875715a4035872315cd0e7624a8aed083a137c289878d0de21e2c3af87891d622bcc27d869b0b7a176c53f80a507ba12e41e083b901623b4c3178ae71efa2af21c2c1d1011a061c1cf84fb0d6e0fe43968384871f13c466487be870b0eac1fc84d3073a02c41c789a5103e20742fe8409070a33142e98a9f0c150e3e0a5849502320fd47888cdf064e10fc26f8f3b0906013c52c8ed3069e0e3c5244483959e3b4c1a78ac1071f0b9c1c7443f964a2b1c76985fd009e2c342048a5100d616341bd8a170de90e761fc84d3029612541dc899f134a137c28987890f1a3ac43ac8f1102d205b44bf8469064e1c8c027899712ce01b42c6839c8773125408c83b902d10fe629283f90757102c20e841f164a267c586843f01620eaa21fc119029605a437e86f10dea29442d086ee87f313ec34d85c90bb614940a5843f01620fe478884830c5e26942fe83390a120a0475a82310812054423b462f8c5e337a31cc28105ce08c409681511a15120e563897f09be046466f8f3b064e3edc515443f82960fe4788816902da0464193848312fd0fe629283f5892a0ee675887890a263d3426f83b883a302340c3839f09f6062435b849507f22434462843f03a21cb449241d18cce04640a587ff1002141426f83c3081e144c3c4878b1d620fd43958f1102d2337c2f38937120202c4193828303a233142e986390a4d10fe0a58525124a137c20785130f123ac47888cdf0c5e24021fcc08d030e0e7c27d86b7092a0fe44c7843f0e5a125408c80b3082e2bb426f85131e761e246088a3a887f105c292869b15da16f42ed84df078629fc28980a51ed90fe60468187073e13ec35b843f07f21cb62ec86ad8086149a317c32709070bd41a7404389a60f9c21684d709a6010c0b143f9892a052c1b580b3082e0fe221fc49502960dac05984170a4a0fe64cf811902d23ac43c48f4d07731f1c596439f8ae602321bfc6ab0d5a179c19382d102da12cc25c85130f1e0fe21b5c41709be144c3c48eb10eca1cb2198c4df1e2d02360c486b70d721254046839f1286061c4dc811909062d241b58b3909be10742898f3b0f1a299c378833100ca01ac58f84270b423ce41dc861309422a3c17d804504390dae28486b90d6e22c4457815309f20f1c21284f106d62c7c20f806b06621bc43c68f4d16aa10fc1b78bc686631bd42b48a6706622b721b5c425078e13c4284837f1dce12c42ea836b1d3112c62a383bf0e5d120e08c86b90d6e125420b80b309062ce426f85131e761e246088a668907105c08c86b90d6e125425884b30a263cec3c48a671d621d947878eef0bce21821cfcf5301190c062598512811b062435b86b9092a143c0c3808d09be0c0427a839f128626e43e5841d02323cec0a5851314ce1e2475887651e2206e40b4872d15ba0c9c0588a22873f137c24a839f121626344398871083a046479d851314721e243c68eb10eca1bc42418af10bf22d84572806b0ad22aec19dc65106761ac2241c87110e61d8c0598f0f15ca05bc2f384a10b420c9c358860b17d618ba1cfc4df02960e7c20e85130f123ac43b28f1109061cb61e1864381663c4a1cfc4df0ff61ff41cf8419081e24645b0892c873f144c3c48eb105963c4447f4301811a137c0c381890d6e1ae4287839f128626e43e5841d02320c0479d8a9714cd0e7e26f83d30d7212541cf890b131a21cc4388af7083a046479d851314721e243c5878d05f63ac43b285950eb21bc43218af116c21f14572844b00d61974396464382320f4c3b180b31de23c3c572816f06f6179c2d083270d6218442398651036e0eec7bd8aba873f137c0a58643073e107428987891d623c44241c48302322f7c4d1865106763d22241c16902d602c419382cb159a17e41dec0fd0d5e120c2698408873f052c3fd87fd118624d4496811916c2) (q (ReplayFast.packedGroup 6 0x14560c284af867a0d4a1cec62d1262148449a84ed1eb218b44988521126a19f445e84a5122624cc24e84ed081614541ce891d095e1d843ac8f61124e0d5417d88e30a3e2dba1cec521073a24d2257c62d1262145425284730a4224d4499867d09da23bc2578429124d12be20588bd0232244c24e83c30cce24dc322835505f6238c28f808b0b1a3ba42578b7d16ea093c5fe46678cde2e6c34d452191de18b449889050cd60c7449986b3126e1994466850502960634277838d0fbe13ac7b0851d08e6244c48e89270b7e139c1e186670ece14843668691190219743048c7a8ccf1f3c06046599df63e52316c62d126e1fc43f78743126a1ae44994651831a0d4a326c6b7126d192e277817f0a3518fe0be818d119a24c40278932873b1934498839d126e18b635b8932890313ec240439d8bf619bc3f787f109f60e743de461f85121c842d88b928adb0ccc118451f8a3e12e625c806f00d2244a28fc56d1321129e253851e86cb11241b2874f0c59153e2a7860d8c2e03bc39f46018766339a2e5c43d1dd1167e12e81288a57280c50286b3140d14464d989b109071acc4d743f987f21ae424145098a121adc35c89428a1324f4359893a899f00540078082847b090411e825b048a34aa25ace631c26076471641c785ba02520a2c1450766022a0cdc2c7038d0016388871b038a00140cd44858bf223647a340f389361e4203bc0eb01d205840ad807d00ee03ca233c4df083a3afa1a0c3411d790eee1e9844706c21ed465b40ff81de03fa1c0c38107750f9e1e684088773282c35a8a0885370ee41f341c79dc21bdc0e3852b0535118e0258027019201ca1f0c13f0105093612683e088b72d9c118444d82fa1132023c4a1008d11360a684f50899108e2db82308157024405543fb80b6080c04443f59bfa38440f28df087cf370c6e281fb1b9105de0a68176849b09341f38249049635f21f3c24d1aca09547d6424d84ae09641268d5a87c30f841f38d2d04b63eb21f3c2510c190f867048d39049e38621dcc3b903e207b46ef43b99bb207d46ea439b8c920b521c7ce910d3505b63c4816c871b13bc0c6851a860305fc749416f871a0af2089c187022505b60b7816d08c60c02168c6ff05a21dac23083fa870b02cc758876508d20c9c35885e707710dbe0c38107009e268420b81b11316044c1b78679173e052c0278817102a11cc32888d912f6047419482eb175a26a21b7c3690225041e09281130ae6041a1b4c33f142907460c48be88243123409040fb893603ea0d2c415096905a62468ede820f044c0e88197009e044c0d281691d621e2437e86f103a2125c08c842d020e144c20b889311220cfc50a85fb01fa19e430785d511b1041e24b84e10a12229c0834169823205a20e8c1a50226013c368811902d23ac43c481d1161e2d14270872683a33ac43c48497082e0fd475f84e1163505a60a58f1102d202cc1658aca834b125c08981b1009e2bfc27081a506d22bbc0e884171e310da6437886d16c10746437886d092e046428584f915de02cc20b816902de144c0a483270f121d947788f0f06f6179c35786b1099e134c23984850ca2193c30f8ab90e1e28dc216859e834b046408981b109f2013c57187270c961e243c68aef1d621bc41e3872d01f23ccc058833f0c023c243584113834a013c4db82d9092e06941f081d106d206941f0814b009e14145ae8b530a1219ac21e83850df63ac4366878907820dbc20b8112870b1444397436f9e9a144c2708b5486d3069402789b7034a0f84027849706d2074458e838f0e5e0fd45a34369823210b421188ab0e5e178408341d1809e04640a58b5d163a138432587270c7e1e241e384251d62221a0bcc32d029602cc20b81791f8a07421afc49307e906960d282d989f20e120d2c6b507c20cb4336814b009e14141fc88a70232125c78286fb0dfa3ac43788789034a2c6c216810716a2142421e8f4d0d9a105c1e081138e4618fa083c369022606a4250868f01f2041c16c8f790255069638087e11d621e2437e86f10eb2125c08c804f0d6a13e4282841f00d61c9c09584af0a1203e41fa863f084a0694363845b08e20d7c3ee839b0bce119c35341a586de0f1c21284f101f222a44538637034a151c56c8ee70c922f2a0d2c36f078e109427884f90e6606942e583e687eb107c05986ee87c306c40278b010362013c4c58119092e199c35a81b109f2013c57f842d0a4a17643b184d30a4e0fd432c85cf0c4e1dbc1f08af48f1f3a4439e46678d6a06c427c804f15fe2b8c3338763871e2bba397c72f168e3c144d0472d93161cb408c849702551cce27c84d71de9069617a81a517c11cbe059814b02f205a408c89b68e5b2b8c035898a8ddf0df40e846ad8bba0fa20d8c18703611a7e20b84688ccf0df4209849700d602cc78081d10f91192e20b80b309261c9c1be878903a21d943d6460d84a634c225cc8e300d62902259c1cd04350eae68a80d51b410cde473806b148906c60c484f907560cdc0d8834f054f0a9c7ce43f9936e1ad44da43f5882e3ac43b284690d4a0fe21f0c35f09710eae02783ab1e9e26dc35a810913690eae027849706663edc5fa815309f23d3c1f082e705ea0fd433a860d0c7e105c05983ab0a2612cc2708be300d2298a1d5c4170f120eac32543f585ce046429283f50a12) (ReplayFast.packedGroup 6 0xd841e18bf30eaa0fda24cc43d08fb0df428c8bf283b735046ac81db1a5911de17d8a548857330c0f18df288470694788440583b6396a0e9c63503a5060627788f8823f047c0c084ac87bb1d741ee43ef85ea1d2203bc06b0932046477c866306f5002e00580770eed0f060e0847506030cf41804171816605c21c2c1a50bbe12dc7964383896e177a1bdc0b3082a0df408c8eff01e50bde24d806b1df1045e2468361081a0df41c1400b822e002c17b8bfa86bf13dc7aa42f7830e002a0b6c0b306be1a7c0b642998c263d04308400b8016045e08b82f680170a643e3800a86a30ce41a8429980ee0d520cbc0190042048c3d141339c5607c4711411780ee02f619f834e8173046c23b407782661dac17b80bd01720bec36b8aab0b1a2a1427d82f514de1d6419e89d1023a2abc0cb822f14f20cac426884905ce0bf43e3838515461484478843700ed02f60cb84af032e08bc1a980bd05ea04cc14c84b905ee0bf43e383851e460dea05ec29902660bdc35b80b905f61b5c2c68a8b0b161f8c423865d022e199c0cb83c1017a10dc5e88aa10c22172420785f70c7637b21e0c29902660bdc35b80b905f61b5c2c68a8b0b161f8c42384df05ea12e447b870f05fa0e1214cc133053215cc3a842998ae60a6435c8197078219644ea43c185321ae417a819702661d8c7a98a7d0eae02e432e858b06520cfc1b485fb01fa19e43058f1f1bd50a663b6884f0e85045e42c86b710a102e60cb8353067a0ccc19381330eda15cc33382f50972065c17d86d705ce0bf41ce87c7070a3c8c08d837b0ec214141f7884d155e29e4551866d0296148421e88f1022e1fac5ca8a910172138c211877b07820a6454d842b0809108e08d87850e26171c1cd8627037e1cf4338842316d50fbe08d87c705f61b5c17386b714fe2aa478886d90a421bf407c88f70f0a11f478385c686f7046c1938aab1566274c53d8aa509fe19243368f05029610f426e82eb0e0212ec365840b07820fbc1bd8f6f15391db609982f70ed70cfc3acc19706a51d5e424884f0d72214a3a8c84d10aa1ae442846678ea2213a2e5c4271e3512e63ac8a6e870b212c4b84133832e0bd417d84b909de1474205838d091211cc77b810f0f721b5c27587571ec2022c7ca813312d229b45348a6b19720eea099c6d7070a2a9454189cf0c8e04ca1c2c08b0dae10f42e58647070a25ac0998946870b191c36b811b1972199c3b58a8911da2a043598a8b0dea0e14376476b8c8e1b5c099c58d0265199e4e589cd0b1a3ba22e5c973150e2a4c03783ba89730bec17a810f071a11cc0cb84ef0a3a1ee436b82e7021212e45388973154a29ec08d8eaf0cce23cc7ca8ab30ed6274a25cc10f032e1ee408484ef1dee0bec17a84b914da1b5c534896900de3abc275808b077629aa25cc4ef0a3a102c1c6848908e63bdc08787b905f61b5c17386471d5e13ac7b086671f2a1db42c68133128e273c4e6811b00de172a099c08b0dae0474099896f09722a645b48ee882671e4445a896d02663be23c8c43d00de3ba41dd8a8c8edb25ac5458a77150623b44e5811b0ed70cac29043a188160e8422cc0f902b5065e0c68459032e1db43b5834b1d791db60c389730d7225c23b5c18712e91d8e5388a6f0d7229ca22cc763032e061c4bb876b12e21164005476b85ee064c7a189748ec7065c0c3884a832f049400581970ec51c3e20e870e832f1dac17d82f506961b5c1738ebd0eda29c455884e11e4e046c3878f91083a105c5438a93032e2a723b6c76b06963af435c804f02fa27523b5c12500160d2c3b58651022a21244268f968ed704940058763831a1f1c17b416989c605a23b0c9d70d6e274214cc3c107861ecc548412f853204ba3adc06902962f8a382c69b09ae1c14293475994e21adc53a475190921adc42b46d589be144a039c04b072a01cc36a85928e9f198c2c9465b8aea07a4028865a8337079c0cd473f8f2618aa374c5bd0ddd04e602c81390105170637485c08ddf1bbc6938d21048a34a2399c5750cb500fe01f8e9c847f08fc6e082551ba108fe121823f1b8d1cbe158815a8e5b266c05288c08e4f045446b46ef8dde374c1218de68ddf096c1238dd08da31b44377824f04723742377cd27046e3482368cdcf1a46090c6eb464d8a7e1792253c449006e183214fc4fb0c9905c608e8649065e05c20e9c671053d045e27d852f02b6135c0e94047822e011a0c8c191094d1b1e1298cf68d6304543e840bb81761c52348ce930c9711d4325438f89f60e3a347cee11d8e3acc29487508cb73b240e2464d8bb63c2a31fc4191e9917be4a086b512710e8e75a85b3170a08c20b8c1a502e100163a38004812f025c0a680c487130e8c02e83888a4301a4248876d0371106e331865f1d1505a620d836102d10e762e98f56828717bc78d4137828604dc2434185830a3e1a0bbc499082a1d643788a210cb603ca0bac39d06660d4c29089330c9a24cc75e86b9126903c60aa817502ee0444078816101321312316c2f9030e1d221cec9330c7e1a443478937073a18b449886b30c8a1ac449a84ed0cfa07046568f61060e0d5428e84891226147c493862705ce102c3ad8a208d6318fc34888e30c5a24c42c687df12251a4631f83f28d1f18b4498866f867e1942290c18d12610e763168931071a18b4498839d119a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc0bd8be8823f01fc0af886f17d201fc086815f10de062c0d888a0817719ec285835d0882054c795407f821a057c43780bb023e20c403f812d01f602ec086888502be21bc7a988a1031e22b4249837d07160f0c28083510f121e3475887651f92030405885e702da217c08e8649070628620b6c0130a7a14dc0e583431086168c0de82f9053504b605d8191021902ee442815f10de04345e188a10312205c07d849706a21e34378810d02be21bc05d883106660d3417384590259043608687f902be21bc07d815302da02c40598185106105b60af886f06660434180867b115a06340a983ef10be007c00c816d0d2203120b6c18510620cbc6c6410d82be21bc0b68831021a02c40be8714821b05b4418850d021a03ec0af886f05d6205c45087f9082e05bc21a83451d3505be2f3850d058a22a42708ebf0f121d947c1888509f205bc33d843482db043407d815f10de007c00c8167018a1fe440b88a10306179c0b64183823202cc20b82d1035d05b63fc881702da22b405983330502089c42881830396217c19786b517b60bae16288a88307205c3fc80130032210c0418069050a32a20b6c153082e142c33d8a1d078a22a426d84f91d7e22143c583c30ebe286c1a38850821b1fe40af886f01f60d640b68831021e228420b810d11363d343c4869f0c5a217c19789bd115905b60af818310dd057e0af80fb080e104c175881707be22840b68573115905b624b84fb06b20d741968f051d621e241a8888509d20eb42e787f9081605b443f42eb86b219f445083a105d6217c4aa88ad021a155c44d87f909ba122c0bc42eb8cfa22840a5835906520474175810d1135104e0af84af1061101e0af88a9080e2284209883102fa196421ac6b51159104e0af841317ce205a209c15f1152101c45084e101f6125c209885f1e223ac43c4851306a2105c44284e90ff1104e0af8407114222a435a82cb1159101e087815f102e0f7e0c684ef02be03ec2638eaf0f8613ac1ef887e8743105c20987f900ff01fc43f436f8d6622920d2c6b90ff9057e07d83a117ce06940af84ef031a147420585430a6e16a43208435091e3abc29e801906aa056c17d82b10b460bd45db81d506dd0dfe08c852086df004c00c8085057e0c0c07c883b100a3dd43f4415f834a057c451866b17ce204c1d0814b02ce03ec28086b3114a10e466f870106de22041e184e7089612ec3fa8189067e2fda1b7c2ff0a82007c00c851909d208c406285fb06d70cfc14041a58742057c5f380fb0ae60694409881f031a16a42758eaf0cda119440441a58ae60e840a5849d034a06343bb835305ce0c9c33341a58742046424e815f02ce0bfc07d8541003e0064452866d0c8a0cb478286fb0dfa1c0438987e10d4e179c1b780c50fea0dac05982ef034a08c4420887d0bb6117a1b7c14b0a0213a40c4888107861cac203889886d709fc14081bf06722174176839a82bf2f9c1d08495009e057c35b84a300160dac2b9881e86d70bfc2a0801f094608c4374857302ce03ec00f801906d6222c22985d9018a2f54400436b82960dac1a888010f122f043cf415f8e860e84027849517ce059c07d85410a8a1ae435b881b10c622c419482ed1e221b6475880f90f120d4444484f909d2057c3fe84d701660dbc20b863906fd1d0e35c86b7059622c238cc0b31b2910e619482cb10b90e865f384af074210e42b9883288731c6435c882f031a13ac41386830fce200c1ac80130a8614dc00c84390b522094042882b0c820d8403586291a051c66757882f0ae61b3e35c8832874312bc41a86cf07423abc36a43a187421b5635b882e87431f9c27d8803087206342d484eb0eee1474412882b104e0bec03588210b1a0e82367c4af0d9720d4359883289ef30ac35984f68d5b1adc45844af82fa12ba263c17d029a143417f844109de0f0633283c1098d177e17d87768b8f13ec7ca4435886a10e2250c4a11f3d10e61ac801306b6006425283b5086610e21efc37d110a1fe4418840d07bd170e08a8b648873020c1db42ef893a0bbc3ad4191887206422d4c49f0b85146627c835906ba1ab21dac35906b6129421983b487bf052c08c86ce847b0f7c11e44658786052c280880d0fca207c39586fb0f6d103e206840e88970464232440f89ce10f41b0848d0e321d743b783db0d0e112a1b7c0fb003e00640638417016605b41b780c51e9a3644216887a86a3103c36a43018a0e13bc0a983c482df14340aa83c481f703ec0b788950602223c28382c48603224c07d816f112a287428c416f912605bc35c888e82df03ec449818d09de23e42ef40fb8602225444986b90d66223c44b80fb0cca20a207dc301112a224c1ac85a9111a18a42a185370c8213bc0c6835110b60474282864700420a8c009853d0032043c4058ef705da21e407d80f902de0bec41e85a3011216340378d0c86030c042b9889686030d4442d88670656224c2e3888f0cfa202c24e82ed031a0e3423a83011052052c333c45908a1171e44985730a310d461a8888f1126199c2e388948ccf0d4444786b911250d4617a83508bbf1acc44b4351831a0d422e3c9550a331adc44b407d80fa03aa17bc11905ed13fe72d865f1ce513de35c88a4897335cc3318d86896f198c72f43dd84da0d3a097c50107861de41ee4121891a04bc09043f786fa) (q (ReplayFast.packedGroup 6 0xc5a1afc11d0c8e108a11dc42506be332411d416582ca17fa1c2c40900fd05de1c28b2d02ee2c9c35b8b28870b2ca42b98177164e1ae4595417782ee27c422b8b2b0cca0e120bbc45302ee3abc0ba417788ae2cac0bb8b210a2e0e1659686b3165105de0bb8ee5160905de05981190a0a126c035841506fa1da459481770709115e22b8b2880ef105403b4457831a19f44cc851513e20fac0ba8cad160a13b47b0851d1642102c03b4453821e26620bdcecb02f511160c684ea886b10d4222824904963602222cdf91cd910d670e8e0d049e34f21f5c3eb086a176c131428b8dba0a2a220c5490cba014221ac3eb086a0c6a21ccd191942049c6ac4073805a01ca21ac477073a06440de44219cc6357c1218e3c8833198c723440186b60d74200807e847b08f4005441783be002a209c413082e35641288d70882f096c1278e5c882739646b682531cf9101e50789d913ca0cac50343eb83120fac202c4811e050f7e1ef854687d70d4c1f585c90ada026c78143fb8cea0acc1528a110d310fd66ba8d5d049234ca1f5c5db09020faa0e5c4e303950fae0c48f0287c3068c16f43df89e619c4319869885bf17f403f82de87a314045dc43cd8eea0f346c082391ca90f3612782371aa908ee26984f1198907d60fa8c51174e090c61941f583ea30f41278ba283eb08e411b8bb483bf077c11d83cd047207d21e6c23b1ca2093c6a9423b84a2094c11d8d4a878b0a1465a41ed83da34bc0f78ca283db07b40fc8c9c87830d8420c867e876f036c06783aa876b01ac4e043ad91d21ae447343a189a61aa420443918d6628ea1c1ca350d7228da1b8c63b198a1cf21b7c55100660d8a004c02700110d9e5f38b8a86cb1b141c8848b092226ba1accde70d0e37a21a6ccfb0d0e33da1a3c1a1034609f20b2c6770cf2154c0b243458d72270a1a1cbeb0c16157c2ae86be86830cec56a405180a21cca19ac25f063708d4005424184c2090400541eb99b607ac7334315897a01fa05fc345017d0c3e09f808a861b169c1ec85c485d7068c221844105d50c0660481f118f90bae2d98a1e85c3078416382c58aee1baa0d3c5ab035615c438d813b8e8e17a2085c03d041a0f82057c7530dbe02ba011c1a717fe134425f873109a212fc0b181a717fe067c6188c3b1742093c17582e1186e0c04131813b058a0b840d38bff05d600f40cf84d1097e042c0b0809f004609fa09dcc3705c2069c5ff82eb007a2e846188c4103f60b4415b8c490cc22fb409d809f03122f3c06588e6860330c40d38bff02521b5c0fd8c4085c30bac6188c3b1742093c0d38bff09a212fc0d982fb040608440b18c41182e30dc0d38bff08f211ec15b82ab189230d41708661058e29c2175cc3118762e8412781a717fe0bac0d9800a85d72e845b88c3101aa30ec12781a717fe0c0413182eb186e07e416882b718920c34620866117da0624473430d986207e40d38bff037630c40d38bff033e180c1868c45182e1b045fc430d888611042c083ea860330c40d38bff0dae07f40f181f91882305c61b85610b020bd479281bc804713442668441088a008a04fc0df1715008e02d80230106037c04f42eb834e2ffc15882d189a212fc0b142c58af6110c220855b1e7d069e6188c3b0492069c12f800a853f198c179429b88da11ba123c363062a1082122c7af0bd507d611b8d7c83bf077c0fa8d45048a356a0fac25b048e38ea0efcd651c82090c73441cb891a20e20dbc30f061906be3cd8d5e834b1554253411789c6045a0cac4df0e1d064e19a8fa6803b007c00e419183121eaa0a1c3cd028505161098144831f00f41fd418b89da3d820c2c09d07a1060e18d807e8087130c021417f836e0dc200ec01d1e6d05be08a883682db0ce404a4167849a0994005415f8aaa0d92099c13302be284c0fd81f919a1057e0998ccb1c4607f471541338266057c0f181e519d9057e0998cd903d6396a099c1e103d2079c670412d826604b41fa81e103d2381a099c15f026607b40fa8e2682bf37c46f781fb1be904b60ec81df080904362a885c106cd03ee1448edd0dd502ee0d98ea680ff057c096807f02da03ec05d810d06de228a086c0bb0d721ab207dc12d021a01fc0c1804f0e0e01fc0c1812d02be05fc0af854300fe14dc320810d0306013c0b380fb003e0064062816f0e3206920b7c10d17ce00640b3801f018a057c03f8183009e125409680fb06b20fbc0b783510f1a1bc40c287fd113a206c43180b3137e11246c7418580fe1ae40c1c16d025a057c03f88a30d663d4c452417f8d721adc5bd88b082db04b40c681531df9057e096815f053e002a0afc12d058a2f3438582b703e5053611c8e46825b01fc0af812d10d61ae435b88730ae621da096ceaf025a043403f815f01f6043c43287ed082a01dc403410d82da057c086818310d605fc277814d0a1a11041e04183821a05b4286807f03060b14451817d0d661c5c452418382da192c0b6817f09590436086816c82f71afc15b845682df1ae4444410d80fe1adc35c815f021a21cc1a08876821b01fc35b86b90a1a3d4c086416d80fe05b4417815f10461b3c36a8a1d106905b6283815f104601fc277818d058a23e4365412d894a0d64009835b00321f7c1da8433076e06540c98082823f07ec0fa8cc0821b0b14458407f821a057c437811f1062) (ReplayFast.packedGroup 6 0x10bc212842d086213e401385a31ab605ec2da82f703860d7c01b8f95056236ec0ad81631f9600bc0a9843f05660a9417a804506ee39b472b813b088e153a01bc355069e061c6848cdb04da0552013c02d07a6059c30580631cd6075c1078211040a0d3c66d8e251ab605ec1368d9f0122009a016c1670c1e018c734802d08660634765803706a900b60b3860b0c1e018c734802d02e23b2c01bce63056200dc6dd402d82ce16d41aa817d030e29541a780631cb2059c735860f0c16087c734814907160e9c1d88e6319b600b46ad817b07b20dbc13687531b3e1b7c06480910151052630585610c1e168c684853d0b02336c0a48e250b6e079c266421f9cd2169c0eb820f0b4208441028a5519b63894286843a82e30ac46dd83a71cc600de2a8803705660a9473684651cad05263058561033e0594350860f1cd6168c67e843b0afe160413183a11c4a38ec1ff8cdb03ce128a031c06309f2059c307860b085e109421684310b16158418682b10b6a056c7e5810d02c63e540a48153087e0acc17a804506ee16dc09d86b1043e12245ad8ad5140a2d040b88b16861b05ec3078063084a01fc218842d085e182c0b38355069e061c136830d019e0844045430d8ac20c342da82f706bf168c0e185b6861b15840cf859909e616dc2ce836885ef13e42698e9107d2010408a8376843f044c504816f8d6e283209dc13b02de1acc1e78a03162a0bdc59f416f96b226cc5a18a0716322bf456b849d06bd04ee08986b50d72282a086c15b1d220d2c357406380c6182a02cc0590272020c09a835480c7059c031860f076208440578be70115018e0318167015f29540c4872e80c7059c03180af02de0dca057c16700c60ac4057838b02f6121408681df02ce15840cf860f0866109c09d807f02c9077e1a5815a82770e3c2db410d819e03541348d7f1afa349c6a185a717f215dc1a58711027635d2031c0af00c60e9c307406386aa0d3c057838b00c605ec24284d908ea07e4307843302fa15e2057c1670ac2018c20b82b11d9605ec0cf85a319fa183c29e857f0b020434057843b026f06340ad40af8852098c28480af194a33dc67883d9123e248435b8924815f078c6a18e331c5a02bc1ec806f1f9622e2086cecb03be0fb421d8507043e0acc09b8ca519ee33e46788caf069a33ec2d383d90066112408641df83be329467b8cf908e233c466685a70aa2124c3c3830c882f059c031817b069e0d5476585610b46160426c841711ce06340be88e5009e231a20bc41719d20784666441783f2105a284c8e711d61adc47244d984da033a242cca519ee33e42388cf106de169c1ec85510e9904de06a8bb11aee349c68d8d81026e136223acd6d1cfa02bc73c44179c5216240f188de8783238445d806f1221098e0b2826d0741023e65280d9011d077e06a8d7f1afa142c6a140cf819e32940658caa80c7018c0b3417b84c6105a031c20f040a15842d085990b6a0d540c3860f0bbe10ec1a7819f0366002c0ef841300c605ec3208b890a8612141368471019e05d42848921118224e448b8127078111c63638ca482f7301c27a817b04da3ad4238840880c710ec76585a900c6197c23a81751242230449f8939122e0f04093834c88eb16a423a8b1b166a2d441b080a51aed16de28485ef127d033e06780d51a25154e06a8cf888eb0d3434380d51af90f3e2a989b480c7067c27a88d70d7e11c423a826d08f2018c1e7870c8b6b149c15b838e8b5336041298e8c8b37043c772808a8aaf07f40f18e3088cb1124343860c86b3149c1ac846514b51336266855714c514b629684668b0b109c03f862e899b1614266806b0d6a29222c2c9610d6a259a2bcc8c711ca013c473455f8c420af22abc55700d62c7c35b8b168aaf254402789b08aa73e244d741a59b5a369c6c58db11b461a1c0d2454d8a9a33d40fc8e7a8a9b07f40fd8ce88a6b14d466181fd1c2d14d60f881ef19e910ae21581ef03b23332081c103010514a65c98da68a4715c42bb8e308a4315c42da438586b60e1228bc0db019e36a209dc6a5027514361f682458aee09142a6450b8b4e13a207fc12701fd13ce6628584804f009c0648b930db602a21f1ca1107c5071629481c489d71ca41b943df8ace067c1ef85e485bb0b7424344e997f21ebc24944e18a4614a42c840af8066094c1ec80af06dd06ae04981aa87ff00f402b83ff0422021a02ac57900aa071226dc59503951366224851e899b01a426643a18bf20e821dac3b5129601b44a243b580d20ed2266c06b148511be4f9846f13f90f261e183c8898f052c5df44bf8b6e1a021e4c5050d9a1bec3b38642862f0f2475a856d062d12f61258dc684b3379c12c8dc6897714d432644ad940e1acc50144a79cb2092c70744a599b605560648d9e817f055405f44a38b5601342bb81c50f5e17a224acfb51af5010e2ee8042892715dc2f5415f806e057a1b7c3d906dd007600a801c891b17cc2f685f900fe151a078cbf501e10eee1c583ba85ef105417b447b8da2002a23cc35b06ba0e12201c40300fd0fde246840d07ed050e213814309e218ea12cc2591a4d11be1b089ea86a31e2c1a844659b66378c2248de887430e84355445f898216ea130c54b00a108f6130823c88b313644c1445783b23852229c5d70b36184a211c6ff0dca037218bc4d309aa))) (q (ReplayFast.packedGroup 6 0x6641f58609080216cc0d184fb038a061c26780890ada2f3401d8282838b3c0c34e809b046106ae074852f00ae2f920d2cd5b1a86076469840898bb616cc0d182310746005400786710c5e02220cccc09189e092c5d8417387ca05ca09dc199034a399409d8cf2834b035c06c8cda82e7009c0d280510b6602d41f585db0a1204cc0b9845a8333356c09d8ca482e702d40afc109069d04ce2d9856d0132033a092c2c705e1025e0f180971c49040e73183d71cc9025e0f18096809b01340e240dd8aa635fa057c23919a9028e6bf8d4b0f4e344a04bc557199901461ff8051015e0cd2043cd1b1aee11246c040538592333471481f91c49014619a8027010e075c04b8611020608341aa834f04fe05cc0288053046617747ea80dd05121c8438e86c31d8e028c71a8e7f1d123a1c331830c814704940d58e4b0146391a092ce4f0b561bca06ecd7f1aee35ec6b680a38a961482029c335010e075c04b8611020608341aa80a3069e09fc0b98051016216dc01e8053085a2f9c7794053866a009c2b3800b069e0c9c0328611081617947ea85a502661e5c3ce8ee10efe1cd43c08053047202947298e4f1c8e148c2f48663166a1ad459740539afe350c06e8d7b00a6148c2f484930dc63ed435a84691405014601e827f030e3bcc1d480508147021c19a8103041a0d541a7803d00ca025c308840b03ae009c34185d90bb63f54005833d00a209fc05881330f2e1e643ce87831dc21d2c39a87810e4a0a3c0298239014602947258e4f1c8e152c14f8363024a057a029cbb31afe350c5d780dd1af635b41728055058a1b947da829f00a60b3435d849708d504ce09982391ca6392c7278e470a46152c5c341339afe35dc6bd85231f6a0982062c0cb04723672028ce251c7639ac6ad8e671cb2398c0cc80930b56148c33183570a9601442c7877d030e015c3cb86151de63b8476384270dd6089406282c3058e0bfc00d82a31cad040e04b8349010d025e0438027066a159c0cf8599042218240478401084a16da043c33504fe021c04b80b50b6e040c0994135826a38c40fd8e28826b07840f28e7a8267078c6758ccd01aa389204bc335004e159c2ed81bd007a0104007800d0016021c13f84170f1e031415983ed0266142404b81350472035466a41359afe350c6a58ca50b5613a204bce251c7639ac66d85ab0489021e013833504fe067c3048401012e02d42db841f0b9a023c01e8b8b00ae00d417e808706aa0e9431786e1088604d430c855e811f023c66d8d5b01ae399204bc0270c12100419a827f0ace067c2e485db037a00340208096884b17241b8441f8ace002c0de8285007a389466d8d5b03c6035c3048e64882f05f40ad409789f60dc40b184d509e2025a1ffc33f04f90fa60c3808487cb0bec10a43d98b320dc21d6ccff0f790e9e11f8d268743399422b8e2e815302a47128fbf1ccd06960d2842b1c490e26361858e870b3a2c3a78e8086ef15347338e5903fe336a1b7c5351bfe336c0fb8e6686bf0ee4501407399b6367c72c8e631cce198c039435984d211e40d0826702c9057e1c58ef2819f033c0af430d8aea09862a5858e83d735ec6898fb504c105163cb82c71dc23b3a09cc14502723dca05acb97016a1ae40f542f7875a23920f5c6b314c1078e0f581e503c633d2164c2c903c6078467442c999b6079c72c42979b02032c6d841a5885606946ff424191be28f4035895a843f3a243d38daa83d307a467c4103807a0d9a01dc0570076040a0f4ccd50f4e32aa0a0c5b70282107c599821f165d077672c834f03d209d471240519b3e014471241a583ba336a0afc4a51ab5011672c8e25058e395a013c027008a1e7c137817a808b06940af80270bee17c42fe807f008a059c14b85fb1cd2090473386130b6e356c0bd826f04e20d3c1a98d9f030e032466d808b056610b41d48e6d1cc6197434383d916690a5e31d852684c739641a7866304ea196c7124241804e01140b385fd00fe17ec2fb81a50c0e158473284f30b6e356c0bd80cd04e2367a0afc02702be05ea10fc6b3166105065838b090d722c2a09ac141026a121a0d2c19f034609020afc26f1f6d023e09d808e808b01140aac5b502cd02a605481d903ca385a054cdf303e238c2048c54b0e65018e7418da70e0638b2022c0270bf60114013817b02ce11141378271069e0d4c3cf81870b6e033c159820d011610b422a83e50c25011601385fb02ce02bc0aa8167004e17f42fb80a900c6184c048803d0b363f5402c83890b6e10ec1c583af04c6061c041817b00b609bc1a782b3014e0ac402240a7814e032c10f40a79af607946a14045814e011424382f50ca60a9430a81a5019635dc68d8d811f4a057a131c02706aa0d4c15982750942070c1588358843f36ac0f28d9a838737940f28dcc8123009c0bd80cf04de19442db40638152009c0b38155033e181c2b0809105be3b9422185b700c600f41ba83b300b204a41d28035090e188430c817b04de0d3c15881a501a6032c6bc40a98152009a0aac477004e059c2ef85b702aa05ec067826f041a0d3a0b8c2c9069d055613c8fb682931ad459b413b81b603546bc40a984e205ea048c57b0ac2168a031c51719e6034c655404598fa30845eb8441190d00de01e8296805b0d741368384804f059c30585610b16183c0318e69005a) (q (ReplayFast.packedGroup 6 0x31c0d085810c1201342a380e70502110c1ba8095038e167c16d85a307160ecc1d28487181632145ec8bb518f231dc01883f107ae1564123404d8c1205b4073403f8076002401385830c0a039c02d8a9503a900ee17d803f007600240268026808b0114039404d86aa01341058286809b0fac00581d7018e039c7948609086e0874765856700e617942d9804582820a3c39086c3008a01347da8663029901362a585930b1e0e542b88cf8808b01146bb403f8076002401f820b0c22038c1aa403f804e00ec00485dd0466039c304821d04ba075c063833501ce081421b8ecb00e60a44390871d0d861b4c76380a303d200fc022854b072a051c2318dae808b3a1c03c8e4a807f087c727403b804e1814004803b040e039a01dc00904ea0d3a016c2670669002601685fb001100e601d83b1019d00ce14a83a28013023c0eb8027008a08cc01686050c0600cc01f80c700720974028820d01d60d2c00482910e4216c43618053009a018c7108e2f199a024c76b839709c1018e14e857519de03ec00182cf19f60aa4672404d9c9e38c467a8093009a3b5a029cd431af60a7465240099cce399466d8397001101461aa80df043500fe013802d008a023c01985db0c0a16dc09d8039041a09e41a74039806600b4022827104bd00ce04781d7004e01142ee85db046600b43028603007616dc02880e7010200fc01c825d041a014c14880630e421c7438f86c30c6200cc6d58d9b1b5215d42a583930b2100ce01980ab07ae39343478e2e80a7367c7338e630a96098a01cc1030522018c3908eb7007237cc70b828b1b3100ee01d81ab00a5023e0478027008a176c0168603016a025c05380df0386375a053c045004e00b430185db016a02a404b803d06ce023e013802d008a023c12e85db0c0a180c05a827b014e16dc074834b026a077473340a78076029c029408f804e01142ed81a500590116013808f0266159c01e81bd05f6295402240519ab6350c0b98d7a808b009c01681330ace023c01e81bd05f60d3c13c8027005a04cc2b3808f007a06f417d834f04de009c0168605008a002c2db803b018a014a022c027005a04cc2b3808f007a06f417d834f04f2009c0168605008a04cc2d685f700a2009a099c027005a180c3d88133005a009c0d2c603015202d2099c027005a002c11a8603011e1ec401383eb0b5a04cc267826f02bf057c5c6408f804e00b43018349011d050672782391af5002604b8e251ab6399c0048cda811f009c01681410ace06943028603011e025c0de81911fc106960a08027005a1814301808f012e0d241f585088283009c0168603012e002c3028219028208d409d827101ce3f820a0c02d004e180c10c80970c0a0fac09d850880a3159c0cf8370808b0d6c1ae840280770114689402d80a2009c2d9803b16be069412e802d0bae07640a08401067e18240548fb71082211435c884283b3009c02885b300762d7c0d181a50bae11e419f8fa2834b0cfc22d4141834609b47d140539b3e0334732402d83460eb401687cc808b356c0698d788077009c028803b00a6011430884310b6609742b385e5034a009c028803b00a6011430884310b6609742b385e50112086c065c2b305621e3a044c5b304ba159c0a085e4808b00ec308802700a216cc029825d0ace076402285e5085a0d241068088808b0144013825d05f6086c0eb80cb00a2009c2ec86111faa0d3c13681e10b66097419c80450ad9032e01385b302650116028802704ba159c01e801f002a002c2d981a3035a13ec1b88ec1071615bc15b82ab03c6029402280cb052e36ac6cd8da31b4a19741638ac2808b399c73680450cba2b0a0f1c1e3051e1c8436185b1070a000c7448e311cf60b8473b41e39cce3964022866311f907866a181eb1aed076601d8051004e014c12e85670b6606f4007803d171a025c2b68f4f054a0acc05a8a110e11014e01d87b100a506b600a8aa680a7009c029803b0152176405a405380a600ec3d84053807602a405a803b0f62014a0d2c0e3038905ce1458d1280a7009c2ed803b0c220fac02987d3004e01442d98231099e04ce0c381c480a7002c01d819903e602a4284802700a216cc09980cf08b60b8c1fe81848077014401d8053004e167c12e85b30c12176409d85b71e5202642b68b8d069e083c75c82a5062e0f8a029c051004e00ec12e855b0b6617941f5802700a200ec2d9855b04ba179430484010b3e04ec0d183d9004e09742d981bd0a12003c029856d07f62e320a0c1bd001e010409ecbcd171900ee0b98051004e182401d82330bb617741ba813d03ae084c2d083dd034a05040638103051a1c8475b85b1035a00e46f98e1b172636620d6ce2d0a523a1a081cdff0206367c73180310072390c05541418b6e05040d5c0d9019636a20a0c1030282399209ec0270c1200ec09e818906a606b4074413d82e6009c01d85dd06ea176c0288609027906966ad8d7f1a86069430f8d12827b02d42db81a5074212d406683d701b239ac6cf826d1cc21a9459c8b370d722cca01dc17300a200ec10985a114aa009c2d98089869e15b4007801507d20d5201dc089004e182402881730346100401d818903550226013803b02e6014427c8f9501123f2c0c3813c811316cc267808b0ada0e7c7ef82828077002c01381730ab601442d985e503e6) (ReplayFast.packedGroup 6 0x179c13e86b1008e0a0c11582b30c6e027c3178302816f061c08982f5016d02c635c86b301d6281c0a582f5141e04d2031c18d000e1a2c344868d0696061c0eb82e7020602c403180ff129e23444f982f5027503fe0eb806302460432031c0e305ce228417a8ad300c603fa091c2e70246046406c847f1f222214441840b1612114c0b24123902e205417a8165027a25ea086c7f70ff2059417a85d7021a23f2058c18d000e1a2c344834b0d7202c4417882d02ca175c0dd826481630d2c0c6814b024605041778135016202cc2fd8329077a0cec5644141869606340c38813101e0bd40b28979027b175c08641238fe61fd40b282f50bae23ec086cf5d065215747474103869614642ee8dfb04ca05942b08f5c8187009c17e82f502420d4c19384c90206030c4ed894f11a2031c50589f314063ddc03485030c9213bc7b087df0a361ee44fc89eb091227f423784988187009c17e812106a60c9c17382f50992040c071866b03ae052c08680b7018613bc7b087df0f7200e4091813d06fe112c59d413d9342264c02d89a88247266c1bf8176818714444508007165e2b4c44f868d01fe112c27a8115167e05743dd85fd09aa030c1c340b787f202dc0ca80d482071ae4359810313ee281c2778f610fbe14743dc89fb13de102c0918a0082071acc35c814b020604d4075899f09de3d843ef87b9134a265c02d89ac82773d8c06c413582321bd42f0816a8243056c2ee82b104c904362db892109de3d843ef87b91256035c48b41038b6e24942778f610fbe1ee4497891b01af016c0ba402781c60b9c17e82f5004e06341a580070d12040c073898915f2241c55b80d7093a191c05c85d70d2e3d743ea8ca682070484099402783ae04d4086802715f224243ef8102804f043401388c913ca01a43ef84450f72277c4f089e30b1a18a40b440278d66043426480e7121a13bc7b087df004d04364c5898909de3d843ef84450f7226144c08459021904d61a9833f015504ce4c5804f1291040e22287b90b3601a40818af482470df42c6839882431ae44f389090232041c06c8ae8821b260c1be858d0732261a085c11b12762dcc57d410395c60eec57440ff927226bc5a58a5d15f2280c194837e81f722dc45d8117117103b6782811916ed03ae24189b281d31a2c68740e78f962be206bc86910d6059201fc03f01ae32cc0fe8dc881cb271435989c881c70ccc11384c5054e0c4a070c491089d037e4e4804f14c903764a9804f136d036626f841d08fd033e0678ad281af00fc0f881ef197503560a48b34819f2b5c3598ad4818f0ee435c816e80eb18fc75081ca8097012c03a40ab8a1e1f2c0558afe818b024c35c80b781261ad456d40af8b1a246a049c09315b902ae35a8b0081530f2c18b40a7814e149202fc40d00bd00ee176803a806f080c01b40a7864208ea051c1fb053d025e11a8b8d0499024e35b8ad880fb10dc03e80b6811f160c308407d886e01f2045cdbd1ce2112473a40638bf60cfc1a385fb06d20cfc07e81650986018a02fc36109c6017a040c221039501e603683f680e70f0c1be840d0df21d741ed4029805203fa013c02715e5017e1be862480b70f0c20740598a0a04743238ead1e21014616589dc8073139401c404580de048201fccb51bb207dc6e1403b8c8e341a01cc4e702ed00c606980d91935009e1bd8ae68013035c68840078012001c013827304d2017c01c834f01be042c19a40278012001c139834f05ea009c003800904d20cd42b38273069e00fc018803904ee017c0d08bef17a614f4308816501c202d42db82fd0566014401d804480a3336c7338e6d00d219741e7404581ba011406a81fd1af5011667a8ca519aa33bc04986a5034d00fe004800704d209cc19a80cb069d00e613983528063002400382731f6d00b6298803e8023054c18c4007801201e402d802d007200c401380450c22020402c833504ce0d3c1a986e1027e022c0418cd7075e004408680b500a201cc00382db05b9001e00384170245016602d8567006e00f407b89e900b212a417e8355006a3d4437082d1000d02060048031005a01e402d80270ba6176c07b833504ce0d3c1a9813f0dc2133c09e4079805a00e401880090342009c06780790b6e0bdc2fd833f06de11e42b3816480f315cc284836f01960dda039c301189d011602d826b04ea03b419a834f05f200da016c009005a01140188073019e16da039c33f1f6d018e2398342808b002401680090072009c2e485db0bb20bec067800b039a075c10e8171069e11e4308826707be05fc022405198fe31440f88c0a805b081c101802c8073009c30180510ab600242c0803100c6168c03980390b6d01ce1ac836a80c7009c02880090c06160423c81a1197a074c2ad85db17a6003400a81bd066a099c0af405180120824102802d805a0d3a026c3eb016900fe29c85e4807705040fe80af194900ce34a8693006500c6018800b07d600fc01d8009004e295402686110862018c028833480c7159c0de85e505ea003429c81d4809b16042ad8609009a039c1408129012a071c17581f305b618042d14031807e11e400481a1004e175c0188053867e0592018c3eb007e00ec004802714aa00c43088437016a014c19a836f04ce3f02029c25d05020d2c5f3818f01c90146133879e806317742e685d708f2)))) (q (q (ReplayFast.packedGroup 6 0x1e5404382531b7e3a142248e8c81c30fe428840138026050a06ec01306e102fe00980be81b3004c0b240d7802632f2067c01305310316009863a8187004c07840bd802618ba05dc01309610236009808c8173004c66240b780263b02059c0131d4502c600983be81570f0c0e583610b7e1dca042c0c5019d01f6298853300f901fe00981650a6214cc2fd845b00fb08c400a81d480f32dfc4d8402180f2096200fc1a3033e37ec18d40198166108c5c040138162004c04288a8802701f4042807f002615042a180210a8a0d6c00f8537003202aa058c07f002615042a180210a8a0d6c00f853700321a0c058807d015713dc00280aa81631a0c002807f002615042a180210a8a0d6c00f8537003201f445086b5115a02ae55680aa80fb01f403f40ab891a17945af822902f5024e17a82a280fb10a403e4085862a01fc009835d0042007c29b8019000a0fac11487230bfa05ec19a840108f218240de8fb705f609cc10d8be7010902062408efc80fb17f4200407980f2095c12a8d2880f3347c12d8dca808b08dc68b84491a9d010e12782431b6e112471e40359a46349c1248d1e804f08fc7d883a6800b00140138a54800b009c3bb800501020c1c31a863d004e0d3c1aa839d0bb600d403c84fb1bf6061c0be8f7f00863d4416f860b0c1e15f403e843b0956065c022857f081209b40bd40818982134c7bf407d85be176c2cb84270b0a01fc339822b08be011203ccfb90009018e27f865d096d016e72c86631ccd016635b80dc80ab013c4a24045998a174201dc1b901022452002c0271ea200140c6805a800b0114226803b008a2f9c0138079022a015449c8ad316ae26bc5ac8a031eee140c3248669065e01f457c814b1e22001c34686fb0dfa1c0439d86f10e261f8402c86a7165e112c59f800505d202e4079845d162a2db43664005846602d40d982b905260c2416b85ab0aee00142f5405580f200ec5f385b700b601541e74059822a2b4c7e181a9029e2c5430e849b036602e452e403b808a11345f3802700f201642db8511019e0d3c193803b0dfa018c295403b82361bc438986f50ad200ec05a8065037e1ea2031c1b900fa039a02cc079004e02dc1aa404597ce009c1b2800700f216dc1aa834f02fa0c9c02283cf00aa033c5a58b5716b2280c34686850d12192403e8af91e221bec37e87010b2a1bc43f080e101721a9c07c80b50bce02ec0d985e30c1501560be80c5018e044c06a84670f123ac403e8f11015501160138079069e0c9c1aa817d0b6e001c5f38365046602dc28880cf1f0a10f42958045064a1d042d8807d01ce018c788805900aa1bf4389803a808b009c1a7832706aa05f405b80cf0a220bb4295811b1f0a3d9c003868d0d121acc18f80f900fa039c04980450dfa06cc05840b7809e031a058c7130fb60ae204fc505098e06e2049ca071e222b5a03ec0271e9d01e601380bc80b70d54013c02709f6176c382405189be13740bb4045936629841bf8b4e804f12bc17d8051008a3abc013804c80a3011455a82b100a20992022c2fb008a009c07182e714c623a451c89c705fa0bd44b28bdf1452127478886fd1d621bc43c480f3148e3b9452f804f066204845274045804e038c17382fb05fa011405a818d09de3d843ef84450f720d4c193805b01c90116337804480b701e40a5866b0072016c08c807d03721bf437880f3147a112c51f407d91be238406b88dc80b7256c4ae895900b6257a03cc95711b628c41bd8a2c808b0bec02282fb05fa0bd407182e7070619ac0a58079144a297441f884112c2239408e83291e22127400386fd08a21bc407c80f314862d84529807d0206056a03eca4b0d1a112a03cc2f505fa0bec2648103009e239c5268963144e3d142334045868a2712013c2f5004e0bf403c8ab501f237ec0c48eaf01c60b9c0908115020a0ac41328051008a031c50240459d5e06245ef84fd012626c44518b4d1662011403e8b1681270fe436c809280f30bd40138ab51d5e0ac4132805100f2031c2564079804e0bf40c48ab5056209940288121022a3abc08280f91bf6038c173805300f2144408c809f0d6622845a58b2f00fa011458a409f823206247578b4f114a2ccc022807d163101e61fc86d90189014e05580e680a3175c6fd818300a5011e08c841108d216e437684610261009e1738027008e061c0c68051141224fc4da8b570232041c06c8b3480a3011c0c6802701c6018c4698a05018e061c4a8818d140a040c4fa819500a1018e0c6818703ae013c57d893b136203b40858b5b0bf60d02023c02701c60b9c264804716ba282457f893f065a0bf44da806902323c141bf86fd16a21bc43dc8131092e2d5a023c4c9004e075c02388d3018e28143ef810f088a166c3dc89ed076a27d41dd89fe808f132401380e305ce011c1a9832700c6052c09a82fd07f214442778f610fbe11143dc89a3132a26744d580b300f1018e3e584ef1ec21f7c0878af115ca0dec4c640478a0a132401381d7128619142db84ef1ec21f7c08784450a36166c3dc892d1232230c491848917ba1ed40378119170611f2013c0e3004e030c0c3818d00c616dc058835f030e06341e785b7069619ac0eb82e7023202dc4508b59113e0cb478282f506fe1bf43808ad316961bc438987e10c920e6c27a80b901e61a9c0df8489162a) (q (ReplayFast.packedGroup 6 0x11c524837f132d00fe0378eaf031a1ee417d859b021e1f7c002803f1482147c1e2403f888a06343ef82e705f6145406d810f00de0d4c1938139045e011c01f85bd0a4e03a4523403f831a0d4c193806f071a11cc08780db0a2a0bec17387df088a011c5cf803e808f277c4c08adf145a2b840348046807f01bc0c687d901b6145417d87df088a001407d8285007e18246ed40fb887a28f452489c1147e138c336814b023903a64ca837f13d900fe757818d05f6166c397803e80df06343ec840b0f721f7c087848f1d5e0bec2cd80db0a2a04e4222800502ea04f407d85bd0c1201bc46580e9123204242c3800d1206052c09740e9800a11140c687b90fbe0bec09c8eaf01b6043c2cd87d9081614542478175027a03ec2de860900de0e3423986b3173e246a037c48f0b1a045c0ba806f078222e407483c306fa138c1bc411799ea3384124872f198d03ee0028445031a1f7c3dc82fb02723abc28a80db021e123c3ec840b02ea04f42cd87b50a4e045c09f80fb11862f740378d0081f71634314800900de03ea09fc005088a06343ef81391d5e145406d810f0f720bec2cd848f0fb2102c0ba813d022e149c48c86290d663a3448d831d0302240a08bc527022e24642df890e822f149c08b88b9124601bc00441178b1a10f42df88c3125a234c037811702321954774413d887a22cc46e88e111be231c1b084e3023204f42de85bf0a4e23a209ec37d07860de432b80728273063400282b3027a04e4368412f887a240c48d8911121e19b4271812e827b06343dc84ef088a0acc0028b8902761dc415a836d02a2025411e413b80162de209cc1c1031613b4222818502ce0d4c078869301360a6a09acd7f1a7609246b341338b66159c04b41319a92356411b8d6c80b7016c071c131049e090c07186631c71016e02d84950472106472741318262356411b8d488263049c3318129846e358a093c6631aa1009e20d8e7b0cba3a02010c02702060082078c5b301e1048e13380f1042a085c2d081ac81930a140648d2d03ee3282064c2551b2e032466041218a5a3c12066c5390199035e34c80d70a4d033629f80cc815302a400240318c4600c2078c0f1000901ce2808072823b10441e4410d842604e206bc67101ad03a60ba88b906c222da066c0d701721a6a060c0a507a9023e2c0808e80ef25944e3807714ad00c618884be80130d3434480e88003002400080cd006232a2004c0c10011036e277818d1ec102361e385d5011900d606d8035049e12f206dc0351bae09546e140d385460afa068c599096500c61db8030819b034c0668ca08183034408640098756036c004405f8182017c3b3868709b5046e24583d106a104361db83ab01923582085ce611aea08e472440838466020a03ec23300f901fe119807e801708cc25d4005800a002a016c233005903de11980f6820b08cc0e240a9846602a2081c233074503fe1198b8c81e308cc2b640ed8466116a05fc233025102be1198eb8814308cc75a409f846606f204bc2330bc902561198230812719b404f401186660042041c45b04f901865ab831d15f100ce002847a802f054c0a78092801b0154002800b049a08d42d98573001a07140c6804d014a17645288a4b0d6e2932006ca95000a002c02a800d014209541278017025a0c0c019813f1b8500ce0308005001601540194061800a002c02a8235049a16cc0654017800a002c02a8235049a16cc0658055000a002c050824f04aa08d41358e0b04ce3804352834f06a609a46cb800d1a6e15cc00b830f198203240578940802f00140058055046a099c1a783530142093c12a826b1c163804352800d04d2365c60080170192330409f8033899e042404b4017800a002c69b8235049a15cc0e489410cba17643088427086a0614019400d800a002c050825500aa093c11a824d0ae6007c2ad808304d209ac2c08bd3012a365c705800d002a005c03082671982025c05f8e0101920d4c35285a307d632b44a0893d009e2352041c0050016028412a8055049e37bc11a824d0b660fac30180831b860d2c084845a8107001400580a104aa093c02a8235049a16cc1a783551bfa15b40f38015001e33043708fcb0105039e4b08a2505da2972065c00503120712050c0050016015411a824d0b66001c043c005031a071202ac005010e15ac0de800f055a0adc005815b071e2f340c68b8d000e0154033c0591aae08dc6a34059849e090c71b4055800a021c15b815b0f8215ac0de8191179a3f2c0c680e701d603dc003800f071e2e3401280cb00160674182808b00aa20444b088bf00ce0a1471c8db71a8a00a407780a10d79015600280870ad603dc15b815b031a001c0de800f071e2f345c6800b01963f2c07387c101d60c1404580591a8a35240fc805512c5016600280870ad60adc0ad81bd071e002c0c88fcb01ce1f042b980590bb21cb2075c1331311039e00280870ad603dc15b815b031a001c0de800f071e2f340658005171a002c072c0e50117022c1278237193d0396073824f04860392073c439046e35240938d1681cb38e40938db681c7358c1218e3e811732841218cd2810f00142938567037a01043c7404581c6011412782511b0a36242248d1c80870f340218795010e08e46dc84491c950116045825b035d010e0218045035d0136026850881c7) (ReplayFast.packedGroup 6 0x26840bc80ea80333d8c095401795f226bc5018b2f167e24e40a580a50031003606d81988003000c008800b069e03c404e8099001e1ddc00280070ba616cc08281f30046055c0698187019613ec34181a300020bfc384867505c602ec1008ea906461d0436186d3002e34dc331800d03ae3b6c519400d899e00345b1838100da2e445cc8bbb00560cdc1ca804a802f000417f801100161ddc00280070d0613ec001834f01e202740f982e30b660414011815706461d042d885d3034602ec18580d30c0616642c0800d173a04d45d282e117510006001801100160d3c07880990b660ce40028105030e032c2b987770b8e099c09184cf001a005c3048001009a07b40ed401781a634dc096866311ce258c5328a4d146e039c09089c48017004400185b3000a002c04b85670ac60d3c19c80aa80230bec00b801b09f6004415a87088023000c2d9801b01960014082818701fe133c04c80870022001c1a5800d07ea15cc27d85c7005218243028d37026a1a9401680c901be2982016c8d505ea0b4a014c0ff013207cc000804d0052180c13583028053174c2d981a301da184404782eb0172040a00dc02906a606340148003000a006c07f8099002a005c2d980970ab600441a9879f0dc200b4302826b0bf600041818fe0805b001407682f500f900a60028011069600d200dc01b045a000a00dc02f031a001c0028011000603c401785b3012e156c2b18039002e06340168f53086a00a400d83f4805f00140088034805b05f40614029800600147a980f1002216cc04b85630ab600d40028255049e380421a818d0072006e3448028802f001400881f3000616cc0ad8417031a0d2c00380230016025c2ad85630aca00e421a82bf0d12005c5c7801b1ea600b412782551c0636d42248b50805b001c344800507ea00a617a8f690109006e00280ff003601da011ce9109f62f340b184d1020500460448003866a000c15983350006001415b82ad0046019c008802f1a2e35140ad818d082e3f2c2b38131005a03dc04580e5005207e44b089450d92013c39b82f2805b0cd400180050ace007c01685ad012e17dc062402d866a000c00282b7036a159c00f802d016e13ec27a800b0c8100b601783350006001415b82ad0046019c008815b0312063419a82b71a2e04c40778d451d22159c00f8033005a002c04b80370116039401486e70d92066c39b80e90146081407a4037817e015c03d805d019e0f9c21d40338092075c19a8567003e172406e84eb0b32073c07d80f5024e0244074402f800a0cd400182b71d220ab4011824f00ce00442b3801f0566042c01784fb001a172406e84eb02c6075c0da856f0b32043c0598e3f00b601240e7854b1c3e05142c7402f800a008c00183350566042c15b82ad00ce00441278db701de00bc0ad8189031a105c7e585670276111c60381010dce1b2437b873700660c7401e80e5017e03dc01b805b03ae049470f403d918602944ce40339b6e03bc075822301ca0b1c07b82031c3d008e19a8003056e056c0c6800680230cd40018005056e056c0c68011046e001a008c011066a000c1568d57000a0cd400182b70022356c0ad818d082e3f2c182802300060cd41598d5b000a0adc7488567003e1a0c2e4805501ba13ac19181d70ade1664210874101c603d42a5838880470cd41598305056e056c2b3801f012e04ec2d684f5180e03ac072803d179202da008c005066a000c15b815b031a090c0034003800a0cd4008804703ae0ac415583cd0ace07d400f803300b20fcc0c6815702b2001c127810b0486008c2d7809701ae15bc2cc80031c7d016602c8e5704723912019c005079a004419a82b10262197c15581090c2e011c0eb872706e6159c0fa801f006606340ab8159000e1a2407d85550c5602b439c874505e20c8c163830501d2008c0e685af01ae025a008c335000a1c9c1b983cd0ace007c0ad8417008606340c4817702ea0294008834b05f601bc02a800705ea1a2406c8f6a802300141e683350e4e0dcc021817702b606240ba80a5031a105c7e58e910262045c32f89fd1696119c1b4878916a63ac4782801115e9045e4d3894d009e26a2087c4210472093c725410b849e090c71c410980ce35aa001c54900061a2430b873f0f3103a60748d3e81f7108411b8d4e81eb35440948d7a81d3350411b8d4280df042c0378d5c80ef01dc1604063849e018a06dcba504922e6201cc0390009034e06984a704aa093c6fe40d39ab235b41248d2e8183399412a8e0481570aec18580f4813f001417d809e80ef0bd4069406f849e08dc6a6406d83fe047a020c5670082027a035cde11bba096c69240418082056a023c5670082027a004c18d00120d5201fc03f1b0e197c6b7403f8cba12e201cc4350cba34da004c139031a1ee417d87df088a3abc28a80db09de043c3ec859b00de00fc002800900720a14036858d19b633843048ce304b6328201cc2fb099601da004c40b05f6001401c8047001201b4035851f0482257431480aa808f0bec00285bd0c12011c036851f048218a40604047800a0d4c17d80fb063a08bc19f8391050a1634670403f80de3abc0c687b905f6166c3ec810f01b6145409c82e70fbe1114002803f06a60c9c07480090c1203ec18e822f008d03ee67a865d19f503a61a98327076a147c359822f067e))) (q (ReplayFast.packedGroup 5 0x5e001800b002e061c0038567000200141a58029008e03dc00e80ff01ca01e419f818707f100a619f80030016005c1a5832702fa06240c38007000a038402985b7004600cc18e814b19be04640308b5b0dfa1914378871306720214176856905aa03cc03281bf11ea2c5a00bc00507e60102005c335000600540028003000203fc00e801b00e213e40058103002e0d3c15d833f0061005e001800109f2001407f809b02c2007408a80f9002e3e545f382e705f60bd41a5802906ca038402985b70046041c0a58a0f08a10026004894280070554002802d05f60bd40bd816705660ac405780070b86056c20b8045069600bc0018053063a3daa016ca55069e0d540be832717ce0554016833f0067031c02985b707f2013c08981b90a5a0352016c167005a16d40028061000d00b60b385b5152a00cc01682b103bd00b60028355030e001c03c802d05da104a019c34f06a60bec0be802f0052101a017c005000e00bc12d824f1cdd00be6ba8d5d04a2360a016cad5063a2ada015c4450265004e0098fae803f0d3c17d800117ea006c22285d501b20d3c158807105ea0bf41a98bf5032607447688111086a002c05880070b6e008c0708085016a1a24089828500d22d5c5ad8039065e043466e401b8ac60adc19a81f3001616cc00a809700360abc054802b056e005419a85b30ac613e404b401b856e0cd42d98563002a025c00581f3003e13e42d9856300360cfc06c402b836e0ad41a74013802609241278d3480530d3c00283690bf603f400186790106193c5f84027831a3bf2011c0c70a55006e04a861b01422e1200cc5d501b1005e0c4852e802b1764000401381823582008c10f01f5003e7488ed0801b0ac409b400b801a06641278255180100265f380050d42002c2db8ee5071a063422284ef0a2a3d840048489093e2484468892b1182245c49f817509ce16fc1b0811900be10f435180728017002c0c6844500020202005c00f001612bc467400b85b2003c5f388bf152a23ec3e989070656002c49487c702ea10f448f84e30786024a005c7d3120e0e743f984fb019a03743e38175014e17d448f80010016149c34d817d0c4e134c46785cb0075003e35b87d3121219b416c87d312121f1c0ba87f709f6000449085270d36189c269800b02fa01d446889170296004c08d892a8017000420240038346001416582fb00fd000600185b303460014008800b0b8e13ec3bb8573020a032c0c380010ace01541a7833901e2005400780b7022a037407c82b70a76166438583e101a2184403281ad0816109c00b803f00c6009a00bc365002e0144289878d0de200644a789b71182) (q (ReplayFast.packedGroup 3 0x10d4344801103460d2c00c87d30011005e0c68015802a0e3423684ef0a0e002c00280271f36135c010401180160cd2006c777002d002e01280110006054c006800b0e620072007cb5703622822005c00302b2002c007834b05790096159801d8022005e7a7800280230634006c011000a003402086ee801b005c0068354802f004400b800500aa000c1f7872f145e2f9c0358085016a0ba4070401780aa00140158015845e000a008cfb70666177c001400b80060a947a7400380160054001400b8006002c2b3800107a600140038017069e0bec15282b30562027c057801d004a03fc0088067079a010c30b86890f41) (ReplayFast.packedGroup 2 0x103120052000c0170016003400a800700061f4c0a9817d069600440d1800502ce00042d9801909f2058c00d84350d1200240078023007206c43048013011a2d0420a8b17017a0a8400f4009802e002c0068015000e00140b3800302a6000427c81630036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23039 : (runProg 6 (evenMask 217) (s23039,get4 s23039 0) p23039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [40, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 33] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h94 h96 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u120 (R u96 (R u87 Z1236 87) 96) 120)
  have u26 := (R u90 Z1307 90)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,Z5302,Z1017,Z1017⟩,⟨Z2043,(R Z6302 u88 88),Z2043,Z2043⟩,⟨(R u87 Z2833 87),(R Z7426 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z186,Z4632,Z186,Z186⟩,⟨(R (R u87 Z1198 87) u88 88),Z5474,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2237 107),(R Z6585 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3153,(R Z7739 u94 94),Z3153,Z3153⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4848,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1467,(R Z5751 u124 124),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6865,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3467⟩,⟨⟨Z808,Z5003,Z808,Z808⟩,⟨(R u107 Z1818 107),Z6000,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R (R Z7007 u70 70) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4192,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1064 u23 23),Z5326,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z2072 u56 56),(R Z6366 u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2934 113),(R Z7492 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z250,(R Z4700 u124 124),Z250,Z250⟩,⟨(R u90 Z1287 90),Z5493,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2270 107),(R (R Z6719 u70 70) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3211⟩,⟨⟨(R u107 Z556 107),(R Z4880 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1541 u26 26) u32 32),Z5817,(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨(R u49 Z2490 49),(R (R Z6919 u16 16) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5039 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,(R Z6050 u70 70),Z1866,Z1866⟩,⟨(R u120 Z2673 120),(R Z7112 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4296,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z5384,Z1102,Z1102⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6430,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2993 u124 124),(R Z7574 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4748 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5679,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 Z2315 109),(R Z6781 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨Z609,(R Z4902 u124 124),Z609,Z609⟩,⟨(R u96 Z1608 96),Z5845,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2516 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3601⟩,⟨⟨(R Z957 u23 23),Z5199,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1890,(R Z6084 u70 70),Z1890,Z1890⟩,⟨(R Z2755 u56 56),(R Z7294 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4506,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5411,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u43 Z2212 43),Z6516,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3067,(R (R Z7652 u88 88) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z388,Z4792,Z388,Z388⟩,⟨Z1410,Z5718,Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R Z6824 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3382⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4947,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1742,(R Z5906 u88 88),Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R (R Z6976 u70 70) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3674⟩,⟨⟨Z994,Z5260,Z994,Z994⟩,⟨Z1990,Z6176,Z1990,Z1990⟩,⟨Z2778,(R Z7358 u16 16),Z2778,Z2778⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4092,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1024,(R Z5310 u124 124),Z1024,Z1024⟩,⟨Z2048,(R Z6314 u94 94),Z2048,Z2048⟩,⟨(R u120 Z2878 120),(R Z7430 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z191,Z4644,Z191,Z191⟩,⟨(R (R (R Z1223 u23 23) u32 32) u56 56),Z5479,(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,⟨Z2242,(R Z6596 u94 94),Z2242,Z2242⟩,⟨(R u64 Z3171 64),(R Z7788 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4856 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1492,(R Z5793 u124 124),Z1492,Z1492⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6871,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3495⟩,⟨⟨(R u96 (R u78 Z817 78) 96),Z5007,(R u96 (R u78 Z817 78) 96),(R u96 (R u78 Z817 78) 96)⟩,⟨Z1833,Z6012,Z1833,Z1833⟩,⟨Z2626,(R Z7032 u70 70),Z2626,Z2626⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4228,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1071 87),Z5361,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u120 Z2083 120),Z6380,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2958,(R Z7522 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R Z269 u14 14),(R Z4724 u124 124),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1337 90),Z5498,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2277 107),(R Z6736 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3252⟩,⟨⟨(R Z586 u16 16),Z4884,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1584,(R Z5825 u124 124),Z1584,Z1584⟩,⟨(R u49 Z2495 49),(R (R Z6928 u16 16) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3555⟩,⟨⟨Z899,(R Z5044 u124 124),Z899,Z899⟩,⟨Z1876,(R Z6058 u70 70),Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R Z7139 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3814⟩⟩,⟨⟨⟨Z88,Z4350,Z88,Z88⟩,⟨Z1106,Z5389,Z1106,Z1106⟩,⟨Z2175,Z6442,Z2175,Z2175⟩,⟨(R u43 Z3018 43),(R Z7597 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z354,Z4773,Z354,Z354⟩,⟨Z1364,Z5688,Z1364,Z1364⟩,⟨(R u109 Z2320 109),(R Z6794 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3326⟩,⟨⟨Z618,Z4926,Z618,Z618⟩,⟨(R u87 Z1616 87),Z5852,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2524 49),(R Z6961 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R Z962 u23 23),Z5207,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 Z1924 109),(R Z6108 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2762 120),(R Z7302 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3858⟩⟩,⟨⟨⟨Z158,Z4534,Z158,Z158⟩,⟨(R u87 Z1186 87),Z5445,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2223 43),Z6544,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3108 45),(R (R Z7656 u88 88) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4797,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1421,(R Z5729 u124 124),Z1421,Z1421⟩,⟨(R u109 Z2356 109),(R Z6839 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3415⟩,⟨⟨(R Z746 u16 16),Z4954,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1768,(R Z5965 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R (R Z6980 u70 70) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3683⟩,⟨⟨Z998,Z5266,Z998,Z998⟩,⟨(R Z1994 u70 70),(R Z6236 u16 16),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7368 u16 16) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z5316,Z1031,Z1031⟩,⟨Z2053,Z6336,Z2053,Z2053⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7448,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4662 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1227 u32 32) u56 56),Z5483,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u43 Z2246 43),Z6676,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3183⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4869,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1510,Z5800,Z1510,Z1510⟩,⟨(R u64 Z2449 64),(R (R Z6889 u70 70) u88 88),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3506⟩,⟨⟨Z821,Z5023,Z821,Z821⟩,⟨Z1847,(R Z6030 u70 70),Z1847,Z1847⟩,⟨(R Z2651 u56 56),(R Z7062 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4244 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1093,Z5366,Z1093,Z1093⟩,⟨(R u120 Z2091 120),(R Z6402 u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R Z2972 u26 26),(R Z7534 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z300,Z4732,Z300,Z300⟩,⟨(R u90 Z1347 90),(R Z5506 u124 124),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2299 45),Z6758,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z590 u16 16),Z4889,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 Z1599 96),Z5830,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2506 113),(R (R Z6937 u70 70) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3581⟩,⟨⟨(R Z908 u26 26),Z5049,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1882,(R (R Z6066 u70 70) u94 94),Z1882,Z1882⟩,⟨(R u113 Z2713 113),(R Z7143 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4360 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1110,Z5396,Z1110,Z1110⟩,⟨Z2179,(R (R Z6460 u88 88) u94 94),Z2179,Z2179⟩,⟨(R u107 Z3044 107),(R Z7601 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z360,(R Z4781 u124 124),Z360,Z360⟩,⟨Z1383,Z5696,Z1383,Z1383⟩,⟨(R u109 Z2324 109),Z6801,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4935,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R u96 (R Z1674 u94 94) 96) u128 128),(R Z5860 u124 124),(R (R u96 (R Z1674 u94 94) 96) u128 128),(R (R u96 (R Z1674 u94 94) 96) u128 128)⟩,⟨(R u49 Z2528 49),(R Z6966 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩,⟨⟨(R u87 Z980 87),Z5217,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1939,Z6120,Z1939,Z1939⟩,⟨Z2769,(R (R Z7323 u16 16) u94 94),Z2769,Z2769⟩,Z3862⟩⟩,⟨⟨⟨Z162,Z4546,Z162,Z162⟩,⟨(R u87 Z1190 87),(R Z5451 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2228 107),Z6560,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3137 109),(R Z7669 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4808,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1435 u26 26) u32 32),Z5736,(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R u109 Z2360 109),(R Z6849 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3434⟩,⟨⟨Z750,Z4961,Z750,Z750⟩,⟨Z1778,Z5978,Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z6997 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3708⟩,⟨⟨Z1002,Z5286,Z1002,Z1002⟩,⟨Z2006,(R (R Z6248 u16 16) u88 88),Z2006,Z2006⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7401,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),Z5321,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2060,Z6352,Z2060,Z2060⟩,⟨(R u113 Z2921 113),(R Z7457 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4676,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1276 u26 26),Z5488,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2250 43),Z6696,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u43 Z519 43),Z4874,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1516 u94 94),Z5810,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2483,(R (R Z6905 u70 70) u88 88),Z2483,Z2483⟩,Z3522⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5030,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,(R Z6042 u70 70),Z1858,Z1858⟩,⟨(R u120 Z2661 120),(R Z7073 u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4256,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,Z5371,Z1098,Z1098⟩,⟨(R u120 Z2095 120),Z6412,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2989,(R Z7568 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u87 Z332 87),Z4743,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5660 u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 Z2310 45),(R Z6773 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 Z3276 64)⟩,⟨⟨Z599,(R Z4895 u124 124),Z599,Z599⟩,⟨(R u96 (R u87 Z1603 87) 96),Z5837,(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R u113 Z2511 113),(R Z6942 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3587⟩,⟨⟨(R u90 Z926 90),Z5056,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1886,(R Z6072 u70 70),Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z7218 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4368,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5402,Z1114,Z1114⟩,⟨Z2204,(R Z6484 u88 88),Z2204,Z2204⟩,⟨(R u64 Z3059 64),(R (R Z7643 u88 88) u94 94),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z369,Z4787,Z369,Z369⟩,⟨Z1388,(R Z5705 u124 124),Z1388,Z1388⟩,⟨(R u109 Z2328 109),(R Z6819 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3373⟩,⟨⟨(R u78 Z710 78),Z4943,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5867 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6972 u70 70) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3654⟩,⟨⟨Z990,Z5253,Z990,Z990⟩,⟨Z1962,(R Z6136 u94 94),Z1962,Z1962⟩,⟨(R u120 Z2774 120),(R (R Z7338 u16 16) u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3868⟩⟩,⟨⟨⟨Z176,Z4596,Z176,Z176⟩,⟨(R u87 Z1194 87),Z5459,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2233 107),(R Z6580 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3145 109),(R Z7734 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z459,Z4838,Z459,Z459⟩,⟨(R u96 Z1445 96),(R Z5744 u124 124),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6853 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3460⟩,⟨⟨Z776,Z4997,Z776,Z776⟩,⟨Z1782,Z5988,Z1782,Z1782⟩,⟨(R u49 Z2591 49),(R (R Z7003 u70 70) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3719⟩,⟨⟨Z1006,(R Z5295 u124 124),Z1006,Z1006⟩,⟨Z2020,(R Z6276 u16 16),Z2020,Z2020⟩,⟨(R u120 Z2821 120),(R Z7414 u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R Z4040 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1018,(R Z5304 u124 124),Z1018,Z1018⟩,⟨Z2044,(R Z6304 u88 88),Z2044,Z2044⟩,⟨(R u120 Z2867 120),(R Z7427 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z188,(R Z4638 u124 124),Z188,Z188⟩,⟨(R (R u87 Z1199 87) u88 88),Z5475,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 Z2238 107),(R Z6588 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3158,(R Z7777 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z486 78),Z4850,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1468,Z5752,Z1468,Z1468⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6867,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3488⟩,⟨⟨(R u96 Z809 96),Z5004,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u107 Z1819 107),Z6001,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z7012 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4212,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),Z5352,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2076,(R Z6368 u94 94),Z2076,Z2076⟩,⟨(R u113 Z2937 113),(R Z7502 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z259,Z4704,Z259,Z259⟩,⟨Z1306,Z5494,Z1306,Z1306⟩,⟨(R u107 Z2272 107),(R Z6721 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3216 64)⟩,⟨⟨Z559,Z4881,Z559,Z559⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),Z5821,(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2491 49),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3548⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5040,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1870,(R Z6052 u70 70),Z1870,Z1870⟩,⟨(R Z2678 u124 124),(R Z7119 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4304 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,Z5385,Z1103,Z1103⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6432,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,(R Z7576 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z345 87),Z4749,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1360,(R Z5684 u124 124),Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R Z6784 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3320⟩,⟨⟨Z610,Z4903,Z610,Z610⟩,⟨(R u87 Z1609 87),Z5846,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2518 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3602⟩,⟨⟨(R Z958 u23 23),Z5203,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u45 Z1892 45),(R Z6088 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2756 u56 56),(R (R Z7295 u16 16) u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3848⟩⟩,⟨⟨⟨Z139,Z4508,Z139,Z139⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R Z5415 u124 124),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨(R u43 Z2214 43),Z6528,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3070 64),(R (R Z7653 u88 88) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z397,Z4793,Z397,Z397⟩,⟨Z1411,(R Z5722 u124 124),Z1411,Z1411⟩,⟨(R u45 Z2334 45),(R Z6825 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3392⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4949 u124 124),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1754,(R Z5954 u70 70),Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R (R Z6977 u70 70) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩,⟨⟨Z995,Z5262,Z995,Z995⟩,⟨(R Z1991 u70 70),Z6180,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2780,(R (R Z7363 u16 16) u94 94),Z2780,Z2780⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R Z5311 u124 124),Z1025,Z1025⟩,⟨Z2049,(R Z6316 u94 94),Z2049,Z2049⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7431 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z192,Z4648,Z192,Z192⟩,⟨(R (R Z1224 u23 23) u56 56),Z5480,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u43 Z2243 43),Z6604,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3173 64),(R Z7789 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4857,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1503,Z5794,Z1503,Z1503⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6872,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3498⟩,⟨⟨(R u78 Z818 78),(R Z5009 u124 124),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1837,Z6016,Z1837,Z1837⟩,⟨Z2628,(R Z7044 u94 94),Z2628,Z2628⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4232,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1072 87),Z5362,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u120 Z2085 120),Z6384,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z2968 u26 26),Z7526,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z270,(R Z4726 u124 124),Z270,Z270⟩,⟨(R u90 Z1341 90),(R Z5500 u124 124),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2294 u124 124),(R Z6739 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z587 u16 16),(R Z4886 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1585,Z5826,Z1585,Z1585⟩,⟨(R u49 Z2496 49),(R Z6933 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3557⟩,⟨⟨(R Z904 u26 26),Z5045,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1877,(R Z6060 u70 70),Z1877,Z1877⟩,⟨(R u49 Z2694 49),(R Z7140 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4351,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,Z5392,Z1107,Z1107⟩,⟨Z2176,(R Z6452 u88 88),Z2176,Z2176⟩,⟨(R u107 Z3037 107),(R Z7598 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z356,Z4775,Z356,Z356⟩,⟨Z1365,(R Z5690 u124 124),Z1365,Z1365⟩,⟨(R u109 Z2321 109),Z6796,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3327⟩,⟨⟨(R u45 Z634 45),Z4928,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u96 Z1657 96),(R Z5854 u124 124),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2525 49),(R (R Z6962 u70 70) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3633⟩,⟨⟨(R u87 Z967 87),Z5213,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u109 Z1925 109),Z6112,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2763 120),(R Z7303 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3859⟩⟩,⟨⟨⟨Z159,Z4536,Z159,Z159⟩,⟨(R u87 Z1187 87),Z5446,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2225 43),Z6548,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3115 45),(R (R Z7657 u88 88) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4798,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1422,Z5730,Z1422,Z1422⟩,⟨(R u109 Z2357 109),Z6842,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3418⟩,⟨⟨(R Z747 u16 16),Z4957,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1769,(R Z5968 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2557 113),(R (R Z6983 u70 70) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3684⟩,⟨⟨Z999,(R Z5282 u124 124),Z999,Z999⟩,⟨(R Z1995 u70 70),(R Z6240 u16 16),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7375 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,Z5318,Z1035,Z1035⟩,⟨Z2054,Z6340,Z2054,Z2054⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7454 u94 94),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4664 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,(R Z5485 u124 124),Z1254,Z1254⟩,⟨(R u43 Z2247 43),Z6680,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3189⟩,⟨⟨(R u78 Z503 78),Z4870,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1513 u94 94),Z5805,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2457 u16 16),(R (R Z6892 u70 70) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3517⟩,⟨⟨(R u96 Z822 96),(R Z5026 u124 124),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1849,(R Z6032 u70 70),Z1849,Z1849⟩,⟨(R Z2653 u56 56),(R Z7064 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5367,Z1095,Z1095⟩,⟨(R u120 Z2092 120),(R Z6404 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2978,(R Z7535 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z309,Z4735,Z309,Z309⟩,⟨(R u90 Z1348 90),(R Z5507 u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2301 45),(R Z6764 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z591 u16 16),(R Z4891 u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u96 (R u87 Z1600 87) 96),Z5831,(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u113 Z2507 113),(R Z6938 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3583⟩,⟨⟨(R u90 Z920 90),Z5050,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1883,(R (R Z6067 u70 70) u94 94),Z1883,Z1883⟩,⟨(R u113 Z2714 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4362,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1111,Z5398,Z1111,Z1111⟩,⟨Z2201,(R Z6464 u88 88),Z2201,Z2201⟩,⟨(R Z3047 u124 124),(R Z7602 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z363,Z4782,Z363,Z363⟩,⟨Z1384,(R Z5699 u124 124),Z1384,Z1384⟩,⟨(R u109 Z2325 109),(R Z6806 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3353⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4936,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),(R Z5861 u124 124),(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128)⟩,⟨(R u49 Z2529 49),(R Z6967 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3641⟩,⟨⟨(R u87 Z981 87),(R Z5219 u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1943,(R Z6124 u88 88),Z1943,Z1943⟩,⟨(R u120 Z2771 120),(R Z7328 u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3863⟩⟩,⟨⟨⟨Z164,Z4548,Z164,Z164⟩,⟨(R u87 Z1191 87),Z5452,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2229 107),Z6564,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3139 109),(R Z7680 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4810 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1439 u26 26) u32 32),Z5737,(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,⟨(R u109 Z2361 109),(R Z6850 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3436⟩,⟨⟨Z758,(R Z4963 u124 124),Z758,Z758⟩,⟨Z1779,Z5980,Z1779,Z1779⟩,⟨(R u49 Z2578 49),(R Z6999 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3712⟩,⟨⟨Z1003,(R Z5289 u124 124),Z1003,Z1003⟩,⟨Z2015,(R Z6252 u16 16),Z2015,Z2015⟩,⟨(R u120 Z2818 120),(R Z7402 u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u88 88),Z5322,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2062,(R Z6356 u88 88),Z2062,Z2062⟩,⟨(R u113 Z2924 113),(R Z7458 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4684 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1278 u26 26),Z5489,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2251 43),(R Z6713 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u43 Z522 43),Z4875,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1517 u94 94),(R Z5814 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2484 u128 128),(R (R Z6908 u70 70) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5033 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R Z6044 u70 70),Z1859,Z1859⟩,⟨(R u120 Z2666 120),(R Z7086 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4280,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,Z5372,Z1099,Z1099⟩,⟨Z2097,(R Z6414 u94 94),Z2097,Z2097⟩,⟨(R u90 Z2990 90),(R (R Z7569 u88 88) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u87 Z334 87),Z4744,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5661,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 Z2312 45),(R Z6774 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩,⟨⟨Z602,Z4896,Z602,Z602⟩,⟨(R u96 Z1605 96),(R Z5840 u124 124),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2512 113),(R Z6943 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3591⟩,⟨⟨(R u90 Z927 90),Z5193,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1887,(R Z6074 u70 70),Z1887,Z1887⟩,⟨Z2731,(R (R Z7229 u88 88) u94 94),Z2731,Z2731⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4488,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1115,Z5406,Z1115,Z1115⟩,⟨Z2206,(R Z6488 u88 88),Z2206,Z2206⟩,⟨Z3061,(R Z7647 u88 88),Z3061,Z3061⟩⟩,⟨⟨Z372,Z4788,Z372,Z372⟩,⟨Z1394,(R Z5706 u124 124),Z1394,Z1394⟩,⟨Z2329,(R (R Z6820 u88 88) u94 94),Z2329,Z2329⟩,Z3375⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4944,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5868,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R (R (R Z6973 u70 70) u88 88) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3656⟩,⟨⟨Z991,(R Z5255 u124 124),Z991,Z991⟩,⟨Z1964,Z6140,Z1964,Z1964⟩,⟨(R u120 Z2775 120),(R (R Z7339 u16 16) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3874⟩⟩,⟨⟨⟨Z177,Z4600,Z177,Z177⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5461 u124 124),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2234 107),(R Z6581 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3147 109),(R Z7736 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z463,Z4844,Z463,Z463⟩,⟨(R u96 (R u90 Z1450 90) 96),Z5745,(R u96 (R u90 Z1450 90) 96),(R u96 (R u90 Z1450 90) 96)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6854 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3462⟩,⟨⟨(R u78 Z805 78),(R Z4999 u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1784,Z5992,Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R (R Z7004 u70 70) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3721⟩,⟨⟨Z1007,Z5297,Z1007,Z1007⟩,⟨Z2021,(R Z6284 u16 16),Z2021,Z2021⟩,⟨(R u120 (R u87 Z2822 87) 120),Z7419,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4060,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1019,Z5305,Z1019,Z1019⟩,⟨Z2046,Z6308,Z2046,Z2046⟩,⟨(R u120 Z2869 120),(R Z7428 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z189,(R Z4640 u124 124),Z189,Z189⟩,⟨Z1213,Z5476,Z1213,Z1213⟩,⟨(R u107 Z2240 107),(R Z6592 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3162 64),(R Z7778 u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4853,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1471,Z5790,Z1471,Z1471⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6869,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3489⟩,⟨⟨(R u96 Z813 96),Z5005,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u107 Z1827 107),Z6006,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z7018 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3741⟩⟩,⟨⟨⟨Z35,Z4220,Z35,Z35⟩,⟨(R Z1068 u23 23),Z5358,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u120 Z2078 120),Z6372,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2942,(R (R Z7503 u88 88) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z263,Z4708,Z263,Z263⟩,⟨(R u90 Z1335 90),(R Z5496 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2273 107),(R (R Z6722 u70 70) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3220 64)⟩,⟨⟨Z565,Z4882,Z565,Z565⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),Z5822,(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2492 49),(R (R Z6922 u16 16) u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3551⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5041,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1873,(R (R Z6054 u70 70) u88 88),Z1873,Z1873⟩,⟨Z2681,(R Z7128 u94 94),Z2681,Z2681⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4308,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,(R Z5387 u124 124),Z1104,Z1104⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6438,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3005 43),(R Z7579 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z348,Z4750,Z348,Z348⟩,⟨Z1361,Z5685,Z1361,Z1361⟩,⟨(R u109 Z2317 109),Z6787,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3322⟩,⟨⟨Z611,Z4921,Z611,Z611⟩,⟨(R u87 Z1612 87),(R Z5850 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2520 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3604⟩,⟨⟨(R Z959 u23 23),(R Z5205 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1905 45),(R Z6092 u70 70),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2757 u56 56),(R Z7297 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3849⟩⟩,⟨⟨⟨Z141,Z4520,Z141,Z141⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z5416 u124 124),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨(R u43 Z2216 43),(R Z6536 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3076,(R (R Z7654 u88 88) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4794,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1412,Z5723,Z1412,Z1412⟩,⟨(R u45 Z2335 45),(R Z6830 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3395⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4950,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1755,(R Z5956 u70 70),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R (R Z6978 u70 70) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩,⟨⟨Z996,Z5263,Z996,Z996⟩,⟨(R Z1992 u70 70),Z6204,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2785,(R (R Z7365 u16 16) u94 94),Z2785,Z2785⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z5312,Z1029,Z1029⟩,⟨Z2050,Z6320,Z2050,Z2050⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7432 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z193,Z4652,Z193,Z193⟩,⟨(R (R (R Z1225 u23 23) u32 32) u56 56),Z5481,(R (R (R Z1225 u23 23) u32 32) u56 56),(R (R (R Z1225 u23 23) u32 32) u56 56)⟩,⟨(R u43 Z2244 43),Z6612,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3174 64),(R Z7792 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u78 Z498 78),Z4858,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1506,Z5795,Z1506,Z1506⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6876,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3500⟩,⟨⟨(R u96 (R u78 Z819 78) 96),Z5010,(R u96 (R u78 Z819 78) 96),(R u96 (R u78 Z819 78) 96)⟩,⟨Z1840,Z6020,Z1840,Z1840⟩,⟨Z2648,(R Z7060 u16 16),Z2648,Z2648⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4234,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),Z5364,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u120 Z2087 120),Z6388,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2970 u26 26),(R Z7532 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4728 u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u90 Z1342 90),Z5501,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2297 45),Z6742,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z588 u16 16),Z4887,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1588,Z5827,Z1588,Z1588⟩,⟨(R u49 Z2499 49),(R (R Z6934 u70 70) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3559⟩,⟨⟨(R Z905 u26 26),Z5046,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1879,(R Z6064 u70 70),Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7141 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,(R Z5394 u124 124),Z1108,Z1108⟩,⟨Z2177,(R Z6456 u88 88),Z2177,Z2177⟩,⟨(R u107 Z3041 107),(R Z7599 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z357,Z4778,Z357,Z357⟩,⟨Z1369,Z5691,Z1369,Z1369⟩,⟨(R u109 Z2322 109),(R Z6797 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3328⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4931,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u96 (R (R Z1672 u88 88) u94 94) 96),Z5855,(R u96 (R (R Z1672 u88 88) u94 94) 96),(R u96 (R (R Z1672 u88 88) u94 94) 96)⟩,⟨(R u49 Z2526 49),(R Z6963 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3635⟩,⟨⟨(R u87 Z969 87),Z5215,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1930 109),Z6116,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2764 120),(R (R Z7311 u16 16) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3860⟩⟩,⟨⟨⟨Z160,(R Z4542 u124 124),Z160,Z160⟩,⟨(R u87 Z1188 87),Z5448,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2226 107),Z6552,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3121 45),(R (R Z7658 u88 88) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z406,Z4804,Z406,Z406⟩,⟨Z1423,Z5731,Z1423,Z1423⟩,⟨(R u109 Z2358 109),Z6843,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3432⟩,⟨⟨(R Z748 u16 16),Z4959,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,Z5972,Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R (R Z6992 u70 70) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3690⟩,⟨⟨Z1000,Z5283,Z1000,Z1000⟩,⟨Z1996,(R Z6242 u16 16),Z1996,Z1996⟩,⟨(R u120 Z2815 120),(R Z7386 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4110 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u88 88),Z5319,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2056,Z6344,Z2056,Z2056⟩,⟨Z2893,(R Z7455 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z206 1),Z4668,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1267,Z5486,Z1267,Z1267⟩,⟨(R u43 Z2248 43),Z6684,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3201⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4871,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1514 u94 94),(R Z5808 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2479,(R Z6895 u70 70),Z2479,Z2479⟩,Z3519⟩,⟨⟨(R u96 Z823 96),Z5027,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1853,(R Z6036 u70 70),Z1853,Z1853⟩,⟨(R Z2654 u56 56),(R Z7066 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4252,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1096,Z5368,Z1096,Z1096⟩,⟨Z2093,Z6406,Z2093,Z2093⟩,⟨(R u90 Z2979 90),(R Z7536 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z323 u23 23),Z4736,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1349 90),Z5508,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2306 45),(R (R Z6767 u16 16) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3267 64)⟩,⟨⟨Z596,Z4892,Z596,Z596⟩,⟨(R u96 Z1601 96),(R Z5835 u124 124),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2508 113),(R Z6940 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3585⟩,⟨⟨(R u90 Z923 90),(R Z5054 u124 124),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1884,(R (R Z6068 u70 70) u94 94),Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R Z7190 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4364,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1112,(R Z5400 u124 124),Z1112,Z1112⟩,⟨Z2202,(R Z6476 u88 88),Z2202,Z2202⟩,⟨(R u64 Z3053 64),(R Z7603 u94 94),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z365,Z4783,Z365,Z365⟩,⟨Z1385,Z5700,Z1385,Z1385⟩,⟨(R u109 Z2326 109),(R Z6809 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3357⟩,⟨⟨(R u109 Z660 109),Z4937,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R u96 (R (R Z1677 u88 88) u94 94) 96) u128 128),Z5862,(R (R u96 (R (R Z1677 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u94 94) 96) u128 128)⟩,⟨(R u49 Z2530 49),(R Z6969 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3652⟩,⟨⟨Z986,Z5220,Z986,Z986⟩,⟨Z1955,Z6132,Z1955,Z1955⟩,⟨(R u120 Z2772 120),(R (R Z7333 u16 16) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3864⟩⟩,⟨⟨⟨Z165,Z4550,Z165,Z165⟩,⟨(R u87 Z1192 87),Z5453,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2230 107),(R Z6572 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3141 109),(R Z7683 u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4811,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u90 Z1440 90) 96),(R Z5740 u124 124),(R u96 (R u90 Z1440 90) 96),(R u96 (R u90 Z1440 90) 96)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6851 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3437⟩,⟨⟨Z773,Z4964,Z773,Z773⟩,⟨Z1780,(R Z5981 u88 88),Z1780,Z1780⟩,⟨(R u49 Z2579 49),(R (R Z7001 u70 70) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3715⟩,⟨⟨Z1004,Z5290,Z1004,Z1004⟩,⟨Z2017,(R (R Z6260 u16 16) u94 94),Z2017,Z2017⟩,⟨(R u120 Z2819 120),Z7406,(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4118,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u88 88),(R Z5324 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2064,Z6360,Z2064,Z2064⟩,⟨(R u113 Z2928 113),(R Z7459 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4688,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1279 u26 26),(R Z5491 u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2252 43),(R Z6716 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u43 Z531 43),Z4877,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1528,(R Z5815 u124 124),Z1528,Z1528⟩,⟨(R Z2485 u128 128),(R Z6913 u70 70),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5034,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,(R Z6046 u70 70),Z1862,Z1862⟩,⟨(R u120 Z2667 120),(R Z7098 u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4288,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1100,Z5382,Z1100,Z1100⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6416 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2991 90),(R Z7571 u88 88),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u87 Z336 87),Z4745,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5662,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 Z2313 109),(R Z6777 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3317⟩,⟨⟨Z605,Z4897,Z605,Z605⟩,⟨(R u96 (R u87 Z1606 87) 96),Z5841,(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u113 Z2513 113),(R Z6944 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3598⟩,⟨⟨Z932,Z5196,Z932,Z932⟩,⟨Z1888,(R Z6076 u70 70),Z1888,Z1888⟩,⟨Z2734,(R Z7234 u88 88),Z2734,Z2734⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4496,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R Z5409 u124 124),Z1128,Z1128⟩,⟨(R u43 Z2210 43),Z6496,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u64 Z3063 64),(R Z7648 u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4790,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1395,Z5707,Z1395,Z1395⟩,⟨(R u45 Z2330 45),(R Z6821 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3376⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4945,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5872 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6974 u70 70) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩,⟨⟨Z992,Z5256,Z992,Z992⟩,⟨Z1967,Z6156,Z1967,Z1967⟩,⟨(R u120 Z2776 120),(R (R Z7353 u16 16) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3875⟩⟩,⟨⟨⟨Z180,Z4604,Z180,Z180⟩,⟨(R (R u87 Z1196 87) u88 88),Z5462,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2235 107),(R Z6582 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3150 109),(R Z7737 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z474,(R Z4846 u124 124),Z474,Z474⟩,⟨(R u96 (R u90 Z1451 90) 96),Z5746,(R u96 (R u90 Z1451 90) 96),(R u96 (R u90 Z1451 90) 96)⟩,⟨Z2382,Z6857,Z2382,Z2382⟩,Z3463⟩,⟨⟨(R u96 (R u78 Z806 78) 96),Z5000,(R u96 (R u78 Z806 78) 96),(R u96 (R u78 Z806 78) 96)⟩,⟨(R u43 Z1789 43),(R Z5993 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R (R Z7005 u70 70) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3724⟩,⟨⟨Z1008,(R Z5300 u124 124),Z1008,Z1008⟩,⟨Z2026,Z6296,Z2026,Z2026⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7424 u88 88),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4080,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z5306,Z1023,Z1023⟩,⟨Z2047,Z6312,Z2047,Z2047⟩,⟨(R u120 Z2872 120),(R Z7429 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z190,Z4642,Z190,Z190⟩,⟨(R (R Z1222 u23 23) u32 32),(R Z5478 u124 124),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨(R u107 Z2241 107),(R Z6594 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3169 64),(R Z7779 u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4854,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1472,Z5791,Z1472,Z1472⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6870,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3491⟩,⟨⟨(R u96 (R u78 Z815 78) 96),Z5006,(R u96 (R u78 Z815 78) 96),(R u96 (R u78 Z815 78) 96)⟩,⟨(R u107 Z1828 107),Z6008,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z7029 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1070 87),(R Z5360 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u120 Z2081 120),Z6376,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2946,(R Z7507 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z268 u14 14),(R Z4722 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u90 Z1336 90),Z5497,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2275 107),(R Z6725 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3237⟩,⟨⟨Z579,Z4883,Z579,Z579⟩,⟨Z1572,Z5823,Z1572,Z1572⟩,⟨(R u49 Z2494 49),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3553⟩,⟨⟨Z883,Z5042,Z883,Z883⟩,⟨Z1875,(R (R Z6056 u70 70) u88 88),Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R Z7138 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3813⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4349,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1105,Z5388,Z1105,Z1105⟩,⟨Z2155,Z6440,Z2155,Z2155⟩,⟨(R u43 Z3009 43),(R Z7588 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z353,Z4768,Z353,Z353⟩,⟨Z1362,Z5686,Z1362,Z1362⟩,⟨(R u109 Z2319 109),Z6788,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3324⟩,⟨⟨Z615,Z4922,Z615,Z615⟩,⟨(R u87 Z1613 87),(R Z5851 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2521 113),(R Z6960 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩,⟨⟨Z960,Z5206,Z960,Z960⟩,⟨(R u109 Z1918 109),(R Z6096 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2760 u56 56),(R (R Z7298 u16 16) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3854⟩⟩,⟨⟨⟨Z147,Z4528,Z147,Z147⟩,⟨(R u87 Z1185 87),Z5417,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2222 43),Z6540,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3105,(R (R Z7655 u88 88) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4796 u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1413,Z5724,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6833,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3412⟩,⟨⟨Z724,Z4951,Z724,Z724⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R (R Z6979 u70 70) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3682⟩,⟨⟨Z997,(R Z5265 u124 124),Z997,Z997⟩,⟨(R Z1993 u70 70),Z6216,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2787,(R (R Z7366 u16 16) u94 94),Z2787,Z2787⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4102,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,Z5315,Z1030,Z1030⟩,⟨Z2051,Z6332,Z2051,Z2051⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7444 u94 94),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z194,Z4656,Z194,Z194⟩,⟨(R (R (R Z1226 u23 23) u32 32) u56 56),Z5482,(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z1226 u23 23) u32 32) u56 56)⟩,⟨(R u43 Z2245 43),Z6624,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3176,Z7813,Z3176,Z3176⟩⟩,⟨⟨(R u90 Z501 90),Z4868,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1507,(R Z5799 u124 124),Z1507,Z1507⟩,⟨Z2435,Z6879,Z2435,Z2435⟩,Z3501⟩,⟨⟨(R u96 Z820 96),Z5011,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1841,Z6024,Z1841,Z1841⟩,⟨(R Z2650 u56 56),(R Z7061 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4236,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1083 87),Z5365,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u120 Z2089 120),Z6396,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R Z2971 u26 26),(R Z7533 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z273 u14 14),Z4730,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u90 Z1343 90),Z5502,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2298 45),(R Z6755 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z589,Z4888,Z589,Z589⟩,⟨Z1591,(R Z5829 u124 124),Z1591,Z1591⟩,⟨(R u49 Z2505 49),(R Z6936 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩,⟨⟨Z906,(R Z5048 u124 124),Z906,Z906⟩,⟨Z1881,(R (R Z6065 u70 70) u94 94),Z1881,Z1881⟩,⟨(R u113 Z2712 113),(R Z7142 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4358 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1109,Z5395,Z1109,Z1109⟩,⟨Z2178,(R (R Z6458 u88 88) u94 94),Z2178,Z2178⟩,⟨(R u107 Z3042 107),(R Z7600 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z359,Z4779,Z359,Z359⟩,⟨Z1371,Z5692,Z1371,Z1371⟩,⟨(R u109 Z2323 109),Z6800,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4934 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R u96 (R (R Z1673 u88 88) u94 94) 96) u128 128),Z5856,(R (R u96 (R (R Z1673 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u94 94) 96) u128 128)⟩,⟨(R u49 Z2527 49),(R Z6964 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3637⟩,⟨⟨Z972,Z5216,Z972,Z972⟩,⟨(R u109 Z1931 109),Z6118,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2768,(R (R Z7320 u16 16) u88 88),Z2768,Z2768⟩,Z3861⟩⟩,⟨⟨⟨Z161,(R Z4544 u124 124),Z161,Z161⟩,⟨(R u87 Z1189 87),Z5449,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2227 107),Z6556,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3134 109),(R Z7663 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u1 Z414 1),Z4807,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1433,(R Z5735 u124 124),Z1433,Z1433⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6848 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3433⟩,⟨⟨(R Z749 u16 16),Z4960,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1774,Z5976,Z1774,Z1774⟩,⟨Z2575,(R Z6996 u70 70),Z2575,Z2575⟩,Z3707⟩,⟨⟨Z1001,Z5284,Z1001,Z1001⟩,⟨Z1997,(R Z6244 u16 16),Z1997,Z1997⟩,⟨(R u120 Z2816 120),(R Z7399 u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),Z5320,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2058,Z6350,Z2058,Z2058⟩,⟨(R u49 Z2902 49),(R Z7456 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4672,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1275 u26 26),Z5487,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2249 43),Z6692,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u90 Z505 90),(R Z4873 u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1515 u94 94),Z5809,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2482 u128 128),(R Z6904 u70 70),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5028,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z6040 u16 16) u70 70),Z1856,Z1856⟩,⟨(R u120 Z2660 120),(R Z7070 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4254,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1097,(R Z5370 u124 124),Z1097,Z1097⟩,⟨(R u120 Z2094 120),Z6410,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u90 Z2982 90),(R Z7567 u88 88),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u87 Z329 87),Z4742,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1353 90),Z5658,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2308 45),(R Z6772 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u64 Z3270 64)⟩,⟨⟨Z597,Z4893,Z597,Z597⟩,⟨(R u96 Z1602 96),(R Z5836 u124 124),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2509 113),(R Z6941 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3586⟩,⟨⟨(R u90 Z924 90),(R Z5055 u124 124),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1885,(R Z6070 u70 70),Z1885,Z1885⟩,⟨(R u113 Z2725 113),(R Z7215 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4366,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1113,Z5401,Z1113,Z1113⟩,⟨Z2203,(R Z6480 u88 88),Z2203,Z2203⟩,⟨(R u64 Z3057 64),(R (R Z7634 u88 88) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z366,Z4784,Z366,Z366⟩,⟨Z1386,Z5701,Z1386,Z1386⟩,⟨(R u109 Z2327 109),Z6812,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩,⟨⟨(R u78 Z698 78),Z4941,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5866 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6971 u70 70) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3653⟩,⟨⟨Z989,Z5221,Z989,Z989⟩,⟨Z1956,(R Z6134 u94 94),Z1956,Z1956⟩,⟨(R u120 Z2773 120),(R (R (R Z7334 u16 16) u88 88) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3866⟩⟩,⟨⟨⟨Z174,Z4552,Z174,Z174⟩,⟨(R u87 Z1193 87),Z5455,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2232 107),(R Z6576 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3143 109),(R Z7700 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z455,Z4812,Z455,Z455⟩,⟨(R u96 Z1444 96),Z5741,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2363 109),(R Z6852 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3439⟩,⟨⟨Z774,Z4965,Z774,Z774⟩,⟨Z1781,(R Z5984 u88 88),Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R (R Z7002 u70 70) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3716⟩,⟨⟨Z1005,Z5291,Z1005,Z1005⟩,⟨Z2018,(R Z6261 u16 16),Z2018,Z2018⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7411 u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,(R Z4038 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4120,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1063 u23 23),Z5325,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2067,Z6364,Z2067,Z2067⟩,⟨(R u113 Z2930 113),(R Z7489 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4698 u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u90 Z1284 90),Z5492,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2269 107),(R Z6718 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u107 Z545 107),Z4878,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),Z5816,(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨(R Z2486 u128 128),(R (R Z6917 u16 16) u70 70),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5035,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1863,(R Z6048 u70 70),Z1863,Z1863⟩,⟨Z2670,(R (R Z7109 u88 88) u94 94),Z2670,Z2670⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4294,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,Z5383,Z1101,Z1101⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6420,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2992 90),(R Z7573 u88 88),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u87 Z340 87),Z4746,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5678,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2314 109),Z6779,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3318⟩,⟨⟨Z608,(R Z4901 u124 124),Z608,Z608⟩,⟨(R u96 (R u87 Z1607 87) 96),(R Z5844 u124 124),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u113 Z2515 113),(R Z6946 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3599⟩,⟨⟨Z936,Z5197,Z936,Z936⟩,⟨Z1889,(R Z6080 u70 70),Z1889,Z1889⟩,⟨Z2754,(R Z7261 u94 94),Z2754,Z2754⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4504 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z5410,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨(R u43 Z2211 43),Z6504,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u64 Z3065 64),(R Z7650 u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z384,Z4791,Z384,Z384⟩,⟨Z1409,Z5717,Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R Z6823 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3380⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4946,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1731,Z5902,Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R (R Z6975 u70 70) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩,⟨⟨Z993,Z5259,Z993,Z993⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨Z2777,(R Z7357 u16 16),Z2777,Z2777⟩,Z3881⟩⟩,⟨⟨⟨Z185,(R Z4612 u124 124),Z185,Z185⟩,⟨(R (R u87 Z1197 87) u88 88),Z5463,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2236 107),(R Z6584 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3151 109),(R Z7738 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4847,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1466,(R Z5750 u124 124),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6863,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3464⟩,⟨⟨(R u78 Z807 78),Z5001,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1815 107),(R Z5996 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R (R Z7006 u70 70) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩,⟨⟨Z1009,Z5301,Z1009,Z1009⟩,⟨Z2032,Z6298,Z2032,Z2032⟩,⟨(R u87 Z2828 87),(R (R Z7425 u88 88) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23039 ok23039)
