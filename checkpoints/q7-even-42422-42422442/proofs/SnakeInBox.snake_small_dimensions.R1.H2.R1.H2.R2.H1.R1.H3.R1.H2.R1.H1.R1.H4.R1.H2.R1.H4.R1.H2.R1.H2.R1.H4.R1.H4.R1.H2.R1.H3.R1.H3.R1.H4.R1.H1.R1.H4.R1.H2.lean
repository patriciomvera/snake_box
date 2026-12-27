import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s41199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980549813) (lf 7231979450987862016036) (lf 57349)) (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (node (lf 1135011022429913260) (lf 1144016568389681180) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2056415) (lf 950362887414054962) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605869320014209028) (lf 139105067180221) (lf 9445534699940041080874) (lf 79791760605869320014209028)) (node (lf 97318390292645) (lf 10939531292) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503843527) (lf 927853678659469352) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 6936714436824497684488) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 3227913) (lf 8560136024794692288562) (lf 1187857)) (node (lf 32439284424723) (lf 1134986279256293392) (lf 32439284424723) (lf 32439284424723)) (node (lf 15906611405) (lf 1144026463994642508) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429645) (lf 9445831918823750402056) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12282159239) (lf 3195205) (lf 8781713142954398154832) (lf 12282159239)) (node (lf 135801968418983) (lf 927825092565123096) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 1004400584444756004) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 9002857866071852417044) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1204363) (lf 17114783987) (lf 8781695104366632828964) (lf 1204363)) (node (lf 30239321546759) (lf 3383707) (lf 30239321546759) (lf 30239321546759)) (node (lf 140200551866551) (lf 1144027563506122780) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369933) (lf 1098994320172548156) (lf 8389369933) (lf 8389369933))) (node (node (lf 5033287691) (lf 2089087) (lf 9445669807928862441514) (lf 5033287691)) (node (lf 15906218149) (lf 13087014952) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147973) (lf 837764095133827116) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 8781397851398063046664) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559503) (lf 3178785) (lf 7674701321951836094524) (lf 114910844559503)) (node (lf 8929061900174174208146) (lf 810727104206766096) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092566125297806) (lf 950349690455752712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091565) (lf 7010609502809062080526) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671579283) (lf 3244369) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550600218) (lf 1080950779503951900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002017000365523092) (lf 950356289538883622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 6272640672762163413028) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 13221568645) (lf 2105577) (lf 8560090982201348735014) (lf 13221568645)) (node (lf 57727112241161) (lf 1080953530431176720) (lf 57727112241161) (lf 57727112241161)) (node (lf 1056829) (lf 774706003769131038) (lf 1056829) (lf 1056829)) (node (lf 876645) (lf 1044951125986181200) (lf 876645) (lf 876645))) (node (node (lf 13758734481) (lf 9445881521099197104318) (lf 7674692308155511570480) (lf 13758734481)) (node (lf 12819193999) (lf 113262784675918) (lf 12819193999) (lf 12819193999)) (node (lf 7969930299079227113608) (lf 1135006070466150452) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 6936777487219280986120) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46730922074117) (lf 3244331) (lf 8707908141265799938108) (lf 46730922074117)) (node (lf 12685058227) (lf 1143993478645809168) (lf 12685058227) (lf 12685058227)) (node (lf 44535388905489) (lf 1153037512211431432) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584177088541573222) (lf 7231862348601457147924) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 8191210140077751713934) (lf 3318163) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001260109995) (lf 819749693805658140) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728663) (lf 1004406082405629994) (lf 1728663) (lf 1728663)) (node (lf 132506789224625) (lf 7674611236765148987428) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 10134610055) (lf 16846250171) (lf 8707908129171172032550) (lf 10134610055)) (node (lf 129205167038635) (lf 107212987154460) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713432342661) (lf 1134993975838244894) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 1153055659186454644) (lf 1925283) (lf 1925283))) (node (node (lf 9731956875) (lf 17249067249) (lf 8560226095687728234544) (lf 9731956875)) (node (lf 62125695672361) (lf 7822104113566684741648) (lf 62125695672361) (lf 62125695672361)) (node (lf 12249124497688531386436) (lf 1135009369001033786) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7181262891) (lf 8707718961494147710984) (lf 7181262891) (lf 7181262891))) (node (node (lf 954862087250813074) (lf 3359031) (lf 9445669818923978719294) (lf 954862087250813074)) (node (lf 1499191) (lf 1143997876691763224) (lf 1499191) (lf 1499191)) (node (lf 132505178595473) (lf 950356288330924052) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 7010555462912068419604) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 204817) (lf 3228009) (lf 204817) (lf 204817)) (node (lf 68723570860061) (lf 837769590141796380) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777865) (lf 950363986791481392) (lf 1777865) (lf 1777865)) (node (lf 68727329415253) (lf 6936777502612443775012) (lf 68727329415253) (lf 68727329415253))))) (node (node (node (node (lf 90119) (lf 139104664461525) (lf 9002866882067200196644) (lf 90119)) (node (lf 88255274414894044227608610) (lf 3228021) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564735) (lf 1080973869248479260) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1153044112099770418) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432581) (lf 141304224653533) (lf 8560136020396645777450) (lf 84122371432581)) (node (lf 11611234469) (lf 131954482479132) (lf 11611234469) (lf 11611234469)) (node (lf 1646665) (lf 113256140750888) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 8560027915313891016712) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288473615) (lf 3211535) (lf 7231979458684443410482) (lf 3288473615)) (node (lf 92487031301390908245950482) (lf 6715326490739862650896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 1144027563506270286) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 8707601871202370748430) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10330573011789929414664) (lf 3342661) (lf 9445831958406169002064) (lf 10330573011789929414664)) (node (lf 1499289) (lf 1134990677303361560) (lf 1499289) (lf 1499289)) (node (lf 102762089264516544363790356) (lf 950373881590972452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722499121) (lf 9445588731040941719572) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597587) (lf 16577781943) (lf 9003074047650059616292) (lf 1597587)) (node (lf 10847144904496058220550) (lf 3506559) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819292319) (lf 131948912312348) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1153044112770859068) (lf 16980353237) (lf 16980353237))) (node (node (lf 1400971) (lf 115457138711704186097745982) (lf 9003074050948594499626) (lf 1400971)) (node (lf 12819243179) (lf 98966986031156) (lf 12819243179) (lf 12819243179)) (node (lf 128106595147913) (lf 1080958476085887020) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 7231889363602151653384) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559497) (lf 3260709) (lf 9445588753031174275132) (lf 114910844559497)) (node (lf 33538661834773) (lf 7822320286348798918672) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523156041) (lf 950356287525617672) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307497500845) (lf 8781496933888400261134) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12550627467) (lf 3424597) (lf 12550627467) (lf 12550627467)) (node (lf 138001528627387) (lf 98959536488476) (lf 138001528627387) (lf 138001528627387)) (node (lf 974931) (lf 1004407181648838694) (lf 974931) (lf 974931)) (node (lf 132507192074417) (lf 7010510435711887654948) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 11074183301) (lf 2056315) (lf 8560136018197622521894) (lf 11074183301)) (node (lf 57727649128457) (lf 900827138058944536) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 819742000042917918) (lf 565315) (lf 565315)) (node (lf 876611) (lf 1153044114113036368) (lf 876611) (lf 876611))) (node (node (lf 918828891648376964) (lf 70927023841393) (lf 9002857881465015205936) (lf 918828891648376964)) (node (lf 16040583335) (lf 131954482479200) (lf 16040583335) (lf 16040583335)) (node (lf 8560262142083443753096) (lf 918834385984782390) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 9002812823478508863496) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83417800140907063963435012) (lf 3457325) (lf 8781713131959281877052) (lf 83417800140907063963435012)) (node (lf 134702859460787) (lf 83565568294936) (lf 134702859460787) (lf 134702859460787)) (node (lf 62128917192777) (lf 950352989393338382) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 9002749779680795328532) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6509813789) (lf 3473761) (lf 6509813789) (lf 6509813789)) (node (lf 9224227824150619963546) (lf 1135001672419213340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023623) (lf 950373881993625642) (lf 2023623) (lf 2023623)) (node (lf 8892402629997261095088) (lf 9002776810074652622884) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13356032135) (lf 70926889558125) (lf 6567833617236861780010) (lf 13356032135)) (node (lf 1417261) (lf 100066497314844) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 94564442800168) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 9445372551661757775880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113809185431687) (lf 3187075) (lf 9445669811227397324848) (lf 113809185431687)) (node (lf 3288670225) (lf 711647907975233552) (lf 3288670225) (lf 3288670225)) (node (lf 14027432139) (lf 8855355999663247949896) (lf 14027432139) (lf 14027432139)) (node (lf 15906726059) (lf 9002893888271801679880) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3391803) (lf 9445777905315035807806) (lf 1237015)) (node (lf 11437512784544503578662) (lf 9297870665461944008728) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 132505178546321) (lf 950373880517230612) (lf 132505178546321) (lf 132505178546321)) (node (lf 1974385) (lf 8707655917696434176020) (lf 1974385) (lf 1974385))) (node (node (lf 10625756948515482959888) (lf 3195245) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 4094009373) (lf 954863182198259740) (lf 4094009373) (lf 4094009373)) (node (lf 1007709) (lf 936845485086998576) (lf 1007709) (lf 1007709)) (node (lf 68727329300533) (lf 8560090981101837107236) (lf 68727329300533) (lf 68727329300533))))) (node (node (node (node (lf 1138821) (lf 2023543) (lf 8707745998485074772004) (lf 1138821)) (node (lf 125906229502117) (lf 3449251) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 954875276826345500) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 936852082156765244) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 684626317392527492) (lf 139104664527037) (lf 9445579735936314867754) (lf 684626317392527492)) (node (lf 15906218155) (lf 139651063988252) (lf 15906218155) (lf 15906218155)) (node (lf 57729259970569) (lf 138546787385384) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 9445471630853560107016) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435957257) (lf 3227925) (lf 9002866889763781591090) (lf 5435957257)) (node (lf 102816485367955) (lf 954842291477217296) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644899552838074382) (lf 1144030862041153620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873069) (lf 6494019603950962294798) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268876937) (lf 3457353) (lf 9445804950002544263272) (lf 10268876937)) (node (lf 34638710399027) (lf 810734797835190300) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704738771093) (lf 1062965521542905892) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926083956785) (lf 8560226080294565445652) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 2483101701) (lf 17249001705) (lf 6494019617145101828134) (lf 2483101701)) (node (lf 15503646887) (lf 89619861569552) (lf 15503646887) (lf 15503646887)) (node (lf 1144019321196298398) (lf 1144046255204073500) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 778319) (lf 1062965523287736382) (lf 778319) (lf 778319))) (node (node (lf 13624270987) (lf 141304358985967) (lf 7010564485504485965872) (lf 13624270987)) (node (lf 11879637135) (lf 1135014320695902262) (lf 11879637135) (lf 11879637135)) (node (lf 128107668906181) (lf 9372080991117006307372) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 6936768480020026228744) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 3211559) (lf 8781532987974186729532) (lf 10134659219)) (node (lf 64324987412501) (lf 7600977371862391160848) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412361) (lf 1004406080123928584) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 8781587005880947834894) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 112155286634524) (lf 103916399583387) (lf 103916399583387)) (node (lf 103367511432038938879508502) (lf 1062965521677123622) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347177) (lf 8781397866791225835556) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1006706695) (lf 17114833147) (lf 9445579733737291612198) (lf 1006706695)) (node (lf 10994736881380184383522) (lf 83569326448664) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1613893) (lf 7600959365160463040542) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1099005866588143720) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 8658083953) (lf 8707718983484380266544) (lf 1171471)) (node (lf 1071961176731369638) (lf 139651063988320) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15772262603) (lf 1135007169977778230) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 7674692286165279014920) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235091) (lf 3326257) (lf 9445804925813288452156) (lf 117108257235091)) (node (lf 12685058197) (lf 837753097467166744) (lf 12685058197) (lf 12685058197)) (node (lf 101553901283135817486237712) (lf 1004407180038225934) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058063) (lf 7674593213570546450452) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253969) (lf 3162467) (lf 253969) (lf 253969)) (node (lf 4094124085) (lf 900818886352863260) (lf 4094124085) (lf 4094124085)) (node (lf 6510288981) (lf 1062972119015325738) (lf 6510288981) (lf 6510288981)) (node (lf 1990771) (lf 7010555471708161441828) (lf 1990771) (lf 1990771)))) (node (node (node (lf 40133852274697) (lf 68727329366077) (lf 7674638261661448142890) (lf 40133852274697)) (node (lf 33538124898341) (lf 109964249595932) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670170696942895236) (lf 100062001020968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 7674512142180183867400) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480971) (lf 3260675) (lf 9445777897618454413360) (lf 10671480971)) (node (lf 11216124826914660876304) (lf 819734300642738192) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121510062301381) (lf 1135017065582428232) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 9002947931467330224136) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 3350935) (lf 9445669822222513602628) (lf 10268893331)) (node (lf 12282388647) (lf 774702705234247704) (lf 12282388647) (lf 12282388647)) (node (lf 1080978823360086160) (lf 1062972117538930708) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856946225) (lf 7010564470111323176980) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 417827) (lf 3162479) (lf 417827) (lf 417827)) (node (lf 68723570810909) (lf 1144014369366392860) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007643) (lf 1044957720908464176) (lf 1007643) (lf 1007643)) (node (lf 112434676543674628493180980) (lf 7010609514903689986084) (lf 112434676543674628493180980) (lf 112434676543674628493180980))))) (node (node (node (node (lf 1138823) (lf 2023667) (lf 8707800041680603316260) (lf 1138823)) (node (lf 1026915284114751620) (lf 3416479) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823216705591) (lf 1144026463994478620) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321693) (lf 1044957721713770556) (lf 6510321693) (lf 6510321693))) (node (node (lf 900803498022609028) (lf 9445872513900345000124) (lf 8707746001783609655338) (lf 900803498022609028)) (node (lf 12685025453) (lf 100066497314856) (lf 12685025453) (lf 12685025453)) (node (lf 99135754491495030974873608) (lf 1144052852273938472) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449944167) (lf 7231871349203642138632) (lf 7449944167) (lf 7449944167))) (node (node (lf 11879456911) (lf 3375389) (lf 9002947954557074407474) (lf 11879456911)) (node (lf 133603213598867) (lf 1143993478645350416) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532717199) (lf 1144052852273938528) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091621) (lf 6936768483318561112078) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269787) (lf 3359055) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 918821190502694940) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 1099000915631702052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111225898279995991730552880) (lf 8707908119275567382548) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 4630814725) (lf 2105589) (lf 8560081975002093977638) (lf 4630814725)) (node (lf 22542605918217) (lf 89619861667856) (lf 22542605918217) (lf 22542605918217)) (node (lf 516145) (lf 837756396002148382) (lf 516145) (lf 516145)) (node (lf 1826975) (lf 1153037515835310142) (lf 1826975) (lf 1826975))) (node (node (lf 13758505099) (lf 140204578889967) (lf 9002812845468741419056) (lf 13758505099)) (node (lf 16040468623) (lf 918844288233209928) (lf 16040468623) (lf 16040468623)) (node (lf 119311039013001) (lf 900818887963639860) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454227497) (lf 8560081958509419560968) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013756563) (lf 3326247) (lf 8707800054874742849596) (lf 12013756563)) (node (lf 64324987297813) (lf 8855364976076177129488) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412305) (lf 1004417075240370184) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999))) (node (node (lf 999886538786652302) (lf 3490135) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138001528610995) (lf 131948911853596) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023641) (lf 950356289807319082) (lf 2023641) (lf 2023641)) (node (lf 141303419347121) (lf 6567806592340562624548) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 9597689991) (lf 17114816755) (lf 9002866883166711824422) (lf 9597689991)) (node (lf 12550774955) (lf 1080971123154092056) (lf 12550774955) (lf 12550774955)) (node (lf 97926681115941660810297348) (lf 927828391100006430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1099008065611399276) (lf 1990887) (lf 1990887))) (node (node (lf 9961593089371192508422) (lf 8658067553) (lf 7674728336952530599984) (lf 9961593089371192508422)) (node (lf 1071961176328683662) (lf 1144052856904466556) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1679437) (lf 927843784262795322) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 9445579717244617195528) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 3277107) (lf 9445615775728450175038) (lf 117110136316053)) (node (lf 16443154581) (lf 954846689523630104) (lf 16443154581) (lf 16443154581)) (node (lf 132505178595533) (lf 950349691261059092) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194319) (lf 8707628896098669903892) (lf 16175194319) (lf 16175194319))) (node (node (lf 6509797401) (lf 3309923) (lf 6509797401) (lf 6509797401)) (node (lf 33539064504349) (lf 98962489376796) (lf 33539064504349) (lf 33539064504349)) (node (lf 5973286937) (lf 950357389721616432) (lf 5973286937) (lf 5973286937)) (node (lf 16577880243) (lf 8707655926492527198244) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 79791760533807327459983364) (lf 141304224768237) (lf 9002803834970951778346) (lf 79791760533807327459983364)) (node (lf 59926672416805) (lf 113262784528412) (lf 59926672416805) (lf 59926672416805)) (node (lf 6912794631) (lf 109957605818408) (lf 6912794631) (lf 6912794631)) (node (lf 7315693605) (lf 6125057697579801018376) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124955783) (lf 3350935) (lf 9445804919216218685488) (lf 113810124955783)) (node (lf 132503030833297) (lf 927820693310242832) (lf 132503030833297) (lf 132503030833297)) (node (lf 15906513101) (lf 8855365009061525962828) (lf 15906513101) (lf 15906513101)) (node (lf 68726792478797) (lf 9003056017858387312648) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671546515) (lf 3506497) (lf 8707908152260916215888) (lf 10671546515)) (node (lf 12819292311) (lf 9297996766251510611992) (lf 12819292311) (lf 12819292311)) (node (lf 1745107) (lf 1004396186398179364) (lf 1745107) (lf 1745107)) (node (lf 70926084202577) (lf 9445534687845413175316) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1466531) (lf 3309935) (lf 1466531) (lf 1466531)) (node (lf 139100906021045) (lf 954865381221548060) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810635) (lf 1098994319367241776) (lf 1810635) (lf 1810635)) (node (lf 139104664576213) (lf 8707709969688055742500) (lf 139104664576213) (lf 139104664576213)))))) (node (node (node (node (node (lf 90117) (lf 16443547861) (lf 7674701308757696561188) (lf 90117)) (node (lf 29140078338053) (lf 3482023) (lf 29140078338053) (lf 29140078338053)) (node (lf 138551150198964) (lf 918844280247222300) (lf 138551150198964) (lf 138551150198964)) (node (lf 1826971) (lf 1004407182454145074) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432583) (lf 141304224719085) (lf 7010609518202224869418) (lf 84122371432583)) (node (lf 103915728511147) (lf 6442999836) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893165191) (lf 112156629106728) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 7010501413119470108680) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973577) (lf 3293449) (lf 8707709977384637136946) (lf 1140973577)) (node (lf 63225878470707) (lf 1143993478645252112) (lf 63225878470707) (lf 63225878470707)) (node (lf 8707854109071898132676) (lf 9372026965513663807564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 6272631653468280750094) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6715326495144419672198) (lf 3227973) (lf 9003074071839315427408) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 8855364980474223640600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610133) (lf 950362886474530852) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695729) (lf 9445579723841686962196) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1335435) (lf 16577880247) (lf 9003056033251550101540) (lf 1335435)) (node (lf 56628540153895) (lf 3408255) (lf 56628540153895) (lf 56628540153895)) (node (lf 12819325087) (lf 116554675683356) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1153024867290472508) (lf 6241755165) (lf 6241755165))) (node (node (lf 5033517067) (lf 70927023726655) (lf 8707908131370195288106) (lf 5033517067)) (node (lf 15906349229) (lf 138549404860456) (lf 15906349229) (lf 15906349229)) (node (lf 110514274869385) (lf 9297996777246626889772) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 9445480638052814864392) (lf 16040927463) (lf 16040927463))) (node (node (lf 11879456905) (lf 3178789) (lf 8560145037491505184828) (lf 11879456905)) (node (lf 8929061901273685835922) (lf 819734303461523472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125265038) (lf 1004392885984198664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057627309) (lf 7674692289463813898254) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671579275) (lf 3342673) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559987) (lf 1134993975837704220) (lf 105016045559987) (lf 105016045559987)) (node (lf 729159) (lf 1004399485067329574) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 6494001601647080685604) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1220741) (lf 2105561) (lf 9445534697741017825318) (lf 1220741)) (node (lf 26940786647049) (lf 89620398440472) (lf 26940786647049) (lf 26940786647049)) (node (lf 1056817) (lf 9297933719155262193694) (lf 1056817) (lf 1056817)) (node (lf 876647) (lf 1044957723055947856) (lf 876647) (lf 876647))) (node (node (lf 13758734469) (lf 9445881518900173848766) (lf 8560136023695180660784) (lf 13758734469)) (node (lf 16040583339) (lf 116559172075604) (lf 16040583339) (lf 16040583339)) (node (lf 8560226109437932765320) (lf 1144013269855109172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960348811304) (lf 7674647250169005228040) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 46732801155093) (lf 3260715) (lf 8781695117560772362300) (lf 46732801155093)) (node (lf 12148170917) (lf 9298239956233342550032) (lf 12148170917) (lf 12148170917)) (node (lf 62128917192781) (lf 1153044109281198088) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995278) (lf 7674584206371291693076) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080612377) (lf 3375457) (lf 2080612377) (lf 2080612377)) (node (lf 7010609527555859234970) (lf 837764092583575580) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827015) (lf 950363986388828202) (lf 1827015) (lf 1827015)) (node (lf 141303419117745) (lf 8560054952304818077732) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 11208351879) (lf 9372081034555501134010) (lf 8781695105466144456742) (lf 11208351879)) (node (lf 12550758539) (lf 13086556188) (lf 12550758539) (lf 12550758539)) (node (lf 125908377215173) (lf 1144001175227203614) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 1153055659991761012) (lf 1990851) (lf 1990851))) (node (node (lf 113809185431691) (lf 17249050865) (lf 8707800048277673082928) (lf 113809185431691)) (node (lf 3288702993) (lf 684626314640162832) (lf 3288702993) (lf 3288702993)) (node (lf 12249124504285802504266) (lf 1144016568389992506) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040960235) (lf 9445588724443871952904) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 3408183) (lf 8707908142365311565886) (lf 7822230218758660702340)) (node (lf 34638307680295) (lf 711652306692849688) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178579145) (lf 1004399483859370004) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 7231916391796985692180) (lf 17114718439) (lf 17114718439))) (node (node (lf 6509764625) (lf 3309929) (lf 6509764625) (lf 6509764625)) (node (lf 4094074925) (lf 900819985864507420) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 1004407182319927344) (lf 14564270233) (lf 14564270233)) (node (lf 68727329415221) (lf 7010564478907416199204) (lf 68727329415221) (lf 68727329415221))))) (node (node (node (node (lf 548883) (lf 139104664461493) (lf 9445588739837034741796) (lf 548883)) (node (lf 88255274378863047984037892) (lf 3277173) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341815) (lf 1135017065582231580) (lf 4228341815) (lf 4228341815)) (node (lf 2056395) (lf 1004407183125233724) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499205) (lf 141304224653501) (lf 8707709972986590625834) (lf 110510650499205)) (node (lf 130303739125925) (lf 138549404860444) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 116554675683368) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 8707601867903835865096) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435957263) (lf 3244303) (lf 7674701316454277955634) (lf 5435957263)) (node (lf 92487031319405306755432466) (lf 711647912404434960) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100948774286038799349235726) (lf 9372026966613175435342) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824868412175078228012) (lf 9445471634152094990350) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 84122774184073) (lf 3375433) (lf 8781713156148537688168) (lf 84122774184073)) (node (lf 1482905) (lf 1143997876692320280) (lf 1482905) (lf 1482905)) (node (lf 102762974726248130400632852) (lf 1004417077119418404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084153425) (lf 7674728321559367811092) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 7158066364012550996100) (lf 17249001717) (lf 9445795905419894161444) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 3539327) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325175) (lf 138546787385372) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 950373883335802942) (lf 16980353229) (lf 16980353229))) (node (node (lf 1663115) (lf 115457138711701987074490430) (lf 9445795908718429044778) (lf 1663115)) (node (lf 11879669903) (lf 107214464090164) (lf 11879669903) (lf 11879669903)) (node (lf 119311039013061) (lf 1135001672419639340) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 7674611221371986198536) (lf 16577847527) (lf 16577847527))) (node (node (lf 936845489248256136) (lf 3309861) (lf 7674728343549600366652) (lf 936845489248256136)) (node (lf 64325524299827) (lf 900799096754339856) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750412365) (lf 1004399483054063624) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127393965) (lf 9445579720543152078862) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 837756402512576650) (lf 3473749) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648939) (lf 100059182333980) (lf 103916399648939) (lf 103916399648939)) (node (lf 974919) (lf 950367284655325222) (lf 974919) (lf 974919)) (node (lf 141303419363537) (lf 7674593222366639472676) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 13221666949) (lf 8523849851) (lf 8707709970787567370278) (lf 13221666949)) (node (lf 10920940892388331913224) (lf 918823944382414872) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1614019) (lf 9371765731446508404766) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1062977069569114216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112161729937546) (lf 70927023841377) (lf 9445579739234849751088) (lf 112161729937546)) (node (lf 16040386703) (lf 138549404860512) (lf 16040386703) (lf 16040386703)) (node (lf 5302231115) (lf 927841585239539766) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 9445534681248343408648) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840614172431630340) (lf 3178801) (lf 9003074060844199149628) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 774702701744455704) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 1004399483456716814) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090831) (lf 9445471637450629873684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080579601) (lf 3490145) (lf 2080579601) (lf 2080579601)) (node (lf 9224218816401005428890) (lf 1144008871808172060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1630359) (lf 1004417077522071594) (lf 1630359) (lf 1630359)) (node (lf 9445818464107209818288) (lf 9445498667844487168036) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 7305658333200028598407) (lf 70926889558077) (lf 6936768498711723900970) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 107214597963804) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 1144008871808172072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 6051198663690790535176) (lf 1876069) (lf 1876069))) (node (node (lf 10671497359) (lf 3195139) (lf 8707908134668730171440) (lf 10671497359)) (node (lf 7583703081) (lf 79167521783824) (lf 7583703081) (lf 7583703081)) (node (lf 130305886871749) (lf 927851480844189768) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 8560226073697495678984) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691192343) (lf 3440955) (lf 9445795919713545322558) (lf 3691192343)) (node (lf 11437512784544503578646) (lf 954846689523728408) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1080978823360118984) (lf 1004417076045676564) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946281) (lf 9002803822876323872788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 303139) (lf 3244397) (lf 303139) (lf 303139)) (node (lf 8389107757) (lf 100062001020956) (lf 8389107757) (lf 8389107757)) (node (lf 761883) (lf 950373882396278832) (lf 761883) (lf 761883)) (node (lf 68727329169461) (lf 8707664933691781955620) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 1204357) (lf 8523800691) (lf 9002893903664964468772) (lf 1204357)) (node (lf 125905692565637) (lf 3187075) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341879) (lf 112156629106716) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 950373883201585212) (lf 6510321749) (lf 6510321749))) (node (node (lf 900799099506311300) (lf 139104127525053) (lf 8707718980185845383210) (lf 900799099506311300)) (node (lf 103915728511141) (lf 89620801650718) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874249) (lf 139646433230888) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 6494001586253917896712) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398537) (lf 3277077) (lf 9445588747533616136242) (lf 44533509398537)) (node (lf 133603213615283) (lf 79171279978512) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405666967755) (lf 9372081013107238862932) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639757) (lf 6936741461720796839950) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14563877013) (lf 3375437) (lf 9445831971600308535400) (lf 14563877013)) (node (lf 34638710399019) (lf 819741997224149020) (lf 34638710399019) (lf 34638710399019)) (node (lf 121510330671253) (lf 1062972118612672548) (lf 121510330671253) (lf 121510330671253)) (node (lf 111225898279995991999184976) (lf 8707800032884510294036) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 4630585349) (lf 2105591) (lf 6936741474914936373286) (lf 4630585349)) (node (lf 15503515783) (lf 79169333723152) (lf 15503515783) (lf 15503515783)) (node (lf 4228358193) (lf 1144052852273938460) (lf 4228358193) (lf 4228358193)) (node (lf 1040479) (lf 1062972120357503038) (lf 1040479) (lf 1040479))) (node (node (lf 11476885643) (lf 141304358985919) (lf 7674647272159237783600) (lf 11476885643)) (node (lf 16040468647) (lf 1144021519950659638) (lf 16040468647) (lf 16040468647)) (node (lf 119310502109321) (lf 819754094670823476) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 7010555456314998652936) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403094675) (lf 3227943) (lf 9002893916859104002108) (lf 10403094675)) (node (lf 33538661720085) (lf 918813495263854608) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434569) (lf 1004407179635572744) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368015970476) (lf 9445669792535699652622) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 4228112399) (lf 3408215) (lf 4228112399) (lf 4228112399)) (node (lf 138001394393259) (lf 113254932480028) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777875) (lf 1098994318696153126) (lf 1777875) (lf 1777875)) (node (lf 132507057856721) (lf 9002758795676143108132) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2617319431) (lf 16980599027) (lf 7231979452087373643814) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 89620398997528) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 46734412161093) (lf 900806793335734302) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1153049062116687976) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 8658083937) (lf 8781505959779352690736) (lf 43432789811215)) (node (lf 1071953479747289230) (lf 1135039058432458864) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 15772278987) (lf 1144014369366736950) (lf 15772278987) (lf 15772278987)) (node (lf 16175145161) (lf 8560136001704948105224) (lf 16175145161) (lf 16175145161))) (node (node (lf 117110136283283) (lf 3162419) (lf 9445831947411052724284) (lf 117110136283283)) (node (lf 16443220149) (lf 900803493189877784) (lf 16443220149) (lf 16443220149)) (node (lf 101553901350691461298487312) (lf 950367283044712462) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194343) (lf 9445480644649884631060) (lf 16175194343) (lf 16175194343))) (node (node (lf 6509813777) (lf 3195235) (lf 6509813777) (lf 6509813777)) (node (lf 4094124077) (lf 918833285130780700) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 1071972721200316458) (lf 5973385289) (lf 5973385289)) (node (lf 7852679219) (lf 7231916400593078714404) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 40134926016521) (lf 114852675792889672658288700) (lf 8560081977201117233194) (lf 40134926016521)) (node (lf 59926403964965) (lf 112161125400604) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 102261024309288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 8559955857719852957704) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955787) (lf 3293443) (lf 8781713125362212110384) (lf 113810124955787)) (node (lf 11879686289) (lf 837748699420655632) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323589) (lf 1144024264971386952) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 9445669789237164769288) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 3375425) (lf 8707908145663846449220) (lf 10671562903)) (node (lf 12282388631) (lf 810731502253277208) (lf 12282388631) (lf 12282388631)) (node (lf 1080978823225868432) (lf 1153044110086504468) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 70926084202601) (lf 7674647256766074994708) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1351843) (lf 3211631) (lf 1351843) (lf 1351843)) (node (lf 68723570745373) (lf 900822184887795740) (lf 68723570745373) (lf 68723570745373)) (node (lf 104576584825608356753915930) (lf 1062965522348212272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549875) (lf 7231970443788607258660) (lf 16980549875) (lf 16980549875))))) (node (node (node (node (lf 1204359) (lf 2089207) (lf 9002947946860493013028) (lf 1204359)) (node (lf 1026919682161262724) (lf 3441021) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 69823216672799) (lf 113256140750876) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 1062965523153518652) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 9445872513899808129212) (lf 8560226092389193351210) (lf 1138699)) (node (lf 130304812916909) (lf 102265520603176) (lf 130304812916909) (lf 130304812916909)) (node (lf 99135754527527676485877768) (lf 810742497369554988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 7674593206973476683784) (lf 7047274535) (lf 7047274535))) (node (node (lf 14026940559) (lf 3391773) (lf 8707908135768241799218) (lf 14026940559)) (node (lf 6863008549520194945170) (lf 774698307187736592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532684431) (lf 9372081028500401651824) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 7674638246268285353998) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3959660571) (lf 3408207) (lf 3959660571) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 927828389891653660) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8117540287063797563540) (lf 1153037514090479652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279994892218925104) (lf 9003056024455457079316) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 1122437) (lf 2007273) (lf 9002803832771928522790) (lf 1122437)) (node (lf 57727112241189) (lf 878304191582781456) (lf 57727112241189) (lf 57727112241189)) (node (lf 8657559601) (lf 927828389891735582) (lf 8657559601) (lf 8657559601)) (node (lf 8657838161) (lf 1153044112905076798) (lf 8657838161) (lf 8657838161))) (node (node (lf 13758734475) (lf 9445881521099734106334) (lf 9445534703238575964208) (lf 13758734475)) (node (lf 12819194023) (lf 927851487487967304) (lf 12819194023) (lf 12819194023)) (node (lf 128107132035209) (lf 7822338320538517733428) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 8707655911099364409352) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7748434236364146507923) (lf 3424553) (lf 8781587031169715273788) (lf 7748434236364146507923)) (node (lf 11363464594523139899412) (lf 954842292282884112) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 62127843434513) (lf 1044951121154342920) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574799) (lf 6567779561946705330196) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 999903581552459926) (lf 3359067) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911211163) (lf 138546786926620) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777815) (lf 1004399485335765034) (lf 1777815) (lf 1777815)) (node (lf 132507057660081) (lf 6936741473815424745508) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 10134560903) (lf 17114816747) (lf 9445588740936546369574) (lf 10134560903)) (node (lf 11611234443) (lf 1135014318682636312) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 8855364983772758523934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1099008066416705644) (lf 1892547) (lf 1892547))) (node (node (lf 9961593097067841052682) (lf 8657969249) (lf 8560172052492199690288) (lf 9961593097067841052682)) (node (lf 1450033) (lf 684626310076760080) (lf 1450033) (lf 1450033)) (node (lf 59928820162629) (lf 954865382027067450) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255283307) (lf 7231979435594699227144) (lf 8255283307) (lf 8255283307))) (node (node (lf 117110136283269) (lf 3375413) (lf 8560226103384309628990) (lf 117110136283269)) (node (lf 134702859460757) (lf 83569326391320) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912858316945) (lf 1004392886789505044) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485263) (lf 9445498659048394145812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 237585) (lf 3342691) (lf 237585) (lf 237585)) (node (lf 68723570860085) (lf 1080962874132037660) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368585) (lf 846773492539424816) (lf 14564368585) (lf 14564368585)) (node (lf 16846315699) (lf 8781442902787499622436) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 79791760605864921497911300) (lf 141304224768189) (lf 9445525692740786323498) (lf 79791760605864921497911300)) (node (lf 59927477755949) (lf 116559171977244) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893181639) (lf 1080973869248479272) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 6272631650169745866760) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892706439) (lf 3514795) (lf 9445831940813982957616) (lf 13892706439)) (node (lf 131953275011216) (lf 954842291477118992) (lf 131953275011216) (lf 131953275011216)) (node (lf 130306960629957) (lf 954875277631717452) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 9445777875628221857800) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282159251) (lf 3522881) (lf 8781695128555888640080) (lf 12282159251)) (node (lf 16577454263) (lf 7822320290746845429784) (lf 16577454263) (lf 16577454263)) (node (lf 1728707) (lf 950356289404665892) (lf 1728707) (lf 1728707)) (node (lf 70926084202545) (lf 7231970434992514236436) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1351717) (lf 3342703) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 102261024309276) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056413) (lf 1099000916437008432) (lf 2056413) (lf 2056413)) (node (lf 139104664576181) (lf 8781496945983028166692) (lf 139104664576181) (lf 139104664576181)))))) (node (node (node (node (node (lf 155653) (lf 16443547829) (lf 8560145024297365651492) (lf 155653)) (node (lf 55528894341157) (lf 3506545) (lf 55528894341157) (lf 55528894341157)) (node (lf 138551150198956) (lf 927851479636181020) (lf 138551150198956) (lf 138551150198956)) (node (lf 1728715) (lf 1062972119552196658) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499207) (lf 141304224719069) (lf 7231970447087142141994) (lf 110510650499207)) (node (lf 11879686315) (lf 13087014940) (lf 11879686315) (lf 11879686315)) (node (lf 15503777927) (lf 1080976068271767592) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 7231862342004387381256) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854089) (lf 3326217) (lf 9002857882564526833714) (lf 26939175854089)) (node (lf 92484965266054652776169490) (lf 711647908646338576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 9372081008709192351820) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 6936714440123032567822) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1253401) (lf 3260741) (lf 9445795929609149972560) (lf 1253401)) (node (lf 12282405017) (lf 954846690329395224) (lf 12282405017) (lf 12282405017)) (node (lf 64327135043605) (lf 1004406082002976804) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186193) (lf 8560145015501272629268) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 1597579) (lf 17114783975) (lf 9445777891021384646692) (lf 1597579)) (node (lf 10846928731713944436742) (lf 3441023) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17114325179) (lf 1135023662652096540) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 1153037515701092412) (lf 8389369885) (lf 8389369885))) (node (node (lf 1171595) (lf 115457138711704186634747998) (lf 9445777894319919530026) (lf 1171595)) (node (lf 8707709976289488486564) (lf 94568939520044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 8855355984270085161004) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 6494019600652427411464) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026940553) (lf 3195173) (lf 8707718990081450033212) (lf 14026940553)) (node (lf 1482805) (lf 837748701971038224) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590605) (lf 8560136005003482988558) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12550660251) (lf 3375445) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559979) (lf 1144001175226662940) (lf 105016045559979) (lf 105016045559979)) (node (lf 974937) (lf 950362886608748582) (lf 974937) (lf 974937)) (node (lf 141303419363561) (lf 6567788577942053109796) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1351813) (lf 1908953) (lf 7010609516003201613862) (lf 1351813)) (node (lf 57727649128485) (lf 107212584484888) (lf 57727649128485) (lf 57727649128485)) (node (lf 1441222253663977520) (lf 810734800788160542) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 942183) (lf 1062972121565462608) (lf 942183) (lf 942183))) (node (node (lf 94567664795780) (lf 9408965512754617893054) (lf 8707709976285125509168) (lf 94567664795780)) (node (lf 16040419471) (lf 116561319559252) (lf 16040419471) (lf 16040419471)) (node (lf 8560262138234951729288) (lf 837769592691966006) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960214593576) (lf 8560090965708674318344) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 46731190509573) (lf 3309867) (lf 9003056046445689634876) (lf 46731190509573)) (node (lf 12148170901) (lf 9372026932528314974224) (lf 12148170901) (lf 12148170901)) (node (lf 53331750395921) (lf 950340894765252622) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584177088541573198) (lf 8560027921910960783380) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 2080612369) (lf 3408225) (lf 2080612369) (lf 2080612369)) (node (lf 9224227824150620029098) (lf 94564442800156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023647) (lf 1004407181917274154) (lf 2023647) (lf 2023647)) (node (lf 9445818464107210014928) (lf 8707628904894762926116) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 13355835527) (lf 2072701) (lf 9445777892120896274470) (lf 13355835527)) (node (lf 15772115115) (lf 98966985670684) (lf 15772115115) (lf 15772115115)) (node (lf 117111478853765) (lf 9298239963929923944478) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 6936615357632695353352) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365063) (lf 141304291885296) (lf 8781587024572645507120) (lf 87420906365063)) (node (lf 7583703085) (lf 9297843639466133225488) (lf 7583703085) (lf 7583703085)) (node (lf 12249124504285802504260) (lf 7600977402648716738632) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16846266603) (lf 7674728314962298044424) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087049461892) (lf 3424567) (lf 8781695118660283990078) (lf 954862087049461892)) (node (lf 34638307581975) (lf 6346391613663047041048) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912724066449) (lf 950362885400789012) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718415) (lf 7674638249566820237332) (lf 17114718415) (lf 17114718415))) (node (node (lf 794649) (lf 3342697) (lf 794649) (lf 794649)) (node (lf 4094074909) (lf 918834384642424860) (lf 4094074909) (lf 4094074909)) (node (lf 1777817) (lf 950367285326413872) (lf 1777817) (lf 1777817)) (node (lf 64329148440629) (lf 7231925407792333471780) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664330421) (lf 7674728330355460833316) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 3309941) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 1144024264971190300) (lf 4228341791) (lf 4228341791)) (node (lf 1663131) (lf 950367286131720252) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370117) (lf 141304224522429) (lf 8781496949281563050026) (lf 110511187370117)) (node (lf 12684992683) (lf 138551552344092) (lf 12684992683) (lf 12684992683)) (node (lf 44535120437257) (lf 1080980466318344232) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 8781388844198808289288) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398543) (lf 3293455) (lf 8560145031993947045938) (lf 44533509398543)) (node (lf 102816619602099) (lf 918813493921382416) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 1080980466318442580) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 6936723447322287325198) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893333) (lf 3408201) (lf 9003074085033454960744) (lf 10268893333)) (node (lf 12215287960) (lf 86864103194652) (lf 12215287960) (lf 12215287960)) (node (lf 121510599237781) (lf 1044951123033391140) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084153393) (lf 8707745989688981749780) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 1089541) (lf 16577896681) (lf 9445804912619148918820) (lf 1089541)) (node (lf 10847144912192639614982) (lf 107212584542232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140200551833759) (lf 139646433230876) (lf 140200551833759) (lf 140200551833759)) (node (lf 138553297895628) (lf 1004417078864248894) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 10403045515) (lf 115457101795695841518534718) (lf 9445831937515448074282) (lf 10403045515)) (node (lf 16040468651) (lf 100066497658934) (lf 16040468651) (lf 16040468651)) (node (lf 128107132035269) (lf 1144008871808598060) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 8560054936911655288840) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 3326245) (lf 8560172059089269456956) (lf 1204243)) (node (lf 29140480991253) (lf 8855337954478412857360) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434573) (lf 846751502306869256) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167116) (lf 8560226076996030562318) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 4093878293) (lf 3490133) (lf 4093878293) (lf 4093878293)) (node (lf 103916399648923) (lf 102258474024988) (lf 103916399648923) (lf 103916399648923)) (node (lf 581655) (lf 950373881725190182) (lf 581655) (lf 581655)) (node (lf 141303419363505) (lf 8560036937906308562980) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 13221798021) (lf 8389615675) (lf 8781496947082539794470) (lf 13221798021)) (node (lf 1400875) (lf 918841536568459288) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 837756398552432670) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1062977070374420584) (lf 1892581) (lf 1892581))) (node (node (lf 112161729888388) (lf 8658083965) (lf 7674701315354766327856) (lf 112161729888388)) (node (lf 16040583311) (lf 138551552344160) (lf 16040583311) (lf 16040583311)) (node (lf 5167996939) (lf 954863183003811894) (lf 5167996939) (lf 5167996939)) (node (lf 16175145189) (lf 7010609499510527197192) (lf 16175145189) (lf 16175145189))) (node (node (lf 83418980840616371454885892) (lf 3211569) (lf 9445795918614033694780) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 810731499300290584) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 950362884998135822) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194347) (lf 7010510426915794632724) (lf 16175194347) (lf 16175194347))) (node (node (lf 253977) (lf 3514795) (lf 253977) (lf 253977)) (node (lf 9224227823600260169882) (lf 819754091852234780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023575) (lf 1044951123436044330) (lf 2023575) (lf 2023575)) (node (lf 9445818464106941382832) (lf 6567833613938326896676) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1122313) (lf 70926889492541) (lf 7010555475006696325162) (lf 1122313)) (node (lf 33538393350187) (lf 102265520603164) (lf 33538393350187) (lf 33538393350187)) (node (lf 7822338331541218279556) (lf 837768490630152232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 6493920521460625080328) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124972175) (lf 3227907) (lf 8781695110963702595632) (lf 113810124972175)) (node (lf 62125695639569) (lf 774698303697944592) (lf 62125695639569) (lf 62125695639569)) (node (lf 13758980293) (lf 8855365006862502707272) (lf 13758980293) (lf 13758980293)) (node (lf 16040943819) (lf 8707800026287440527368) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691241495) (lf 3506491) (lf 9445831948510564352062) (lf 3691241495)) (node (lf 11437512784544503480342) (lf 83569326489624) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 941365585509941392) (lf 1044951121959649300) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 70926084202605) (lf 9445525680646158417940) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 319523) (lf 3309933) (lf 319523) (lf 319523)) (node (lf 8389107741) (lf 1080963973643681820) (lf 8389107741) (lf 8389107741)) (node (lf 1007691) (lf 1004417077924724784) (lf 1007691) (lf 1007691)) (node (lf 13724936101522781798452) (lf 9002812838871671652388) (lf 13724936101522781798452) (lf 13724936101522781798452))))) (node (node (node (node (lf 1335429) (lf 8523800679) (lf 9445615761434799013924) (lf 1335429)) (node (lf 810742502000967812) (lf 3219847) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341855) (lf 1080976068271767580) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 1004417078730031164) (lf 6510321741) (lf 6510321741))) (node (node (lf 900803497552822404) (lf 9445872513900345131228) (lf 9445588743135569625130) (lf 900803497552822404)) (node (lf 11879686309) (lf 107212987695134) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527527676485877828) (lf 1135039055815114792) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 6567788562548890320904) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5436219409) (lf 3293461) (lf 8707746006181656166450) (lf 5436219409)) (node (lf 102816619585683) (lf 1080943082922639376) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858267791) (lf 1135039055815114848) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639725) (lf 7674611224670521081870) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14563877001) (lf 3391821) (lf 9445804952201567518828) (lf 14563877001)) (node (lf 33539064487979) (lf 837756396002066460) (lf 33539064487979) (lf 33539064487979)) (node (lf 134705007206549) (lf 1071979317867429924) (lf 134705007206549) (lf 134705007206549)) (node (lf 111225898279995991999184944) (lf 9002947938064399990804) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 2483200005) (lf 2023657) (lf 6936768496512700645414) (lf 2483200005)) (node (lf 1035927981061849222) (lf 107212047613968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 516157) (lf 810734797835272222) (lf 516157) (lf 516157)) (node (lf 1827023) (lf 1071979319612260414) (lf 1827023) (lf 1827023))) (node (node (lf 13624500363) (lf 141304358953151) (lf 8560090987698906873904) (lf 13624500363)) (node (lf 12819243151) (lf 102265520914490) (lf 12819243151) (lf 12819243151)) (node (lf 128106595131529) (lf 837768493180338228) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 7231916385199915925512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3260711) (lf 9445615774628938547260) (lf 12013707411)) (node (lf 64325524299813) (lf 8855355968876922372112) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535523123217) (lf 950367282642059272) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298226494919463764140) (lf 6125057704176870785044) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 105014032031887) (lf 3424599) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911276715) (lf 116553870016540) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827033) (lf 1153037514224697382) (lf 1827033) (lf 1827033)) (node (lf 132507057856689) (lf 9445480653445977653284) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2617368583) (lf 16980599019) (lf 8560145025396877279270) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 83569326710808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 55531042054213) (lf 8855337962174994251806) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876131) (lf 1153049062921994344) (lf 1876131) (lf 1876131))) (node (node (lf 9961376916589078724614) (lf 70926889525345) (lf 9002866888664269963312) (lf 9961376916589078724614)) (node (lf 1071961176731369614) (lf 1144046259834699888) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 13893197963) (lf 9372080996614564446262) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 8707709954294892953608) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516071190661) (lf 3195187) (lf 7674728344649111994430) (lf 99516071190661)) (node (lf 12148056213) (lf 918817891967795224) (lf 12148056213) (lf 12148056213)) (node (lf 101553901350691461298454544) (lf 1062972117136277518) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203907735759) (lf 6494019607249497178132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 794655) (lf 3228003) (lf 794655) (lf 794655)) (node (lf 4094124061) (lf 927840484519739420) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 1098994318964588586) (lf 5973385241) (lf 5973385241)) (node (lf 16577896691) (lf 7674638258362913259556) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 40134926082057) (lf 114852675792889672121417788) (lf 8707655929791062081578) (lf 40134926082057)) (node (lf 59927477723179) (lf 112163272884252) (lf 59927477723179) (lf 59927477723179)) (node (lf 1630279) (lf 1144016568389681192) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 8707529810309797806088) (lf 7852630117) (lf 7852630117))) (node (node (lf 13892706443) (lf 3318163) (lf 9003074054247129382960) (lf 13892706443)) (node (lf 16174686381) (lf 900799095143366672) (lf 16174686381) (lf 16174686381)) (node (lf 14027432133) (lf 9372081006510169096264) (lf 14027432133) (lf 14027432133)) (node (lf 9224444023324234301610) (lf 8707908112678497615880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893319) (lf 3408193) (lf 9003074065242245660740) (lf 10268893319)) (node (lf 16577388723) (lf 819738701508034584) (lf 16577388723) (lf 16577388723)) (node (lf 1728595) (lf 1004393987374891044) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 8707664924895688933396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1368227) (lf 3244399) (lf 1368227) (lf 1368227)) (node (lf 95509714816837451367415836) (lf 918836583665713180) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1827037) (lf 1062972119417978928) (lf 1827037) (lf 1827037)) (node (lf 16443662549) (lf 7674692301558441803812) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1335431) (lf 2023655) (lf 9445669804630327558180) (lf 1335431)) (node (lf 8412526040113556504708) (lf 3506557) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325111) (lf 1080977167783411740) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 1062972120223285308) (lf 8389369941) (lf 8389369941))) (node (node (lf 1812062219) (lf 9335178535360133824700) (lf 8707800044979138199594) (lf 1812062219)) (node (lf 15906250925) (lf 113260637044776) (lf 15906250925) (lf 15906250925)) (node (lf 99135754527527676485861384) (lf 9297969755648862617644) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015049) (lf 3490077) (lf 9003074055346641010738) (lf 97316511015049)) (node (lf 8929061901273753084066) (lf 8855211853688846254096) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092566125297862) (lf 116009886015530) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 8707655914397899292686) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3959676955) (lf 3457359) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665770) (lf 954849988058529820) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003002018649834406036) (lf 1153044111160246308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 9003074038853966594068) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 10000343173) (lf 2007257) (lf 9445525690541763067942) (lf 10000343173)) (node (lf 26940786663433) (lf 89619862126608) (lf 26940786663433) (lf 26940786663433)) (node (lf 1056831) (lf 86867861372958) (lf 1056831) (lf 1056831)) (node (lf 106390194929471084095537232) (lf 1044951125180874820) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11611021445) (lf 9445881521099734106302) (lf 7010609521500759752752) (lf 11611021445)) (node (lf 11476983951) (lf 1135017070347386952) (lf 11476983951) (lf 11476983951)) (node (lf 128107668906121) (lf 9298113875234985246772) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960349040680) (lf 9002803816279254106120) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1220629) (lf 3162411) (lf 9002947960054632546364) (lf 1220629)) (node (lf 11363716799950764785684) (lf 1080943082923098128) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750395977) (lf 1044957718224109576) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 6936714443421567451156) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 999903581552459918) (lf 3391835) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 138001528610987) (lf 139646432772124) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728711) (lf 950357389318963242) (lf 1728711) (lf 1728711)) (node (lf 141303419314385) (lf 7010528450110397169700) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11208302727) (lf 17114816699) (lf 8560226090190170095654) (lf 11208302727)) (node (lf 15772000427) (lf 1144021517937393688) (lf 15772000427) (lf 15772000427)) (node (lf 117111747322053) (lf 954849988864278558) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1153052360651571310) (lf 1990891) (lf 1990891))) (node (node (lf 9961593097067841052678) (lf 17249067261) (lf 8707746005082144538672) (lf 9961593097067841052678)) (node (lf 3288703017) (lf 5829855753602429288464) (lf 3288703017) (lf 3288703017)) (node (lf 100344827939109294114947140) (lf 9298113878533520130106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 7674701293364533772296) (lf 7315742763) (lf 7315742763))) (node (node (lf 810731505810817156) (lf 3391797) (lf 8707800055974254477374) (lf 810731505810817156)) (node (lf 134702322458773) (lf 1080947480969052184) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178595529) (lf 950350790772703252) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718443) (lf 6567833605142233874452) (lf 17114718443) (lf 17114718443))) (node (node (lf 6509797393) (lf 3178857) (lf 6509797393) (lf 6509797393)) (node (lf 33539064438813) (lf 1135006070465789980) (lf 33539064438813) (lf 33539064438813)) (node (lf 1777877) (lf 950362887279837232) (lf 1777877) (lf 1777877)) (node (lf 9224480056519836713138) (lf 9002803831672416895012) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 79791760605869319544422404) (lf 139105067245805) (lf 7674647268860702900266) (lf 79791760605869319544422404)) (node (lf 59927477723173) (lf 116561319460892) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503794375) (lf 1135017065582231592) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 6493992579054663139336) (lf 7852564517) (lf 7852564517))) (node (node (lf 13892837519) (lf 3178761) (lf 7010609522600271380530) (lf 13892837519)) (node (lf 1466419) (lf 79171279880208) (lf 1466419) (lf 1466419)) (node (lf 14832738501) (lf 1080976068271931468) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930605) (lf 9003074032256896827400) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671546503) (lf 3547567) (lf 9003056057440805912656) (lf 10671546503)) (node (lf 12282290327) (lf 900803494800850968) (lf 12282290327) (lf 12282290327)) (node (lf 1990867) (lf 1004399484933111844) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 8560136008302017871892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29140078370853) (lf 3375473) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905971885) (lf 1080966172666970140) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810587) (lf 1153037514895786032) (lf 1810587) (lf 1810587)) (node (lf 16980549861) (lf 9002857874867945439268) (lf 16980549861) (lf 16980549861)))))) (node (node (node (node (node (lf 548869) (lf 16443416757) (lf 8707718976887310499876) (lf 548869)) (node (lf 88253503491431971867082756) (lf 3178869) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138551150149804) (lf 109957605818396) (lf 138551150149804) (lf 138551150149804)) (node (lf 2056403) (lf 1153037515030003762) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370119) (lf 141304224719037) (lf 7674692304856976687146) (lf 110511187370119)) (node (lf 130304007577771) (lf 131952334995484) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486430125394151096454) (lf 1144026463994478632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 7674584199774221926408) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 3162383) (lf 9445579740334361378866) (lf 44531361898505)) (node (lf 92487031319406406334308386) (lf 6641539514444890226704) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 61028331806735) (lf 1080977167783559246) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630956) (lf 7674584203072756809742) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1677893641) (lf 3293509) (lf 9445804936808404729936) (lf 1677893641)) (node (lf 1499317) (lf 1080947480969609240) (lf 1499317) (lf 1499317)) (node (lf 102762974726248130400632900) (lf 1004407181514620964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084186161) (lf 9002866873271107174420) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1335443) (lf 17114783927) (lf 8781713118765142343716) (lf 1335443)) (node (lf 10847144912192706764834) (lf 3473791) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 140200551866527) (lf 1144030862041055260) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 1153024867290570812) (lf 14832804045) (lf 14832804045))) (node (node (lf 1269899) (lf 115457138711704186634616894) (lf 8781713122063677227050) (lf 1269899)) (node (lf 11879669927) (lf 107213927219244) (lf 11879669927) (lf 11879669927)) (node (lf 114912455614601) (lf 8855364991469339918380) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 6936741458422261956616) (lf 15638257863) (lf 15638257863))) (node (node (lf 14027202705) (lf 3227941) (lf 9002866895261339729980) (lf 14027202705)) (node (lf 33538661834789) (lf 7527172381168909221904) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 950352988990685192) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 8707709957593427836942) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12550627475) (lf 3391829) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 94560953106460) (lf 105016045559963) (lf 105016045559963)) (node (lf 729111) (lf 1004406082137194534) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 6936723459416915230756) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1613957) (lf 1153056760913527000) (lf 7674692302657953431590) (lf 1613957)) (node (lf 57727112224777) (lf 878301993096364056) (lf 57727112224777) (lf 57727112224777)) (node (lf 1597507) (lf 6863008537417445982238) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 1099000918584492112) (lf 942187) (lf 942187))) (node (node (lf 112159850840196) (lf 2105473) (lf 8781496952580097933360) (lf 112159850840196)) (node (lf 12819161231) (lf 131952334995552) (lf 12819161231) (lf 12819161231)) (node (lf 8560262142083443769480) (lf 9371783759039157452854) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145191) (lf 8707664918298619166728) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801187861) (lf 3326251) (lf 9445777904215524180028) (lf 46732801187861)) (node (lf 16443154611) (lf 711652306021744664) (lf 16443154611) (lf 16443154611)) (node (lf 62127843418129) (lf 1004392886386851854) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541540430) (lf 8707601874500905631764) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 253981) (lf 3440993) (lf 253981) (lf 253981)) (node (lf 9224227824150620029082) (lf 1080958476085461020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826967) (lf 950367284923760682) (lf 1826967) (lf 1826967)) (node (lf 9445818464107210014896) (lf 8781415881189735350308) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 11208417415) (lf 68727732084845) (lf 9445831935316424818726) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 107214463729692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125908377247941) (lf 9372026940224896368670) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 7674485120582419595272) (lf 1597603) (lf 1597603))) (node (node (lf 9731956871) (lf 3162371) (lf 9002947953457562779696) (lf 9731956871)) (node (lf 62125695672337) (lf 9371630615761105649680) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724082885) (lf 918844281589432392) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 8707745983091911983112) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087250813060) (lf 3359035) (lf 9003056047545201262654) (lf 954862087250813060)) (node (lf 11437260579116744491030) (lf 711652310450946072) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132505178579089) (lf 1004407180440879124) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017742) (lf 8560081965106489327636) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 794641) (lf 3178861) (lf 794641) (lf 794641)) (node (lf 8389107765) (lf 927841584031383580) (lf 8389107765) (lf 8389107765)) (node (lf 761931) (lf 1004410480854859824) (lf 761931) (lf 761931)) (node (lf 68727329300565) (lf 7674647265562168016932) (lf 68727329300565) (lf 68727329300565))))) (node (node (node (node (lf 1106053) (lf 9298262528114529304756) (lf 8560172045895129923620) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 3252619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 927853678659469340) (lf 8523341883) (lf 8523341883)) (node (lf 2056347) (lf 1004410481660166204) (lf 2056347) (lf 2056347))) (node (node (lf 110511187435657) (lf 139104664527069) (lf 9002857878166480322602) (lf 110511187435657)) (node (lf 130304812884139) (lf 139648916504604) (lf 130304812884139) (lf 130304812884139)) (node (lf 48933166948361) (lf 131948912312360) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 9002749773083725561864) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288473609) (lf 3326223) (lf 8707718984583891894322) (lf 3288473609)) (node (lf 100617462112403) (lf 927820693310341136) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929432590) (lf 1135023662652194900) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 7674593210272011567118) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268893321) (lf 3424585) (lf 9445795942803289505896) (lf 10268893321)) (node (lf 1531963) (lf 774706000279355420) (lf 1531963) (lf 1531963)) (node (lf 119311307415701) (lf 1044957720103157796) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 9445615752638705991700) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1409359877) (lf 2023669) (lf 9445831934216913190948) (lf 1409359877)) (node (lf 12282290311) (lf 878285499884830736) (lf 12282290311) (lf 12282290311)) (node (lf 17114325151) (lf 1135039055815114780) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 1044957721847988286) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 141304358985975) (lf 6936777509209513541680) (lf 11476787339)) (node (lf 12819243175) (lf 107214598307894) (lf 12819243175) (lf 12819243175)) (node (lf 114912455598217) (lf 9298239971626505338924) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 8707628889501600137224) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 3162407) (lf 8707746011679214305340) (lf 3422724115)) (node (lf 64324987412517) (lf 9298059812248247402512) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523155985) (lf 950362884595482632) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368016167084) (lf 8707800029585975410702) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10478164998020038606868) (lf 3539285) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 138001394393267) (lf 109955994943516) (lf 138001394393267) (lf 138001394393267)) (node (lf 974871) (lf 1044957720237375526) (lf 974871) (lf 974871)) (node (lf 132507191877809) (lf 8707610890496253411364) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1105927) (lf 8523833403) (lf 9002857875967457067046) (lf 1105927)) (node (lf 10994520700901422022666) (lf 954870333587488792) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1663171) (lf 9371783745845017919518) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1071984268823871592) (lf 1925349) (lf 1925349))) (node (node (lf 112161729937540) (lf 70927023743073) (lf 8560145030894435418160) (lf 112161729937540)) (node (lf 855780697633505422) (lf 139648916504672) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 13893214411) (lf 1080963973644025910) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 7231970428395444469768) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516071190675) (lf 3244337) (lf 9003083068043453907004) (lf 99516071190675)) (node (lf 12685058213) (lf 819738698689249304) (lf 12685058213) (lf 12685058213)) (node (lf 62128917192721) (lf 1004406080526581774) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 7231871355800711905300) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6509813785) (lf 3539297) (lf 6509813785) (lf 6509813785)) (node (lf 1548349) (lf 837768490630152220) (lf 1548349) (lf 1548349)) (node (lf 9076798002143725928598) (lf 1062965521945559082) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818463007429755056) (lf 6936768495413189017636) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 22541666230281) (lf 68727329366109) (lf 7231916403891613597738) (lf 22541666230281)) (node (lf 59926672416811) (lf 107214866432028) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412634141899923931268) (lf 98962489376808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 6567707497755597504520) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892722831) (lf 3252619) (lf 9003056039848619868208) (lf 13892722831)) (node (lf 7583703057) (lf 810727101253779472) (lf 7583703057) (lf 7583703057)) (node (lf 15906480331) (lf 1080973869248675912) (lf 15906480331) (lf 15906480331)) (node (lf 16040943787) (lf 8781587002582412951560) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691175943) (lf 3244349) (lf 8707800059272789360708) (lf 3691175943)) (node (lf 12819292339) (lf 1134990677302902808) (lf 12819292339) (lf 12819292339)) (node (lf 1080978823360118928) (lf 1062965520469164052) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856946257) (lf 6936777493816350752788) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 352291) (lf 3342701) (lf 352291) (lf 352291)) (node (lf 33538661785629) (lf 1135007169977434140) (lf 33538661785629) (lf 33538661785629)) (node (lf 614427) (lf 1044951123838697520) (lf 614427) (lf 614427)) (node (lf 13724904574675183108148) (lf 9445534696641506197540) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1597573) (lf 8523800631) (lf 8560226089090658467876) (lf 1597573)) (node (lf 1026919682631049378) (lf 3391869) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 34638576148511) (lf 1135019264605519900) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389402717) (lf 1044951124644003900) (lf 8389402717) (lf 8389402717))) (node (node (lf 900803498022609030) (lf 9445872513900345131196) (lf 8560172049193664806954) (lf 900803498022609030)) (node (lf 130304007577765) (lf 98966985670696) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135164195684672269221896) (lf 1144046255204073512) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 6936723444023752441864) (lf 1892455) (lf 1892455))) (node (node (lf 9731956873) (lf 3424537) (lf 8707800049377184710706) (lf 9731956873)) (node (lf 133603213631667) (lf 1134986279256391696) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967695) (lf 1144046255204073568) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 8707628892800135020558) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972861642219094152) (lf 3457357) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33539064487963) (lf 900806791724777500) (lf 33539064487963) (lf 33539064487963)) (node (lf 134704470204565) (lf 1098994318561935396) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991998988336) (lf 9445669795834234535956) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 4630683653) (lf 17248985321) (lf 7674638259462424887334) (lf 4630683653)) (node (lf 26940786663461) (lf 878288798419763216) (lf 26940786663461) (lf 26940786663461)) (node (lf 8657559613) (lf 819741997224230942) (lf 8657559613) (lf 8657559613)) (node (lf 2089183) (lf 1099000917376532542) (lf 2089183) (lf 2089183))) (node (node (lf 11611021451) (lf 141304358887615) (lf 8707664940288851722288) (lf 11611021451)) (node (lf 16040583345) (lf 107214866743354) (lf 16040583345) (lf 16040583345)) (node (lf 128107668971721) (lf 9297996781644673400884) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 7674638242969750470664) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3309863) (lf 8560226102284798001212) (lf 12013723795)) (node (lf 64325524299797) (lf 927820694518611984) (lf 64325524299797) (lf 64325524299797)) (node (lf 62128917192783) (lf 950373879711924232) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007367613317292) (lf 6272631656766815633428) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 105014031999119) (lf 3473751) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911276699) (lf 6442778652) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777863) (lf 1153044111294464038) (lf 1777863) (lf 1777863)) (node (lf 141303419347153) (lf 6494019616045590200356) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 4765048839) (lf 16980598971) (lf 8707718977986822127654) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 107212585041944) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 97926681079912863791333380) (lf 918821191845249054) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1071986467847127148) (lf 1925351) (lf 1925351))) (node (node (lf 81605370651179753903570950) (lf 8658067569) (lf 9445588746434104508464) (lf 81605370651179753903570950)) (node (lf 1071961176731336846) (lf 1144052854756982908) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8634004080183119200394) (lf 9298059835337991585850) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 9002857859474782650376) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235077) (lf 3227955) (lf 8560172060188781084734) (lf 117108257235077)) (node (lf 16443154597) (lf 927825091356753944) (lf 16443154597) (lf 16443154597)) (node (lf 114912858317001) (lf 1098994317085540366) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114734831) (lf 6936741465019331723284) (lf 17114734831) (lf 17114734831))) (node (node (lf 237593) (lf 3260771) (lf 237593) (lf 237593)) (node (lf 8389107771) (lf 954862082686615580) (lf 8389107771) (lf 8389107771)) (node (lf 6510288969) (lf 1153037514493132842) (lf 6510288969) (lf 6510288969)) (node (lf 16443662515) (lf 8560081973902582349860) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 79790579942186610048679940) (lf 141304224768245) (lf 8781442906086034505770) (lf 79790579942186610048679940)) (node (lf 33538393350181) (lf 113260637044764) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302198343) (lf 954873077803057192) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 9002677715489687502856) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480967) (lf 3326211) (lf 9445795912016963928112) (lf 10671480967)) (node (lf 16174686353) (lf 918813493921284112) (lf 16174686353) (lf 16174686353)) (node (lf 14832771277) (lf 927853679867445324) (lf 14832771277) (lf 14832771277)) (node (lf 1941613) (lf 8781695088973470040072) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 3473729) (lf 9445795923012080205892) (lf 12282175639)) (node (lf 12819292327) (lf 837753100017549336) (lf 12819292327) (lf 12819292327)) (node (lf 696403) (lf 950352990869733412) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 9002812830075578630164) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1400995) (lf 3285391) (lf 1400995) (lf 1400995)) (node (lf 103916399665325) (lf 927843783054671900) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810643) (lf 1071972721602969648) (lf 1810643) (lf 1810643)) (node (lf 16443662517) (lf 8560136017098110894116) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1597575) (lf 2023607) (lf 8707908128071660404772) (lf 1597575)) (node (lf 1368103) (lf 3359103) (lf 1368103) (lf 1368103)) (node (lf 105015911309471) (lf 1135020364117164060) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820701) (lf 1071979319478042684) (lf 6241820701) (lf 6241820701))) (node (node (lf 2885804043) (lf 9445872510601273245884) (lf 8781587021274110623786) (lf 2885804043)) (node (lf 12684992677) (lf 10939531304) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614661) (lf 819749696624312364) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 8707610875103090622472) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059465) (lf 3522845) (lf 9445831941913494585394) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 7600869285471334072336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191291231262545068174) (lf 950340894362599432) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091597) (lf 9445525677347623534606) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3959644171) (lf 3490127) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550665754) (lf 86867861291036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9002984002601856041108) (lf 950352991003951142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 9445831925420820168724) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 11074084997) (lf 17248887001) (lf 7010564480006927826982) (lf 11074084997)) (node (lf 57727649128487) (lf 107212048171024) (lf 57727649128487) (lf 57727649128487)) (node (lf 499761) (lf 1134993975837786142) (lf 499761) (lf 499761)) (node (lf 843877) (lf 1062965523690389572) (lf 843877) (lf 843877))) (node (node (lf 13758505093) (lf 9445881521099733975230) (lf 7231970450385677025328) (lf 13758505093)) (node (lf 16040419495) (lf 927853686511222860) (lf 16040419495) (lf 16040419495)) (node (lf 8560262142083443769540) (lf 1080962874132398132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 9445525674049088651272) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801122323) (lf 3195179) (lf 9445669817824467091516) (lf 46732801122323)) (node (lf 11363716799950764670996) (lf 1134986279256850448) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 62127843418185) (lf 1062972116733624328) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291535) (lf 7010501419716539875348) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 999903581552427150) (lf 3490139) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 102816351084699) (lf 810742494416699420) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023635) (lf 950362886877184042) (lf 2023635) (lf 2023635)) (node (lf 141303419314353) (lf 7231889378995314442276) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 13355786375) (lf 16846315707) (lf 9445669805729839185958) (lf 13355786375)) (node (lf 102815948431499) (lf 89620801110044) (lf 102815948431499) (lf 102815948431499)) (node (lf 125907840344261) (lf 1080950779504492574) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 1153052361456877678) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365067) (lf 141304359002353) (lf 9445615768031868780592) (lf 87420906365067)) (node (lf 26941055115281) (lf 684626310882066448) (lf 26941055115281) (lf 26941055115281)) (node (lf 12249052440094493458500) (lf 1080966172667281466) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449960491) (lf 8560145008904202862600) (lf 7449960491) (lf 7449960491))) (node (node (lf 954846693886673028) (lf 3506485) (lf 8781587032269226901566) (lf 954846693886673028)) (node (lf 9002857884217955877012) (lf 1134990677302804504) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858284177) (lf 950352989795991572) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040943823) (lf 6936768486617095995412) (lf 16040943823) (lf 16040943823))) (node (node (lf 794653) (lf 3211625) (lf 794653) (lf 794653)) (node (lf 68723570860077) (lf 1144013269854748700) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368537) (lf 1004406082808283184) (lf 14564368537) (lf 14564368537)) (node (lf 2007157) (lf 9445525689442251440164) (lf 2007157) (lf 2007157)))) (node (node (node (lf 79791760605869320014209030) (lf 139105067245757) (lf 8707664936990316838954) (lf 79791760605869320014209030)) (node (lf 11068532865974057410596) (lf 6442737692) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13490512007) (lf 1144024264971190312) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 6567779555349635563528) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600770206283894702214) (lf 3211529) (lf 7674692309255023198258) (lf 7600770206283894702214)) (node (lf 32439284441139) (lf 1080943082922541072) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906480325) (lf 1135019264605683788) (lf 15906480325) (lf 15906480325)) (node (lf 62129722466349) (lf 9445795890026731372552) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12282224791) (lf 3178821) (lf 9445777915210640457808) (lf 12282224791)) (node (lf 16577388711) (lf 918817893310365720) (lf 16577388711) (lf 16577388711)) (node (lf 1728659) (lf 950357388916310052) (lf 1728659) (lf 1728659)) (node (lf 70926084186217) (lf 8707709960891962720276) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 24741763391493) (lf 3441009) (lf 24741763391493) (lf 24741763391493)) (node (lf 103916332548268) (lf 1135009369000722460) (lf 103916332548268) (lf 103916332548268)) (node (lf 1827019) (lf 1153044111965552688) (lf 1827019) (lf 1827019)) (node (lf 16980549845) (lf 9445579732637779984420) (lf 16980549845) (lf 16980549845)))))))
set_option maxRecDepth 524288 in
private def p41199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c47688ef1006a09dc1038927141e27ac94192371d564a341c98edd249a19144358ef325264956777869d0dbe4952949c2cd1082399c775869b23b119164748e8703d600d4103892913ee282c33e864504a6191c3f6464591d23a1c33e81eb001208a4322869b0fe23bac2c286811dca011c920524d91d23a1c33e8eb704ee07ac77688710dba4a44129809f059a399a91bc8e91d0e07ac75b8ed104ee00d41038927141e27ac33e92370dde1ba49269290a46f3b444748e8703d63adc13b8035040e249c50789eb0cfa02a413382911dda21c494882c3246d4a467768eef23424a1e36c8706a50723a474381eb1d6e09dc74d838f251a4a14755527b927a24bc4748e8703d60d8493d82250c861a7400480551dde399c943825325054a1e4748e8704d64a0e1628eaa986b3a6c75b81f911d23a1c61a831b250e23a4743838f03d64a0c946c93d125e09441278643001208a2942c3b5246d48c61c788e91d0e07ac9079282986b24f474d8eb703f223a474381eb0042004c0148137026a39c401a8c35250a0c74328865d0fa21f643eb8ef10cfa0ce410689271252283c4fb89eb14164a24946826724623b441478eed25221fc44328402a52323a4743867d1a6e34e42c085851dca11c423991c909b23bac3c18708a46323a474383390cfa0a44776887124621c2a947cee509f611ca946c8e91d0e07ac49e892f1d56495412882530d3a002404f8eef044a399c20582cd1db94a2e4208ef2a51323a4743826904d6099c755528591d23a1c942928784ee09ac8f15285871e23a474381eb04a24a0a61ac8e91d0e24f44978e9b1d6e07ac32182270452002402a8e67186a0e3c63692839d560ed493ec3ab25023b72636c1eb04d6093a61ac6d711d23a1c09a8e71026e04e40108eb703f234e418e87d71de20ce493e8eed18da4a0c75586df1dde0b3476e8417037630d2941c2c104ce3b74147928188663b4293fc7690e5949f636e86d91d560b14777527b91d23a1c0f5836106e23a6c11b8226a4f319f433992191de149de1a38373026e0c7a93ac673243149ce11d9218a4e3176c2e7526f8fb249b642285cea4d7472436a52698f3a1b52933c83b1de1497e92f8ee4a4cb01a411a526386e207d43eb882f063e006c09b823524c31acc2e7525f91d23a1c196832f1ce23bc492ec04b237d496e19281f511d23a1c76891d5064e0cd47618ef106e21f5c8cd49e1941e278292cc6e30e5d495e0d481a7005549560f7892f127a08a40048252a4a718ac44c5251928223bc8ec524f8dbe3bba926c8711dd9239e473800ca497069c1e352498fae3bc2923c68d0e5d49160f6822704520d8c02a8edd0582399a921c6990eee1af2449ca0f13d522064498881233d49062c085851dca48fe225923d89fe11ca91dc4490cf6161422d52398bb6167227dc4fb09d6184291bc4331db9254e5098952a46b1fc40a6923391ea2832918c7f109b248c244fc2c91db9225e44b85fb113d23a69118ed111d210fc75b52318b0216142398ee4a45f01942e7522d889611ca915c0690b9d48a635186d4a44f27dc5055225a44227a2911c34f03e6011414f8214a44328544a6521f8d2207cc1ab8216a43b20e477948f991f227ba90dca13125d48560f982692429486641d8eeaa42f07cc0268693043548560228214a42707cc3488045043547868f0892e91df23bc49952118c9623e44ed451b889a019428d86ad090d478e8f18eaaa41f1b74128520d8dca1b9c308520b925e284c4a5520991de278435e52078042097c19051fb875647ea902c94b05e123a614a88e8a407285449f4305825e0c12900c8910e5d47fe225804d0d2611ba8fec44b009a1a4c23851fb8dd2099a8fcc5dd0b3d23d647a8914a3ef284c49e51f5926228544aa51f3941e260a8f8c7d7064123a602291ef1dca07cc10a8219064a0d541a18357069e19ac3468e711d863bc47688eed025e16140f887d310e21fc450388e912a60c2c1ca83911d560aa476e51ef83e601343498218a3db011406251eb93d647a65078926a3cf19e401a820ea3cb1bcc05a8266a3c70eac76851e191d2277435e51df91de275432551dd8e12476e49e8a1313cd1cce399864f0e6d47660f780550451475e3458894a3ab3a1c76883331ce1474e8e98f45066e3fda8e9c33506723df28e8c0530d3608a2774c4490072116c22b8ee9091616147384ee99de2122c77451cf816a18424c8ca03132139de11f82371d1139ae7358e77065a3a3a735c331065e39aa8dbc635236d47367ec84db1fa9472e05482850189472625884a10b9d471e3758766a38b0f2c8e1c86110be19a28e0d1af038213260d1802a84571a6c11544c3899216dc26151bf8896165c34784728dd71bb43758610a37b2714362ca19134d1b0e362863f0d85267e26584de915f18dc2e788af0c2123ee47d899ea37718d423d84cf0aae147a8dcc85704b20fec1e451b788f6148a8dac85d11810f6642b889c878b066c1ec839e87870f1430783c2a3671b7438351b18d321b7c3a151af82f206840e051ad8e261c9433443e987d22fec1e98bc487d30f541f48ca0a3571c543938668a35306940dd51a788160bfc1b551a585fe0f4419e51a38eea1dbc8a051a19dde3bb43b88eb6a33f029c0558610a33b07bc1c98250a33704d418f519983d6082a8cbc043018d) (q (ReplayFast.packedGroup 6 0x3b7432886590cba1f6411a87350e623a6c44587b50f463bcc45e8eeb1dde228c11d8c6aa50324540fc8d371a7203349408341063e194432e88810e694a06066809b1d560a0c1c7859303f223a474381eb1da209c494087330f6a1e8c7758eef0ce61b7c34c82551282283c49389d524b6001c01a864b1ce21f441a2919aa4b723a4743867303d6496a940ced1019a34dc69c919f11121104779525b841e082c92d924c922b0a0c4748e871a6e34e401080130272245413492811da20eac1d78eab04e6498c776528184d20a0c4748e871a6e34e4138827d1d563bb41e09263819a475627785010c2124564748e87026a39c401a828306320c4409c812d0052004c1c781eb1a6e34e49318ed123aa4a0477681ad250a3bc4344891510ca215c1fa896f141e249c488820f029a19fc2c0928e922b23a4743803503d6203c41d85811dd605343398915041e2704495528591d23a1c01a81eb0cfa083c49489f712260524941c18507194a0609a88e924c647547688e7105060e3c74381eb23ce249c507896f25023bc443881ad07e94a0609a88e924c6475474381eb1ce2479c4938a0f13d63b444748e870cf20a0c41d88391dd63bcc3bf886d236610dc75583b51db9498e4748e87026a39c401a828306220e3c2c981eb1a6e34e491e83ab1d56282c19c8ef124823bb49078941141e249c105883b107a3bac931924d84763a6a920c29b18db22442034a0b91d23a1c0f5820f1246284c49e8251049e1b7c322c09f1dde0ae473342838b2607e44748e8703d631b49209281063a0c6c32886630fa21f5c00981351de239c433e80350672083c4938929141e27dc4f58a0b0c8a3b441ff840305060a6c4328eab1dda1fc436e85810b0a1c2c9268ee48c8b164c4748e8718da07e4940831d0fae3bc418d81351ce20ce49208644a50331b42c9928105320ffa940c36f24fb3b7421a8ed0a4f704d493cc04302b94906636859303f223a4743826924623aac1389240a46309a4918924187fe3b42918c8e91d0e09f49184c6d8b2607e44748e8706823b44636827104fa3aac918ceed01521ba48fd4c6d91d23a1c1a38ef10cfa0d14738803506823b44192859303f207ac1078923142624bc49e923118da0c8c1b0836f06e23b7474d92411d5602a48fd86ef05563bbc733869d24ef01541165241872609441278643001208b2636c8e91d0e07ac33e8325006a083c49489f7122607e4096813918da06b40a64c6d8052004c0108d371a7216042c28ee524823aac0d68c6ca4830a148fd91e50c9e1bc423984fd0c2131b62c28ee511d23a1c0f5867d006a083c4938a0f12de27ac92086850d163bac776887107ea31b41c98eef056e3b72920c5851dca1604014801311d23a1c33e847324821364776887124df1b74385524d89b211ca918c3471de20c941a28e7106823b443228592a3f70a141334c6d8ed64a1a61ac47f005519163e8865d0ca223a474381eb0cfa00d4107892913ee282c3f687ef10ca21ac43885851de63bb477287b909fe1cb22c9c1f911d23a1c69b8d391d6e164c11b82451d363bac1b886a9046a006c03480670c8a49bc191489f8892161422c46459d6e23a47438593046e3a6c1b881f9048a3bac354823500c6399c0338069003e006c0f58d371a720e3c937831f064a0d141a083471ce23b4477880350cfa191413b8eab041e0994491866914261a0449e92311dd919160f5826b013e093c4a08a0f124e083a2c9ceb703f2164c1b88645071e47ec755889f046a23a474386590d5e1aa47778eeb0ce631b244fc38f1a6e34e4007801b00d2019c0318c351cce1f643eb83130b9e227c77851fb9d6e164c32282bb24f931b60fc88e91d0e07ac13586df04a2250450789270412082c1928035233639c261ac38f06e207e44748e870036018c18f8e6706823b4461a8923142624f49428eab013e31b244fc8e91d0e19f40f5826b013e093c4a08a0f124e082419c8e7103260572322ceb70b260dc40fc889f249a006c031831b1cce0d047688c351246284c49e864523f63aaa44fceb70b26227c1b881f911d23a1c0f586570cb21aa4944831d1dd647ec19283410ce63aac1048ed10866248c76e8a13058e24f47338645813e1912926c59306e207e411a519d8dbe46728fdceb70b26227c1b882bb1dba4a040fc8341063a19741468266913f0dc40fc802101360c6c1a08ed1186a248c509893d0c8a02a4755464591d23a1c13b81eb04a631b436f8393113e3bba2c9ce9b1d6e07e44748e8703d634dc69c86451426248c61a8ed1068247ec91e820b005a00040018039006a3b94738844b026a05740b28193031a164c92686510fb61f648cf85cf005611fc032846f09da18441d681ab06360dbc0df524d826a07e44748e8703d6466c1908361071e0eac1128eab1262480c127523d91d249e474351fb83f223a4743826904d609e47558eed015247ea61ac1f911d23a1c0f583cf04ee30d477883470fae48f477686790412082c8ea802d0072466c09a8ee50b2e0e240b1523d83f21f5c93b834711d23a1c0f58d371a721a2491b82070416475433f867323363b9477583750896012c2cb91c908e148de34488e91d0e00b401c80351dca39c42258597247930d60f5867d066a0822322ce9b1d6e07e44748e8703d624bc49e927b186a0c941a28341068e) (ReplayFast.packedGroup 6 0x48f41db82af056e3a6c777823b0dbe1a74775926703d60cbc3e98007041d0ede91e8957124e00b44748e8703d63adc11b82451d363bac16482c71dde399c322894712e227bc1db8eed2522499c434928a876f06a476188e91d0e07ac69b8d3910763bc419787d3041e001401c803506163b94738839509fe3b4412ac35105460952103c89105360d4c200402d83523b0c4748e8703d60edc74d82af05760b241638eb71d563bbc733826b0dbe19144a08947141e25c449389ef040e0cbc778927503523b0c4748e87040e0cbc778832d1ce207ac105802d007248dc7728eed234246fc26c8708876f06a476188e91d0e07ac8ce8eab09f63bb433c86dd04e60edc1978ef123ce0bfc9108a0f1282094c001800904164a04112522183d6249c499820b000208928f3c8e91d0e09cc33c81eb241e4a344a08a13141e248c499820b000208a48f1c69b243113ee8f38ed1233a3aac4748e8703d6478c1c784fb04d63adc15a82b71cce3bbc04f86df0d3a494412b44fba3ce3b448f183a9074e0e3c8ce8eab03523b0c4748e8703d60edc946832d065e284c7388ef1124613ec91b820aa3cf467475581a91d8623a4743832704e20eda8f1c1a91d8623a474391e3076e0c941978ef11122100a1dbd19d1d5623a47438207076e248c7338a13059a49528f1d19d1d5606a476188e91d0e07ac134826b1d6e0ad415b8e671dde1b7c34e91d9125e24c45098a151246274c8f191e71de219f43e9820d000f001c32551e7912210128f1c1a91d8623a47438325065e10044488ef0a33b06a476188e91d0e07dc15482c31d6e3bbc34e9245125e284c4f38923233a09dc13c8ed11dda0e94774519d9dde06a476188e91d0e07ac1038325065e0c9c7788ed1074a0a3c77691a10cf21b64384820b09b200e492f428f851e2244200420791d23a1c0f58207041200b401c80350cf219f47728e711dda3bc427f91be9dd31ba4054829104cd3276910892489f723a47438d371a7213ea635c0b30c21282e15b924f11d23a1c0f582b504a6027c73340cf8d122262065c0cb0022033a504c2a705063aaa4b7c5e10b9d13ee33f86791dca3bb402584fb237d0fd60fc83f4922b3bbc73386458dbe0ee21dbc05503d61914114863f0c8608241db83b88c8b07ac497893114262854491893f041219041dc459380c2173a239cb151626235458b43f5826a0d348f843b9813e094a1c0c3810b9d0a0e4748e8704e207ac32241a983520dbc141927c861b190c116428383520dc474d8283062a0c341c7859311d23a1c0f58d371a7248f41d583af075a3aac1dc83f51dda1b749078941128e283c4b8892713de0a6423989150086101c06681650c52467a48ac8e91d0e07ac738803523ce0ce410592731de111ce14c84d90e16219420343f59a6e34e414d83f523aa09521fac8e91d0e39c492080351de20ce450543b983520dbc76e828307563aac18688e91d0e09a41398eed080e222c21e8ef284ab010c0668881080d06a614188e91d0e06a4776825504fa09cc8f1425583523bb44748e87122a261c778867d05060e3c2c981eb07720a641428ed11d56492443886dd08e6083c49189271426283c49e89eb12de095438583f50136027c26c8e670232031c02181ad1ce111ce0d48eed0b260ee41428eab0dba24544c38ef105323b44438924911d23a1c33e8283071e07e40f58003006a09547388941068a466c50787d114110ee60d48eed122a261c778828303f223a47438d371a720ee40168039006a3b94738844b068a466c32887db18d63b449248871193a2274315862908e531ae1a283ad080e059431488bd8c22467c63543b9922a261c77881f911d23a1c69b8d39077222f4192924906720c7c7688e710fb6010c0b2815d080e064c3148611233e1664635c4ed019922f64748e87122a261c778867d050607ac10788bd1d560eac1da927c917b248c509893d03523bb44748e8705060e3c0f5920e877306a477688e91d0e24544c38ef10cfa0a0c1c781eb075a0efc7688eab24921b74635820e876f47dc49141a991d23a1c48a89871de219f4141838f0b2607ac1dc88bd03520eb41df83b71da23aac76e924904e23ba41078923142624f4322d19d0c8a093a774c8e91d0e00b401c8ee509fe0a74066498783f20d1c3eb831e87732454141859303f223a474381eb0dca1f6c1d783c110ae0ee418f8ed11d563b741928345068e09c47388ef1006a19f410789231256284c4e0893d130e467477787a3053a23a47438ef10cfa1cbc399868b0d0213647728ee91dd522f669b8d3923aa22f292dc9c1130d22f62c9829d117949260fc88e91d0e0c9419a9249063d282650487ec917b22f414183ab1da21ba41da89150b2607e44748e8703d60a9c15682ab1d363bbc733869d00aa496c39886510cd61a2c340831f1dca3bac1928039047608341149281a436248a92dcedd0f7210dc77948bd922a164c0fc88e91d0e3aac9408011117a09c47688341063e194432e873105ee032a45ed281005a003c7558283071e164c45e83c9250a496c4918a13127a23a474381eb056e493c128525b922a07e44748e8703d6496c77586810e62197418f883b064a3bc433e820ea50b23a474381eb0f6a1e8c7758eef24b61b7c635c923142624f412848bd922a0a0c2c981f911d23a1c1a083a3063e))) (q (ReplayFast.packedGroup 6 0x15e43149264a52718ac44d52918aba46da947c57924c94a360ad815300554a2e31c817f034a0702944c62911394a1e2678610925f17ec2fe83c6884318e4497430d88420c32942c089010600aa93ec19d06d60e7c4b1c96324ef28644b449a79096269a93ac03b019125865108960a4e71d7493649b1944226c42d8526d90422094334459d8bbe16724bdc97d12f549a6513899d94062672933c80d0c5222621e2c2ff078949960ac859c931b470c4c652618bae152431e525f8afa18424c6c41d078e0f2418b898ca4ab1aa436a524fa33e00aa924c853113149162b08522a4831b34334923d8e1a215444a52378d0e085a918c6290b39488607791baa43b183c44c5219866a3fba900c36b12cb28444b249179422245a8fcc81d103219a239bc737143d47d642d88590cd1479e2be88590fb9478e34086d4a37f15e48fc51a18c6e217421388c4a33b03b428f4ef18af2189c2ce4eef8af21672776c45d0b313b962bc8598939727344e54eab8dc61e740054e9b826a0c6a733c637085e1d5c461409982fa11fc2e74097812e003c04c48eb8d9a23aa69cc6a30d0249a269bc75d0ec619a2636c7f7100a19a2634c683101d2e9e42683d710e5286e17f90fc942f1d243a786689417068c06f81b88c930f9c3244a09938627be5108a1e93b7215c4eac62b0e3e226a4d4c633102e104c4534927924e2e9a4d3c633102e106c453498d84ca19a24acc2310705255e36987cc92ab205c209891a9287286450b4933943624cc2c5493f935221cc5088a1a927b269c50c898c926b0bfc1cf4933942226a2497c41f02fe46a2493c1df18d1246e319884b119a19244538a17122b286451148f78d4622ea475c81b0c6e1b1c334885b0e9222ea440c7f30ffa19a23a0ca1912351cde51089728c93233427dc84b10e50ede0b991a8841700e410543638c4e11742cd435b80f624bc50988fc861b2174183c827117d0a3e33786bc850707d43599264844f207493042078cba198409c832083ff010c066402d81520312003c043233e0312002c0051d6e001c21c8edc80171a043984005800e3b740d48ec311d23a1c0f581ff1de20cbc33e87d300160e3c1cc83911d563b440fb82ab054e0ab47338e9b1dde01541b1869d045a24bc4988a13142a248c4aa8309000a04bc1078e7106a248c2005c1a91d8607fc77887d311d23a1c33e832f03d634dc69c82271d5600b474d81f505660ac41038eef1cce027c12b8941141e255c4ea830706160d84005864b0d2e1a6411a8eeb00d2019c41a926c805b089c75581a91d8607fc77887d311d23a1c19780071dba07ac1b1830712b227dc49a89430506399c15c8eef0dbe1a740164283813e01541868256844f06a476181ff1de21f4c4748e87065e001c76e81eb05560a9c1568e671d363bbc1b180550d3a0c1c8fa822c83ff23a4743822724ea07fa113c0071dba06a476188e91d0e07ac36b8643040e3a6c1b1828f1dde0ab415c82271d56399c776839900aa027c34487a3045a24c450a893f049e0a0c13492011da10a3e0d48ec3000e3b741038e9b06c6190c32486d711d23a1c0f586df0db23aac77681f705560a1c91b8e6700aa08b44988a1511d60edc1c7839104ce3b4404d800d025e39c41ad828e876f23a474381eb040e3a6c32181a91d86001c76e83630dbe3aac1558e6700aa08b44988a1512aa1b6477682870c8e0c1c192832718da3b42103c2a70566493c75541ff83fe081c77782b323c63a6a103c699243107fe0ff8eed044e081c7774227800e3b740d48ec311d23a1c0f582ad05660ae47558e9b1cce0edc1b18055128223bc116420783fe3bb40038edd03523b0c4748e8703d6089c50a893f076e3aac15582a71cce3a6c02a8363045a24cc50789f5040d0ede0f5839904e6483a113c1ff1dda001c76e89f3040f20e477988a30eda1d020ffc0071dba06a476188e91d0e07ac91b868910763bac0ff8ed1053622441038eab0732089c74d82b305623bbc733809f04ae24fc50a89f3243a094645187730e81089e0038edd03523b0c344883b1dd648dc0ff8ed1053622441038eab073223a474381eb06c608ec113892f1262284c50a8923127e083412b832d0136027c7388e67008608ae08c80c4840f001c76e81a91d8623a474381eb05560a9c15686e91cce3a6c777872f00aa0d8c11d87690f7208ac77982019266228c50789f50e8107fe0038edd03523b0c4748e8703d60c9c0ff82711d560aac1538e671d3601541b1823b04564a0410641ff83523b0c4748e87064e001c76e839103d6083c4918a13125e24f41288a091d563a6c155836324ee399a016c22d0012095a003c8e91d0e07ac01683b71d56001c134826b04e609c41008eb71dda3b4415782b5056e3a6c7338eef0476027c36f869d1dd61ed40ff82571282283c4ea883b03523b0c4748e8703d63bc427d87d30c9507fe4748e87076e3aac00382731dda09ac75b802d055e3a6c11d8eeb0f6a0adc777869d0dbe0ad4733809f00aa09c4768820103fe09a40d48ec303d60e3c1038ef10fa613ec32589db12e224e447b822d0602003227dc6811a6e34e42248ee509fe011c39b888101990ede01688e91d0e0aa415d8eb7046e3a6a003c02d11d23a1c0f58007141e25045058eb7046e3a6c16482c71229001e01681a91d8623a4743892713aa) (q (ReplayFast.packedGroup 6 0x31298fc5ed1149264613183c88b6316c44c8849aa63b1c3c281531b8db219b435f870913a6277a98cc1a503814c5e010815c8a331bac28c84d6a62b11ec28f5313a5564c4697188988a1711dc28551bd808211b20c0c0a5019905ee0c0817a8b0f46f42c3530f88a6162426e899713554c36217929e940b162436289c50c5d125630d8453092a162247dc8fb14094c2e0bc802aa613212c453530793821af2982c68f08dd4c0e265850aa60319cc8cc52ff82f204ea97ec851118123ce47989bca5f71a1423752a781520332922c04d0d260872920c8511175483e2658508a40f3b94777815b08dd47ee77291d1809611ba8e0c4cf0a3d39de39d8508963b1a142354a2188f612fa50cc03d0082166a50ac05f0b9d284e2338ee4942317ec7724a0f9066173a0bdc17b0055280e29686fb09ba14244cc899293f71b1c92049f78c724702475c8e111d5094634c825093e30b7458e49e98c6a49124f2c8e3254d082e33f820a813318e404c49d983ee47ea1dcc1ed0771275e11e8e76860b008c90341f183e20c124e6c24123a118f60f7920e844b07b4112430983e20c22185c1f1061508a60f68228845b07b4116425383de094a127c1ef049d095e0f7825688af112422b44598892116222dc44908b508260f58208841f07ac107450b8c62142a2c5c5770b15161e2bb85868c5f18bc31e48a78c66229a454c6331151229631988a4915b18cc45645118c621442287c6310a1d142631885088a1b18c4286420d83d608322f9c9cd0be526ce4e689b2923b273448e48ed941e23b2488ca0f122124065078900937728544dd4981942a2602492ca151249274e50a89e8932f280c4cb4949940625224daca11136924ee508893a936f28644db4995943226524aeca1912b926e651089b892cf28844b3497192e227ea4e0c97113c9268e4b889a2931325c44c4490d93822432481c9c11205244e4fb8912937f284c4df48e79426239a4e8ca1313e1241e50989068c97275c32549bf93a2192a4dec9d90c9526ee4e9864a8be726fc2f949b9937617ca4dbc9bd0be516c64db85b0936b26d42d849b3937216c2478c9b30b610036478800c91db23b400652618c5e498296dc3470fae04dc1b9831e9ddb176c3138eeca55f05cc0dd48ab8c6622aa2ccc6290b3123de31b88f6a517178c96d523b90a24aba74dc1f91d3547c601b923a8c8b07bc32251b583f247c2743c637236908760f9821c843707cc10d446b889611aa238c44b08e11f762be87dc827715fc09d421783e6085a10cc1f3043108560f98214846b07d411a45a18af216822cdc5790b35167e2bc859e89af113c26b446d889611b2237c44b08dd147e31a851e890f1134243426783ee099a290c6350a41147631a851c8a4718d429145258c6a1492462c637118922ee31b88ba918318dc46048e991d23a1a761c1a91d850c860fc8320864707e4191431f83f20c7a18dc1f906350c760fc831ca33707e48cd41bf8c7206fa0dcc639037106ee31c81ba917f18dc45f48c38c6e230a20fc41f25154a7e428929ea3cf20848f34ee983ee3ba28f2c1f723c946be31c91aea5f305c40cb52f7808202420e0c63903814bd623e85cea5e710841c652f18a861bec8c252ef88f6157c26352ed8bc2238c3698846a5d703ac974c1a5084606f631c81bca5cf00ec04845998af220242cc48f7904a23da961c70d24d94ac631a847b0b9d4a561208fa6941718e4505498f8952173a4c1c5851bf10fc63f583f0927b1c24449c893130521ce3cc92c3131d0fc62bb862507e221ca499c6870da921ce43981471265125649e8494a46f037c072802a943f07cc91b497d92fa214494f842f253525f6958929512fa077c6508927195a103c1ea8ca905d6234422289731442287c4b48389193d4b9639b8444a5c721544298668a5c3156c28152df8bfa183c44e497d92fa179495852dd9422263a966c669110220644234b1b8e324b724bed2b103be076c94d8b1b154a2a9c966491f92fa247a96ec70d0cd14b6e0b9808f032d4a6e0e3929aa5b3214421792aea5af0d441ff52d5944218cc50f88a6a59b4b2c2b392cca5a70bfc85752d18506173a4b4c84f0c66106440b88a6922b24544b452cf909e10641e252cd82e618e407581b90342068c94281ff032d4b2e0b9863905ee03ac09581b9010602240d084c8a33b18e423d855f233949962ef9264860f18e42168306a59302fc01545898aee1622963c075258b11dc24d52c3942227fa918c5dd24614b062298494861b18dc46e830ca52b071c94a48f3801a27044795265901a499295fc6810cd116762bc86290b393a860478569025526b64e689ac9d1b3bdc746823b1d4126665108998a57b215c1fc92bb9002226295cc6a30ecd2c7617582e916394ade01d80c4a52b4a5494d52b5908e479c47552af8c6e4aba94ac1df252a0ede31c8423076d48c62bc9230a567169c2d2836c9ddb15e477643638af20d8a958c1df25294abe46f8757118128065018a00a55b18ac38f8894a55720743638846a55343547e8832f21614a9e36687190f8d4a962e788470da6121a951c62b11294a8642b8427253d16662318598a53f18dc46e881b117d48e62bc8629101a48e294ec4270c6e0eda94dc1df188148c63ff9230a533238c3e552978c720eda8d4c63923514a560eb8b70a4cb) (ReplayFast.packedGroup 6 0x103c62354a18c6e18e4a508cc7081a312aa50c6370c72102c2088c4ea93f180c30086370c7210c412c83caa93b007c334549b8c72525ea4b8b8d2933077c61e5497838e52560ea8bb6a927014ca3d5491924a523e4a682f0a91b236c46888d71a31522e30086370bea2394400889ca90f18d431c80a5290d522636f8252a90f045c2d754858eee520e34c86bea9030404063547f876a10c263ac05528f530e661c841518e951f635186350c6e1b8c3ce8766a8f71a741145479813e519aa3bc76928b151d638b8668a8e7029407f547180f624044a7546f84522d8e35f8adf938224e22d7c05901fd078e1c581e328de16bc5db41e38c7251c45c641cb839630f45b181e31609072e0e581cf03a62b7a0e5cb6d03962c4aa37c1c328dd51c631c8c3d03b22d8aa37c1c916d916be0e78b4886d330e40e48bac86cf0da42d78366a77717842f280948317062c9dd546d84d651ae0189198a8d347ac38454678dbe0bc49ce8252a8cb015434d920b85e2482c11454638c7e190c384546180f6517e4c48904a8bb1f5c18f54058076045ca024ced99da33a42988cf899cb150c672545b8a5a14cc6734ce58a6e15246724ced8a5614f467654598dc61cb2978c8d525e1515e2ee86290ffe3b92a2ac4b50d0a010423854538d021a2442354518bae14c431740ad826602b4015544f8bae513630b862ea897158417c87c8a89314dc39d9447114a16942d5862f267a1422a23ca27145226744e585090b4618baa22c73b1cee205c99854438bbe02240ab8196a883175c2a492d4a87f010434284b508dd50f6374868d05161cc2a1dc289008a0332a1cc28b282950de50089c8a86b18a4315922ca16f0054011862b01993a4e345868f112d39e67498245047e092473c4e93a16e091c11d8e92a16f42dc73e54338026031a820cec521123fdc13590c29d8b3b1413682771f853b167eb827120e53a56762824704763a52762d04104723b12a18c03d012950be0c88160a85b1a3444b542b8232049c28f5429801e006c0af5427847608fc7e7542589f215baa11d423284a401c13d8ff0a84b09dc13c9124a8473f44868827d2179508601f941f8d1a0862a0ec23b047e3f42a0dc691042d506600a80c4a3af18a440491d71dc93f267e4902904de3f7288bc32f1f3d42de1208fa2a0fb445c83e82731fcd3ee67dc9419216e09ac7f5541984de09cc7e65069804205927dcd07f20d209e47dc54179dca0592a0ac68d042d504e0218164a823188c0d7540f9182230c41291f4a81b1854317540b8c2a150c31754098c2a14f43175407808e501605280c6a80702a40635401809201342cd53ff8ac61c7c3e753fd8bda14229fdcee51dde012c0ae53f98bf617f41e453f784b20a929fac5cb02fa147c9f9c4d500550d8e2ed8362a7e3176c26353ef8086011c2cd5237a7b248dc264d3d9037e06f40be84c8a7db49b446153eb81c2039c01553a7808a4e9a9f4d1f524e722fc93988c0a7cf194418e53e58d7e270449653e3909e4b529f0c60b0a054f7e0d281bca7bb16ec2e584c4a7b7120c074851e9f7b09e47de53d9834205e40dd53d7902e0daa9ead37308ad4bfe0d092fea7a718ac9e8c72b11354f3e35f807b279b240c4f14915a59e24544b453cb834218429e4c5170add4f1e01d80c6a78b09641e1530b82fa4c2a73bc53f099611dc73b45b18c6211dc2d853c38e42225a9d0c84d0df621d250ec65d0e6117ce2f98a1c867b162c9d0833ca7831c0c43a53bf84d609e413b908aa77b09c413990c4a77704c40c153b980924ede348821ca76b1c8415253b3809648b2987c0ef0255125630d84cb092a1dfc9874a099156282431744b7896e12942e753b18d4e1a942e753af8c26162a9d6c5d10baa174c5be53938d064e4a9d5c1ef04d6082a9d2c27104ee41ea90cd3a52756486488353ab86560cbc7ff53a5a05e4e948a953a98e3e1c8406452d5a5aa18ba9d3c68d054208722c4c4530b114e96193911ea74709641e4426184c219a29d0c9ad12bd4e7e4b4841902d60bfc900c817240228924b1c2ff0832205c967896306d54e76901894ca73723e438453998eae230a96ad2d51385059e315871f0a0505860b3801302c14e5e2f086d3097d4e56057802aa7271a0444b5391899e4e3e07e852487e3212c1f8538d937e25fa923c6e9248d4e2e3ac93898ab214829c3c05d25cd4e16020922ca7071d5c74353818eaa14729bfc6a323e94df6344937b8dc619a29bcc9bd24b6115a9bbc85d078d4dd61079373931224b29b8d0df0b0a3db29b7c7610eb619a29b6ceef1dca22540ab936b8d1611ba079c1a301e606e29b4c4870b9d4d9e0b689a7102e26d451253658d1e11aa9b1c71f0e3211ba9b0c0a501894d7e42e88c4a6bb1724263535b88f614729acc5ed09c54b0e38c92c2a6af132c4dc535590321f729a9c5b90b9a065a9a8c71f0ace1f3a9a7c04708d94d36023934b8d1e11c29a4c477241d281630985d10a7a114c5025347838203de07880f700554d1646e88512687206c45d5341862e1f72984c81726114cfe349922ca67b26744e4533b88f603fa99cc7630eba220299bc6e30e614cd621681baa667114426f5331933a289c455532f808e11ba996c0a501914cae30e81430fd6162a994c42726494c9e00d815ca64b217445f5323944a05ac4da53218086)))) (q (q (ReplayFast.packedGroup 6 0x9406280cd0ace059a1ddc3bb0c212ae6293939702ce2ae4295853d15752ae655f85311571059e225844f02cd52fe225844d011e178c2605381889e11349c050399cf23ae47eb823920714e5e225844d272d52f62b380c4a937236ca4d54af8bca15ec226881f02ee173aa4dc66911a22b4440d86370af61134a4d85e50b9e05cc4e654ab838e2a12a4dca57284b075c54249cd939a2a124ecc0a913b14e1e07184d50a3d4c7647093429c07516439686e5117528862e8862e8abb157451045978b2e11c26ddc8cd13510e76212932487370e742f8839a9afb35f46dd8dc104ee35e26ddc26d1c0535f66ef8d7d04e236ea91fc635024a5092905c019018938dea608dde9a6734cc71b827704fa37d271bcd7d04f6364a716c0470d1648fa70acd9d1c5209dc6ff4ded9bda362a6e5c7530e9a19a26dbcdcb04e238526d7c1f903ee0f2a6a5c6f50cd134f66be8df504e636ea4e6c1c715291fb602a920a83c707b44e641c38fda352c0f18e2d1a7a231c71b931d05f652f46d781230882070c6db531d83c60bdca554db79a62361411c8da69a7b078ca7b8e2d03c61fb4a4d8daf1a4a210469e4daf8c0618041a783431aeb0f1c15483ca9a7b36dc6ce82391a8534966928d751b1e09046914d259b5e349411d8d3c9b5f08e41238dae9c5b078c71687ec8387171c2da83f906a2065c0e14e378fda17d495e94ae9c5b180c30082af054e0f241a083cc9aa3048c9c3434780ba02420f1c1e3070e0e2c716931d0fda180c2e385f50b6a52fc1a383f906a20d041a98eef0276532c0e1941f29ea21046ff43479c5a4c741c3838b0fda17d42da8e37068a0d1c1888eef2996507c4208d50a99707d42e185b50076531c02e8095012208d4092864d046612fc05c922ca97f0b74a75548b8b8e16d40cb541fa97e535271bc6030c0238da98ec7ed0c0618041a783431c6f0f1c15d83ca9bdb37b413b8e149c5b38b401d80451b46078a716c7ed1a9618dc2fa81e31c6e38b495e941f1706368ca6c883b0716352c30085c50bea16d436686d30d8e35441a883411dde1f7423885ff0bea025404b8019003a007c09280cd263a19a2a0fc5c50b6a211c1ab94b49c6f078c3f68d4b0c0618042e185c7108252d40f9834f06860d5410c83c7079604ec329868d01520b0c160802b29161f240358e35824a0312716cdb71bfe08dc11e823f1b3a350ca748e549c0709ac6c24dc5802a03323f6c6390c6e532c3f64d519aa210fc2208dfe9aa3377c2218e289a6738746ef82791b091fb63f68d4b1a6653ac6a88e331dd237141388d871acf0114a0f4d5184ea09f46e28d870152099c022864f043134ce21a87ed8fda533c7054b838d0e2d9602282188fdb533c6a586370c721fb45c18431070a2d925c1c7ed06a60d041a8834f064a361c6b38e031c6e00d4097867d041e24a44898d4b064a18e494d814903ca073462047ed86a20d3c31a85c70b6a53346c38d6729f2378ca7b8d332956046409381971aa238b40c387ed1c6609cc6e282ad1c6a0bdc3b7850717051fb6a66834f1b0e53e46f194fb10ca0d4c71b867d0682380c3e98ee929ba371471b8d4b064a17142da88470fda51f4a6d8a071c6a040408c8123024e241c6a88d331c5a027c028850701b153ee6a58404a9f309e41358e331dd23712a7bc123295553d631b8639119a236461694f3838e318aa78c1e50291537644594dca9df075c0ef8b66a9d7352ca754b65a9da2d940f28c40a9db07340ea8b70a9d718e494d8b8f03aa2f12185c7d3061532c665588d3196152be31b94af11a6236464c4aa195422a7c94254e98d0e539e01f8218a9cb27444ee54e3920624aaa70c6570e61537e48380d8a9bb18dc3dc88e4a9b71ed417d4d4b9a960bcca5554d9a97a536468dcd1b11a63452a6cc63711a2236c68c54d18c0618049d154c19a62090c6c2549d84ba096c119949d046952fea5f8d3d0486363aa5fc245297d070ea608639038631840ec8b688387070c0e48b88a94b1abc11a51db8976024a6d4d1db2365352ea6c8d4b29a236a431b8639070e10c4a5254d99a96534431b86392996378aa6bc1cd173d08ce32d8233005553566be8d2b048e37c2a69c6a9046937ee11a82d29ac7017402c82d29a97180c3008da904b20f241e5838f03c609a4192834706860d146a58443087e38a46c28841048a38626a5cddf1afa37ec6b18dbb088219f401a8dff041e210449194b523ee0b1c127809f1a9553466d486030c0210249d194ce9b530fdc6d494cf870e52826d4cda907ee533631c863729970e1c21854c9924638be8fb86449b5336a41a78d869b53078c134832506a20d041a98d671c0638dc01a87d3025e19f4107892312a60c241b082991bc6091411b82431c5e36a469994c78d52531602e8234a9871b7412954c18c722d7c5d181cf185552fe1248d229b4752fc6d18d2b047235f2a5fd4bf046e08f469154bf9a4a090c6ba54bd8c6e233446b88d91a2d52ee36c8708a973141c8d854b79b0a377c11b8da6a96b52d4a5b8d75048a36baa5bc23f046e363aa5acd7d1be208ec6d154b3891215aaa58d28118e952ae31c94aaa95f18dc64988cd192152aea5394ab295b077c0ed8b0aa957529c31c94a9973e079c57454a783a2071c0ea8afca94b10fc70554a38cfa1f4c3f654a18c725284623c4150826) (q (ReplayFast.packedGroup 6 0x9c46e4561fa296423c13790c8ac3b03bcb0dc55b2c33133c29056178e5622724c2c913130958562bf857d0645584e17182e9124d4e262679388a50f18d4943538b899e4e2aaa9d13f10e2461207ac0f52aa51d7e16782d504621d7c334561184620b5ab07c98113bd58361c99070ac17133c2ab935aac131094939525f8cd2470c92f5607890227a2b02c47b2bc53bae775901704724172927c5c102ea493ab01c73905a54fde17993f6a82312042e743ef87de5042998c73b2662483a4c8d257132200aab00c171029e065a4acc41d12b157fe08b84c2abfb0054013815cabf7467c06655f99dde16842ed91fe9043208445f55f78d1648b2afac0310cf208322cbc04b0b2d57ce4b88938abe3166c9828eeeaab31074aac5521829e5482af7c2f304b20b3aaf6c5e327dd312e20a8c4aabd71c7c2b387caa86f50dc3cc55e9847a524aaf3c1f903ee0f0aaf2ce9324594a264069288abc703bc3ac89e8abc34f6c92b449788ee14a424b55df85a20b54aeec0630469576e97c802aabb3010c0af55d78eae22ea8e0c55b23814cce2659332abab195c397459380ca164aae9c059005554860d39520aa7313d49a75359810654b24f8c9f12a724d6458a55d1a33e135a9a4c5292691569669b95a4ab9f075461555cd839a2d6aae5c1cd03aa071c5ad55c9930227caae3c6690e1e571626882650de9570e4b8892c8bdb0f945ff44dd8c4221d42f684dcab8315a43e755bf8df630a2981c52b2605473e8e78610ab7b0ba464755bb85125592adcc68b08d556de16e8444a9eb1cdca7a4ba78c422e9aadad1131f120cb4805553585ca54d2ad9c7590a4156b68ff95ad08dd473e42e91cf2b630f24ad7c6f309ad4e0e2129382986b113461a55ad8d160a92ad5c739241d1fe697187f8ab531a2c34084beab4f313c64a55a5904e10ac46255a3904e10ac9cc55a184d63ffaa80c4cb2a01567e481807aab3b2024393889cab37157c8db47f9913622643fc91aaab33103420a8ce2ab2f18142925595844e08d2abdc64d2af52dae077856a95c32dac0398ae0a67f013499f559386aa5646024821aab1f04d4190558d9052208c8d5558b8caa198439855898906173aac3d14b21ea09dc814558588fe146250ec6511439560e13b902a89cb1ba413344e189c2179c27252fb895a4beaac0c1352aff0d1418f557d8d161b9c396557b8cae1cb2abcc871231d55de02c8090aaeb0a8439955738d220a545b25571850a5592ab7c68f2adb011c916556b904e230aab4c29d0e6516d62da8610aacf14aca06421d8d1a0872ab2c0a90191558e12f83c8aac3485c261555f8d22086aaaed09120f609dc7e5555b89061492aacc25905a9555e3ac955581de1482aa9c0fb00555546306851eaa9f265426f554d88fa1ad2aa5c7110cd1552642592d4aa8f1a2c9d9538788f64e1aaa2c0ef05ad550e02e80928b0f14f422985870c5d55061e1837105a154fe290852508f615ca8e7c63710ba473c1e44b2d8a7a2cb2a9ec085098554ee348889c998f28640cb4c4f85d60bbc58b4c4b882210346634c47988e312c627553993e20b8c493535985d60b944935075a3063e4c2c2916e8bd317a49ac4f179fb24ef483a4e579be6392c3bb8e569e133c9c78482711e2d41fe83f9093221e0e54892507faa72422c1c8907eaa730e641c99102aa6f11342bd85ceaa6b1bfc3cb5533aa5614ac6025531946a079c542552f94c20754542552d816e02f401552f98bbe054497c552b8a5214f460d55299502075452f54a9a94e52a2a93d52721e21ecc87b55278f7a1edc875552585660abc4625523890615aaa90c3112a35547e2d985c1032d3f267e4951daa3a09e413590a8aa3b43d41399078aa3705c409d5519a17e3f4c13e90dcaa2f05d4035551585ee158498755139dc645a4123900aaa2342fc86485851ebd543e23f806a98971034625550d898e1304a85c6852459542602c803b0125541e428875711be22ea583cb2103aa2c1aa82c5470a8614b459b5503944649dc1cf55018aee186c4db54ff94f629f40154a6b94d629a4015408191f61e6203fc07f00020202a7ec175010e065aa7dc423235153e6428842f117d53de07793158abe4c52a7ac3d305ca1112a75c40f08162fc2a6ec17f085206faa6cc52d0f2d162630d85889897102c2078c4aa9ab0784a67c1e515f92b7656e81d103aa2b8a56ecb6703ce2b72a32c23f28c94e8631093a0846707d41194ced99ca33b2a2dc53728b553360bc81b8a8db090ca3653bd84d64ef2831c63720c528863098a208b2f1a3c2cb4dbb909636ea0c5c05b031550ee054943aa99700fc10a533582fe4cd2995c5d52655082e0f5820aa7730d749dc45998bb616629fec73b27fa22a29f9c5230a42120c9f95271a4c215244e48a010f352086412882123ea285c46045198af249c2284c53108ee1422058c61101621462a60c05f0946121a501c4cb0c42280aa24c1a50c72215c3158610a2f706940dc50638af611342f290399036173a7d8c84f28913eb640088969d1b4274871826d227138167028d93065e396a49fc7eb127e162a73cce791d1a09041238fb09def45e4870877122f53a76307889a9cf33bdc83182392041275e73c903913ae3eb41218e9c838b53040e481c5147d530654281d314692afe0e48a34957720bc2e74167802e) (ReplayFast.packedGroup 6 0x4f02b72c62b0e565b92992c81b264949a6934920eae4f06943085725900e58c2b91c019018d4a369468eee999f18a43084bed97da077c66756ab82e6282cb559284a6734ce49a257218fea200c69b46ed88a6436226bc6ed09ad5c7e3428846ae3b1784263571b89ea501aac8c6912b21232646788c9192159563389654ae33069442e842707915ade34e86df2d6d5c5e90d91f723b2190c1dc57158b8616dc2e585bd276212a436a5713ae263eac1208eeaae2707ec1238eeaa3c3478411457118d021cb2b87c42f01fa2314305860f0a4a172c0e0570d91962c0ab85c0f705824f62635d1e50dd231ac1335709814e031a8a7d14b229e1dac8a257078afa0c82b82c1730371434e86790d30ed6434203cc989120a01e2b81c17514295746ae88610ae0308d40c78226abab1934aea56ff83ea07dc169524f82e2493a352c6a527624724b7ec5dd08e125be36a881f12dd468eb7e91a3226e1dac89c56fda276450c3c09148adf704640dc53bdadf64efc9de906aadf73f3c7fc826f1f7555e6abc9192a6eb00e49ba8456aac7021c046802b24ae558aab0c5690da655844eb56f98106023c0c79368823b064401e811d2aed45be8b790190cee40328b7c67f0cf245bab7bc17322f55bd64cc89ef241e16ac45256f3807a0592a81c2ff2a0625a2b78d2c30f4649021f0c84d07c2066c1cf51b9834a46e2b77c72111c65992b76c3072dd7183c99a51b9884646e259dc8eb10b24c7257dcb3b03be2bea286c50d13855ba61f38444a9eb103c46894f512d11cde39b8968adcf45347ff827321215b9642b83fb11355b8e38d866894332864af856e18176030c01556df82fe06ea9abc52b281a4d5c4e1537988924de2928c77f051d352e92883b89653206c4614b118af615f430286071a952b865708b1100ea01bc5944ae195c22deab6ec68508e15b6e26d848d08ad5b6613487308aa31dbc2838550adaf16ec1be96ccadab341c4698d0aada7195c36a4ca991b232a2b68c6852ad95b3e4b88742ad9b0a0c11a80670b9d52c6a58820ca95b1dec3c887872301441634e82370fd93fb614d94da9eef03147b7c0a703713d26a5394ad29513cee00c801101250ca619491051ede0cd41938f7686533cec1948ffd06623f82194c329066e3fb279dcf3b1e7a0cac7a44f6fa20a3dbc1978f80a20b0ce4199832d22095b2e00c801101215b263b894baad8f1dbca5d47d58faa1f641af56c586fe531ab61c1230076472ab60c195097a025a0a5c12f02955afe33e8339006a0832a71c03329c601eab5ec09f0c8a5aee06c890d12895ae649c89472d6f08a40048252ad6b501ca0284c0ad67183c0e056b1919a21d2a22c41b288959ee07685612cf54ff64f789990e7614340d993fcad5f1d643e556ad909e103c45456ab823e06840dc56a981fa5372af6c17501ca06e21b1c08f0bc6189c22e83630aca57b426081512d4f02e461a56a583be076c57156a384e649bab50c1db03be2c82919c12f0b0a1f4c0a592330fe126160a5898508b55a7e1b7831aad3b08e4121903cad375a6cb4e8f4b06523fbab4ec333064e3de2b4dcfff1f060cb488356999db2124489a56978d1e4cba1a6c34d23355a562f08572ad271ddc3c19194ad23003c00d816529f94cc62969330ad1f0c6c74d8137032d5a3609981aaad17184c30a8619182130de0e48c36a9c7538c1055689a42e5a1e10d868709893a1e21381a5264a3a1c2e682c50381517e338849100fe517c22b505ba1ae416c11f823d046e45a4771900b2d0b00fcb41c68704355a062bf857902c959feb3f90f10eea43a2b3fc77d0eee45fa663c5df02ae331ab3ec7d7063959ee0b98a0b037204ac0d09284ab230d74ac856798cda1a6c24987810d7d59de33881e32ceb115cb39c9811261596633f89251302596410651cf884e069442e8637239d4a3e2ef928eace31bc41334e07ac82381a286c99913de14323aac75510a24c72b37c3572abd59b602a82289977161419c8cbaacd7089c9b45669902e0db2b33c2f51b961f1ab32c3fd1f594d5e318861526ad598e40b88d325a95986314885111294c7e099815c8a1f15e42be880e8a1b143c28685ab263d597e2e581b8acbb1d64b0e565b82e606fab2cc14308b1595e32e8320acab124422b424f813e093ab29c2750c7955f63f5893f927e246e2d2891a81f703ecb1a4d138da21b2c8fa4cf591a623646894c4b91b233d2509c8030bba284a623cc4b188d53560eb94d4a75f17449d7534190464d02275c4eb2af916262e98588aa13045ca8454fd8bc653f2a66c1a129994a9695592a4a93b07d4a4e44958a6612529b6c62926d927ee47189faa883233ca2053f582f24fd29b3c63326cd3ec64678fb0aca3134437a564f8ffe3bb2b26c8711d79592e46988db168959268af915d0ed6456ab23c6cb08fa12fa56bc8d315ad33d64698cf4ac8b10949af56438eae4c72938c6bb24e131de03986bb1df52c46588807118ed21d64258874ac8315fc2be831eac7f16f428f53fd915616ac9fe563d892249c2b1dc84b115158e6240851eac6f46ec15c960aac6b133caad56338dfa21d2b18c5dd1de158be36984c2ac5b3794308562b8d0a1f22b08c2f3059d263620e9611131958a613b901ca70f157c9c356258d9e5892b13c0452b7558963648668ac47185c43a56219c26))) (q (ReplayFast.packedGroup 6 0x572ca778b4703ca2e7a2cdc7652e1d0d76772835d0b3527361f68954902b1cec46888aa83bb18741f38814803f07744e68abd145e007c51681db14dd28b651783b703b628b2517c01f14760edc51781d714692af60ee801f25d62ada55cc5cd2dad16ae29586150b4a16ac317933d241d29f603686b7258928de17a9558914b185426594472dea22944e185a50c5d111e2f084c483bb079c0ee439d903623741ce41dd888e077455f8a3683bb29f422383b703b92acea4d8a889563206c470839c888f111c53ec01f03be29ba53cc6bb2589111e975844694cf206c1ce4a5d91a6236456c4a5b87da5ac252cc81b11c24ca2527c5851efd2936846907704ee3f1a524d08720e209dc7e0445591a21152523c1e5272d17ce4268631099617ca516d76b148926fe84890cb04de45322c3c5d10b0d22a66858aae83bb28bc0ec8a34838b071454a8a3703ba298230cc619150a189430f97668c33185c30c473d8c1e225200fc01f115252ac39e48a9803e2b0452b906315a218e4a578aaf150a22a41c58aaa9153066c1ea92cf122a25b4466891d2ece187c0a381ae902b1fac4aa481385d6111239eca95003f007c2234455881e5da2223c1d503be298200fcac12eda5dbc5608a79088e4e5c42686390bca05cca9b801f138627bc55989692ee1007e30b9451003e28840ef852714e252fca98401f8c2e514431c94af03be185c1eb844b002e00a4012801f152229f45358a7112aa1f7c6558eed14ce4e1453a4447aede18e4560844715b2296ca578ab112d228a44e584550c331864309976288ab29e4a288abd08aa149c29c8537157252fc5a144559442077cbb14447aede2b0453c844b088e515ca7f8a2d14ba293c427840f0ba2184cbb98a212cc64b544e18a47102a204c4f78d0b2ed222a42f08a590e7a2924471842922b2114c22a8a4d137e1c7c4f3870522d55dce53c853715722962a7fca790c7252bc00b8029004a007ca7f81df14d553fe2259457002e00a4012801f2ee6077ca7f57738816174430981df2a622a4442796630a4e14c4a5f8a70aedf234cbb7977183be2a42bb7cac12edb418c9cbc1df14892ae653c85310a4e2ae49cb8abcaed7078451a5769909e1cec454576788965d9a559c811103e2acc20788a6aecf2b34a2b8ac4aec7112c00b8029004a007ca7f945715195096216929e9ccf206c4708e6695830794a124a7994f22b02831c17320c529e60ef8a78a3d7177c2cd4cab8bbe32aa685c81f0c7205fca9b4c678c0e18042e74b458db219e438391eb28d5034e5a28c6701a6342a74ec5fd1d391d1e17b8f488e8b1d143218746ae5318a4772554b8e3a552ab35c971128d5956088849300fd568e14094e6aacf13d40635507acde211aa76ceb1285b04247325313a626112ca2b48f18c62186e29484770aee186c22988f1132a267a989c5dd26254f9e1ab942d043148460f6869d24214e869f3821a97873a0411e8fa6978318ac9434bbf97962efc20993a0977f2f14b969763154a2f049758bc302e603ac0dc819929da0e2c5df54ed909e0f44a81450d8a6e1cec28653a1ae5a2f029c2c2ff12d228a44e58a2512ca106440b95670b4e0daa8cec1b90c1a46729bfc76526894df63ff8898a50318342814cab82b2167a5e4cbc903be32aa93ec42f24a703acb2d48fb91f6483a2f9c5f3274144060b980eb03713f86940946a995b1a3c9c24ca9a45659aa651c57f2795328625d8572869b1f5c1a64c9f8f9e4df43e64c9b92c2469a50ec85324a62872621d1eb041531060199654954f206c594937f117d2a964638cad1036541c1ce8ca119521d5cad18e672732575c204884910b2310c46c83d718820674a768aa7154a23ac64f892707165ca4200831d1936506c17f8fe122020e7c11d927c9887206c7338c4319553286656881b118e0e74a838ca111b2328abb2c6072685310e0ea8c42aa0f32b44be97651036541abb2cbc511b62f1abb1c1e5169542ce17f90b2995b32b44be976311a62f2abb1ccad12fa2f12bb0c19124ba13129b1d36311294c4ea2b87ff0c523a4c989575f832606342e7527d92d625941b34cb1a82a506c44b4a1b8816286a657c2ff24f932a66548cab11b632ba654c8d7195132b665888d9119a32b2baec6810f3a1cbabadc051092201ec9e686c2aeb30e8c1a0831c87530e9c1d491d4aeaf01548ec80d5121a24dabaac6e30f461cc2ba9c4f525f55d4609384f5019522f602388bcad771a149974257813e141cb5d8256ae9f2704361574d8b9e0dfcaca57478d365d1aba5c6990d7e2774ba4d21b03c55d1e35f8adf23b148ce3e0812705f501e602880330cee1234b6d810700f1239e0f7809f00a2239a4c2c5850cee04bc919870313095d164e88742ae87177c7724b6384822d8aba0c03b02464d825b1c69b092200cc33b967703c61bfc5b1489f806e227ab9fc05b031e0242a37c23b0d360154a37430b825e0c2a115c0a5045501f64c4890500f9002e3da800aacb3277c4f19659120601f2b9ec69b23c15cee020936aae7317244235737908e207c40c831eae6b0d5ca0a57338b0a00dc91ac12f0fa60cc491a57318cfe11649b9d37304155cbe0eb8bd8ae5b03aca6e572ba616173a286c50d14414ad640d92b4ae53179440d88e11676211a727c7710f06393a9e0cddd10e237e21f9c62507e6) (q (ReplayFast.packedGroup 6 0x34742ba966d0d421a7c11282f102d626c44fe94a31b9e1e1cbb854a39b9a1a8c39c86f726f61e4c41d81f911ae3754a518dbcadab349cb8f83411b9a4ea43d384890a2e046c2b853a99a4e5c7c1a08dcd0912374c9d481052daa3522b8fcd27048600c445d892b12065d746a4811b2e3e3734b8d96d52e671e9c9e456d59b9a349c6e996d52ee15c6e18582692e355c7e1218031117624ac481975d1a9224b44e08923243619cca428dd30596078c6cf571b89b213d49628dc6adab00c412188bb1246486caf4843b1b3e0b1c6e155398592370c420843b1bad4ea60188243117624944a6892324360c2c13495e91b3e1aa49d48dcf0ee20bc29d4c6810f661b527f6c2430f1e124c3614cb9806218242e088bb124624ac90d89030fe235240dc805102065c6c58248bb861609a48cc867d0ce6375441d8dcc8fe30ae41588dd32926367a14dc6a326f5034e18586090c0e18142de85bf0b8208e46cf82b12a4a0acc1578d491ba614946e181c11146034c3b68dcf053610dc6df43418af254e2185c8bb27523fb469380310fe219f41858341041a248c495892d2436240c4e096d51b3e21046e682b119723524028971f05f61da4bb5571f8202049cbb3807aadab078cbbd4feda75222ec3f8867d0616048c01d82fb2e821eb46a48dd31fda0d04b9994b11b3d4ea6b6a93a8ade3048c17d56d5908222ea9d4cdcd0476091c6cf8d271fdb0c2c30485c10562048cb984d158af215fc1a896f299731a6c34c8d9f0566374a56bc3512d0122ee3f8830b1bae22ec65c8ad71fda0bec6e78869024e37243c2863b1a292b5e3ef85b30b7e375c42392ab0f6a1b346e788690f522c4456b8aca99731fc43ef830b0c0e16fc2fb85b3112a32e47f6d76f11764ea46df8dd70fe21f7c18585bf0b66211ca298fed2de2374cb6a81290242349c6a4971f0fe219f4185857d29560abc6de8d9f065e5d3e11c94b0adab374c1858dd7117618142de8dc90a3a1de4b6a85071a920ad4b8fc43d1b855bc637186a32eaa1b5491087669177181c2df88bf11760adc18555af892256ba65cc7b5108d1fc66ea87f12de236fc1858cb90f724ea62208dd69973375465c835906165ddc17d830a99730c2c3f8976f1baa20ec6e685790d1220e46eb96f1154a38b46e3971f0a1e16f42d98cb900760bec3dd93a9097e3cea65ccdc71b9a19cc2de85b31a4e131412384912efa083465c892d11b65d3abbec3e31b7d5c7e08081270232048c6e48d491a4e1e2c123975aade30d4cb7847f19baa1fc4b8f8dbf06160d4cb4086090b825ddcbbc8f4900764d840dc57798b8216cc0cb94d4aeef18242e085b32df6048c0cb8a2caee73cec06247f18fe23752185cdb92ee60c2c6ea83532de2373c13c87f1954a20e46eb430b9b725de413c8dcf0616091411b82431b9a367c69381f50d52531cae9937b08030ddc16a430b86160d0619283392d02357a185d76f0cfa5dcc2be820d124624a44a992270fe221941a096810802357c1c7830b1b7a10e4a558dc286830d041a88dbd2eee357a3f8c5791c5a371cbbe834106a236f46af87d30b0a1fc2bbec5791c5a371c2be96811abe16143f88cbd0fa6222c6de8dd7295610ec6e157799b725de4493577b90823732bbcc245046e090c6e68d9f1a4e531c1bb84391b855dde1859775871e1012bb9d7731b9a09146df8277124d5dce6df8277154a5dc64208dd6a6f715f42bd868126f55dbe2bc80391c5a371abb6c10300f55dae35f87c32ecf124c6e45539891212442498dc72a723722baec051020a01eabacc579008e5b74ba984891b92044c03f568180865a02b78c8912de15cce30485c10062349c09193612e6306e47a455d3807615ec2bf80a52ba55c7e13e82711b9d16d62d985b48aa3041c26d8550abe71a7463a95f30e855c6e0e68076ae1f141c63a8937121a0362b7ad1ff2b223b929f2c6990062091c24993e523315bc6344850e99d3152c2a78ce8adb7419c8c982411e01339e67385470a862caa673cb270a9e339a4d0c48926d50ef6105905d225d0eee1de83ba8aa354c424691f313421542b52c8e5106e2272a6ad4d52d4a2d6c0f38adaadaf122c96256a3ad4643b43bf90f2ad471db43b990eaa6ef06949bb446b88d64d94b8f445989221162b49c7af2791582642e9608acef237cb7855af806659daa2fc03328bd125623b8494a58b00e49624a5b8c4a296a989c8e32625556633d9732aa8300e4b9855318cee5b6aa51c32f294553fe33c96a2a9df1e34b4945878c2a161a9c2c67f270940de1379036a48f0a2c923430b86620c2aa5fc6e32eb952ae1b79758a883046cb8d489f8cf6227a9f8c03f2cdd4f5614a8b829acf0a846b340b5816a56ba509c62714254e069c0801ea54b007c952498dadfe26329cbc41d2a8112562e98494a6db177c9b64959905225629c2c03908b54dc60b99443246d4d0601d9360a653217c9a04e35807602a471a52c58cfe4f54105516ba31e40ac1238efea2b301241aa8214a0ef011c71684ff27e24daa82ec679233140de04f94c286930d241d6813923693bb61968331205d342e9b890fa995732ac6858fd5047e405a685c23b046e4382655d05d206e09147d54ad98a562ce2057c1f70022009405784c8958300441334abf902e510255ec67928d528ee2f1808d032d28be07582d6945b) (ReplayFast.packedGroup 6 0x216442e831d1892286c17f88b3220e235c2218c5f1aef0bdc8574d5f8d5a121a6a4cb9303be312269dcb9503be313268ec2cb20a1345668a8d1d10a234860ef81c718c1347668a8d1d10a221740ef8ce09a3b34540ef885d10b2183c99a831d10a217b42018d1d05fe334268ec60f266a2144668840b085e43f268ac85d10a217b420188590c1e2ffc68a831d17de102c17f90fd1166441c68e8ba31a4230aa693c96712e5348622181e50c76079c8578b5f21fe2c0409097049a3b2144ae74d15add62144ae78ba299bb3ac45e4c24121852dee1238fa6960b411485e8237047e08f47f891232d0a3b322f6c3d10bd9261e1f683d7179d254e2bf97069253104c97293089177108c9a346479ade39642c28e3e8aeb20ec44c430b83ee15f42bd830a87bb0f7412282431a750f7669082491b190d4e4388e5086171ba495f41ad847e06b2184c5790b7a16ccafb95b90082131a069d25b13da278ca3186be807b00f46bb922301a507c63b4957481a7034c6dc843f1b7d05262c28cbc81a700f46bb8295007a35dc90f8dd501a600f48ac8d7681a700f46bb80d317063732069cd5f007a35dc8f78dc70b0a034c2e085b3032e16f42d980d30d6e13146938dc7092215e40c38b7a81a700f46bb803f0c12181c2bc85f72cde37540698d5f0292539ca6591ef0d1a0d3c1a18dc71b9e22746df8dbd07961614438955919ba0f745e44149807a0a546bb40d3807e15e42bf83550322058a01ec03d1abe3454069403d807a373433980d3061618242bd857f0b8200d40a48d49037207c46dc8245021200ec45d8923125a486c4e081ad1b3e07d402e802b2a5a3cec5828489036652146e182c91ba507c630485c1029206e42ba8dd50c0e15fc2df89291b3e0abca928dc303e2261c1e68c4683e3370c1598dd30aea375401a803d1b9a19cc18582690c12181c1b083711b7a0f34097832d041e248c4a989d103e20c241c886471b7e09441a98dd7110e100a494c1491a9200d401e8dcd04761a6c02a88bb1246486c11441ad8d3659b20a4c03d1b9a0524122823b1a3a36e20a4cdc901a6045c02c8091030a574c01a88bb1252244c2ba8dd503f236f4097832d152e05241a981ad1b7d372601d80d2997301640494b07808257da2bac575061609a401a803d1b9a19cc19c820f1256496c0698b071972371c44f848b024a372265cc0d3061615ec2bf93a91b3e07d402e952c960f15d409180d28aeb0c2c1348035007a37343398339041e24b44e08923243632e46e38575160e367a9d4c03d1b9a1a6c11d80d3008224b44e08923243615e46dc966d1a924ea42388489095e3fb43c78dc8a7531954ae94b07807a373434d823b160e59b46a44b0781a6010401e8dcd0af201640498489095e3fb46e487811c5a373a2bac0d3008207d402e8093095e3724583810b0ae92c1e2bd857f01a601040fa805d00560c2c2bc95d3017648b432680d300ba18242e0823506ee02440e08385160d3fb6339823b0d361afa65cc30b04d200d401e8dcd0ce60ce4107892b24b63fb4069403d81a60c2c134857928aa371c01c867f197200f46af883b1baa0ce4107892b24b63fb68f8889f09b212240e5cf3b278d00f665c80d30af251546e3867f00720c2c13486090afe17040c8803d02c6025c0489577064a122425d805d041e37246cf892b24b6115c26d8dcf053a36e40dc8237039534562bc857f032200f40af4cb981a60c2c2bc857f024600ec06081251b9232e41518dbf1a2a357c0c8815e9a2b034c2bc94551b8e19fc01c830b04d20ccc0d6820f1256496c7f68cbb8b0a47c444f853d184532e6069857928aa371c33f8039061609a40fd8dcf054a136c68a8d5f19720c941a9820f1baa24ac92d91f09973034c2bc94551b8e20ec65d8dd48fe34a145164575aba635221a0c489012d034e30285bd0bee16cc6938341197237243f88d49020e4ea406986810d0a373c2818dc70982136c2468b2681a70d0469394a30472367c35481f5275215d46dc80d30f6a1ea458854a3a75232e46e48d270fe2352408380510b7a181428f803111762c3c589892b0a62567a9d4c30b0aea0bcc6dc47f19a4e15d46dc82b11b3e08e401888bb1246486c3f84cb99a4e0d042ba8db90f824ea40698cb8a75315d40938db89fdb20ec6ea40d39a4e15d46dc834101a65dc21a0cd271b9a0d046e68d270062091c45d892d138219cc2ba8db906163fb46e493a91ba61a6435f876b053a373a7f6cfed1a4e00c412388bb125a27042ba8db90616041c6a4829d1b9e59e468e53a99b9a3fb469393a9020635229d4c5751b721ebc6e68fed0202349c123971b27913fb66938031048e22ec49589030aea36e47f683411a4d3fb603d805100a6352468ec2b11b3d15d66938031061609a412188bb124a25342ba8dc9022634746e9877d05e1347669385751b9200c412188bb125a270468e8fed1b994dee0f2807e9a3b349c2ba8dc9022600c412188bb1256240c2bc86a31a3a4dec0fa80151b3e014c03d8489091a5b746e34d1d9a4e15d46e48031048622ec495890324b60c2c2bc857f0b7a16cc6e795311b8e1a14023975908e254340c280c102be5de22bacd270062090c45d8925129a24ac4818929244e248c90d85272e3e0d046e693a92daa3524028810500ee17642ba95391b3d15d66e6830b04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x17ccbf98b7e816328b440d86370b02217421392a123425fd40d291a9037a170405857f583ae109cbf9ca5314ae5fca8e0c0ed23815fce05f923694f314cc53c40b18c5a02c2632cc652fd92de61ea83ed16f15fc61f283ed19815fbe5c388d71711319646d88d918c95fb663088d718bd1e5e2a187968f2b1bec3ca57eb8eca5912bf4c1a128255f9e21393deafcb03f48dd57e3817e495abf0c2371fe95f7e26986f4a807500c15257dd814a04aaaabc5612aad5c8e0079722afb7206cbecd4531c055f5e07791e505a954fea9f856eafab17e43058898942f1dd48614821942e2082693c40b07a20bfc2228d27073d5f4e9ec80f7037d5f464719350af9f023c36a57cda5c62752be5c56725955b8e38796e2aeb30fecbac57c98a4a007abe3c2f726a15f1640d88c4a59302e49644cfb8b964c62608cc1103be33eab7ac08f25dd0d76b7a91ff06b95f0e1bf837d195129e62ec807514f10ece1d983b1016a1842b7ad4012dea557cafc5373a6e64e12be0c64304a55efe1eb83d515155c9e31c831f063659043ed9726ac0f0c7c19447518ea2581a94ad2951d0132de02296828bdb0f9c2f64987930e2f741ea8cb6af7b3b647ff8247228d5eee61688cd18555ee64408896af6f08ec82857b5807604aabd9d3db099e5e92bd8c1e51485597e3ac80ed0ac214844f4860d2cbd5ebebc89412adf340c411b82392f454e962fe83caa11f5e84864826b211d42e679c83371fb928662ef819114313f162bc93ef2bf5292652490b904e23f1285cd3a51fe936660ca96f89b2f02a40ff4d81af4a534a6bfc339217135666ac8d7f0662365a6adcd811ab60cc46cc436986d22c2a61bcfc11faa09bc80c436986d20bfc61b57ad8e321c7ca2b91f900964bb49b557ab843a4edc44b57a9a0ee130abd3c27120dd5e96007801901994f3e029869b279d5e8e75882711d495e86138827706663d52bc9c3cb0c1a5e4c92b575b80665d6aad0c44f2f25557635495dca77f540416853bd8c7e19043a153a5949209b47ea4fc5a10e09ac8604fb7aaba3edcad090ca9f6f4e941368fde8a3b1134227851d003d3c5e9de8f171f6e09b413d8fc49f6f3f6413a8fb69e2f4ef49df827d1e2d5e7e41d8896af3b11dc629524b8622492abcdc0a92f333ba4b38889aaf2f1d4c36487ccaf1f02a4bc757398152099a3fdc5b72e711f5642b83130ff61f543ee57958f8e0afc4eb4fa39f423e8c1368fa6a06340c4819826b206940c613b82712061095e36f8256af271134bc4801ea7f7375401080110c524fec2d085db26d554063ac801f1b9537160118dc48c6318c4a8057918042004c066577daefa3ce2bc7c03b0199333e2bc8cceaf1b090c878578b9f965e047ef57898ac2147abc3c015004e0592bc2c01b001e0592bbcc0f709913ef67de97789eef00ec9a08f768b4318a42d05783827206aabc0c26b04de40aabbcd7791fa15dfe38f80caa4c7004c09c9262aefb3cdc1378f46990f1514643577b8042004c0625779a1a209cc8365069802241a2bbbc6c711013ef67de900704d6424a7dec26f1f795dc618e831b0cba0084133576f8bea180444a576b84e63da279bcf591eaa09e479b48258ec62094b225433804250ca9e8c60f0bfa4f42bb3cb15161a1bec58b575990ae585e3159616ae5f5cbc58a854316195cbe2a78545190930fe0e98c3eae3f206c45f571b903622cc45f570791aa32629f6c64d0cae4fb2b75c3130fb95b5631385dd1dc930de61b8baaad1b11bc2cf52ef8bc64bba970c4cf25c1598e42888dd1135573e20996629a2b500410a4b0b9a2a31ba56ecadd03c22c2aacfc1332d1a0fe40b25575a33e07fa576c1df03ce2bb29a3c17f08524d1a585cadd03ca07345855377884e4ddaaacc34b2abd52ee3b594baa6371dac98d51998ce6091c8cc5539830e01daa92cc1303ca2d52a70c64d29c1528e67e81df18294fa63f987dca75317742e7437986f2173a9cec3892b954cd62f084c0a64f226c31580c6a62f007c9f48766a61309bc0829037273a0bc295fd4051db1216e15293bd1549216642c885b1a6e4fb28f0ced71db221a476a4399a2520e648834a1790b2216c50b93eca08b003c993439987324242766c69b0ce647825bdcb7b1d2d375e1b0838c9bab004498b4dd38bba370c40188469b9f073c5d14dc38d0a1a0c7724b6983922da26dcc013012522ce4598dc30c1e36e2459c8b31b9337346e48bd89b9b077c0e38c449b9307545c84dc39166370c6e3cb4d03be2dca6e1c8b31b7f0794b974dbd871228b26c6c0552e79345663882ff18e522ce68a83e710a2217420188591b1a36f46df8a2d11660e2418e8a1b17d635de0ea8b92916752a45168d1507ce214442e840310b222cc1c4831d1aee23640ea910705fe2e4a6bbc3e717d60bfc88388d7088635dc6144dbf90ba2e540ea8bfa9b7b363442e860f1b7a2fec0f28db916a136f642e88590c1e4cd418e8d8d1a2a0f9c42884031b7a07942178a1b255e2d3a6dec85d10b2183c99a831d1b1a34541f3885108062fac2178a1a9b1b36fc0d88d8d1b7936fe42e81df038e36346264dbd83ae183c42e81df16ee36e621792ae96f72dec8244d8d9a2a0f9c428885d080621643078d8d266a0c740eb81df085e286c9578b749b3f4a140cb4d8d9a2a214442e8403145a077c7a4838907ce) (q (ReplayFast.packedGroup 6 0x295636992ed0ad257043e688190e32372a30dcb7f16fa114c5b68a5314ae238c31c858101d60bdc30d8a51112a56e46f28d672bf63f4cbda803b0f663ad412390da94a3238c3078853037227ec4dac5bb0b9a211a30dc0eb16fa4eb42fc85fd037205a42e5861b2f122e023f0c1d716ee60341ea861f16ea1f843f3c7df100240ec5b947e18c56294c52b88e3255a183c42989fb29aa4d4405f80b926165bea356c3ff12fa32c40fe8f3c88f30fb405181d703be108423c458387f60be469b4479871a294c52b88e310020fe4189889716364aac2dd94fa87c3238c36985e125da131c3e687f30d5a327a051c0b12fe6028c0a281d703be2e245b98b77081e0fc2051d7f30162028c0eb81df300d05160eb91c68147187c2bb81d703be2de47c08b771716212c4e688cd1b76066c2078633102e288c5128a2b136e1d0493b894312f60f841d08a5b0602028c36e8f810fce1f845bb819b14a229545bc861f0aee06bc0a2858308f22504129826f088911e647691df02de11e44da51c783be2e2a66accd5119a234c6684cd599aa23646694dcd89d2032a550c6ad238d0fb655083ed0162603c62f9813170e1794463861f0c7205cc6e688d315922b1c65f814707ca0edc66f81db167a03acb968a0b03722fb42fe86090c1e068419e92850fbe065c12ad7ff1132095444a581387162e1ac07c1db01622a84c078c5f071637341db81df167a337c65f972d122a2fb262fc1df18bd603e5508b8783ae077c5c357f3a5d653526e6c1df1a2d2a860ed80b11542234446d97f31b9a53ce5a094f315a22b3c2f2858102e603ac0dc8a0b0342604a6e6c8d111b63732bf9c38b1b9b075c5c54aa1afe602c46e6980f03be071c5508b2516422d04557c91507122c8a550caa1188a313463189151d792a86c0885e502e6494cb9680eb141610240dc81a1302a605cc0c819715422d9c5568aaf250960662c09412b02f16045678ad1302560562c08ab5156e604e9429413032d60461ea83e519693736bf9981107ca0edcc078dccb0235fcc1c497f3076e603c7a480b103be071c6228c4918c6051c40b8413187a204c4b9897513de1b1440a88ab18b21ce4077961d2b36315c2c48c52b01f0e2cbf9431390ae206418993e8afe7602cbf983d503ae077c5bb57f3945a602c05881d72fe66036b9694d4afe7077c5bb8b8b16ea102cbf98968b0175354c01d2eb145932ce07e961887db32cc1c48cb301620fb4c01980983b6077c59f53a3834a108c9d1580581fa5bdac01c1db03be2d041c58b2103ba2c8a659c3ed29a92d9e39b881287db60145b380b11a3660241f681df19c20e241c58cd11617245466043edb01202c468d980516ce077c1f6980b0336103c1f8838930062c2c1c58cb29617103c4258dbb144628ac93b897b073e204c1c58b0ab0170e2c65a81dd07123312c04c0b13012077c68c58098162346cc028b6703be338c68b819b109a0e2c6618c9305d6349c1c48cd2b00b2d9c0588d1b03ae077c5bc8b89170e2e2c5bb840f07e22dccc029807870e2dd2c02c40f03be075c6dd97f3afe628aab6fc6850da9523621496de96cf02c45b3838929194bbe48680d49237023c42092ee87e323341f6861f0fd6246c1f858019082130aa46cb67038e077ca4683b71a415236a4683b73001600e1c58cbeb00331240ee838b188952361db8c6296cf071c0ef81d725d62d9a68dd48d1a3623644668d16a7870fec9e157ff8c5617cc1ff8898affb275406083fea8eb1ca4a3a57fb8d16130abfcc42f2fee4f6400f9778afef10bc2cd80fd0b9a06fabfad2410e2a49b2bf8c42f05ad5fb62fc86f4ad67230c46085cd2d655e1e21782d4a97b109c0d283cca7ff05f4a874d379f06110c7af40b1816234dc54dc38b153322ccb214a978cca160432a880f002a008cbf686650b02195440787df2f0e07dc0f980150046007430f87cf297a46941e797ef018e4ffc04989d7152e2a6481d8a9aafdf04940cb4a9383be071c54957ed8e3e1c8406654bd802a008ca5e8dc491d70e2400f85e511c2206c31b86d3107623ac95a857d25460c6ab50c4e909ee18429b4ccb705494a8e00d817126d1469690982a4a077051c19e4d379a6e02c27c0c1d7171134de7338a2c8ec71d9400f8d36892b47d49a140b183be125405887631e924c3421797f1253a100c1c481db2d424f645928b230636286a64dc2ef05d62c4a24ac1df092a02c493e8c5f838e317a4adc3e5130d169630481b8867b0bfc8d2833d12b6169c2d28c9a9d7b0e246244763871602c224ac0b12fde3af40ef81c724fa0e2c45993430eca007cb8d82b70eba1d8c1c48a670bca206c5498c4d1892311462c814705fe3e04bf69339108e40ec6298d39092a4a8c62b503b8bca023c368968f27d219a27c0cf6d1d3642ea75ec0b124fa237475e83ed1a413af60ef97ef01620e2446e927d1a42071c4638c491d7a31340cd884d0716349c6224ebd838e49f446e8d210bca206c31b9645104a1d941c58c45028e1fac41c8841187a3af4179929b080e07f47c091591ff93af66fc90ef1b325b3475e824120755fbe17580b124fa077c0e38c3c8163535451680b103be075c98697ee8be71cac95140b183be28b40eb8b87016217cc9868b88ac3703b4b0d57f392f6204c5b645f396ee0f540cd881b0c3e15dc217859b1702) (ReplayFast.packedGroup 6 0x77c0eb8a5301462e14a6a8a2d04aa5cb45ba814b171248c498983511bad052e0ef81d7145a09547338b8b2fe62ddc42783d503365354b9687e116ea028c5c28625119a36ec48f895b122a288c3a0927712860e841cf8a5b060619d43f78a07141a47dc47a81af027a052cb92800316fe0fcca61425581460952131c13d035d09560e381df03b6075c456858b0712077c0e3838b04aa31141f28f4918be31241318c63078a234440b8915189a30f4409897312ea27bc3a08dbb135222ac40a8d210be21ce462c87ff2462515c31480ef2b36587409e815726d6315c1ec83ef07f64a6a131c1df038e0e2c12a8c451892317c47b8c6118ca30f4175826314ae3132131c1df038e09541c588f718c222cc40d8637152a2a4c7a48c5f0af21794b228425104a1d74b66827f04c6173c18395ef27d6146c04792f8860f077c0e38c3d18c231141f28c5f2536101c10a86fd03fa3fe43998a130e5d098e0b8817527d600ac4c882632c22101a13fc76518b22a54b9087390bca055c19f859f18ae1144232979d140509561c4825502e618e41c585790bca077c183944314164bacc0887e104fe22a45f68aad198a31c4468884f05d611148808973034227bc01588a72ed22044ac48cca84ff077c12a838b060e4bac3f0817328862aacc088a0b114209fc5648cbf158e337c96782ff122a25ac54b88c7220203ac4b287ff2462183c0d0836703225ffc015821f27fe4db213fc1df302205cc505827f220203ac30681a1067509fe468827f122a31ba19dc8d1102e2ad46398ab70056204c4b989ef102a22ac66c87392ab50c1e0ef81db16462cf459088d1122a0edc5924255871205cc31c838b0af217940ef81db060e330c6698d1715a22b3c5a08c9307ca4dc4a218a0b05d610249758ce31556440417f85fd0c1e06849428197027a2a5c3ff833b118e095219dc44512e625d44b0895d06ce0cec10f82391d2a21047654a9791ca346c2019106860f0e2c94e830724fa2a5a555c38b0bca0c74b3e968f1d3619440478aa9ac625a3254bc1df03b62c8c59e8b21164a60244d78c9b14af066c4268d268b17343462e8afb0b16322c666927d1a2209fc9758cda915b077c0eb8a2d29aa2e14b968a2d170e077c0eb8b75115a2e2c5b68a5704ff104c468827e94af5fcc5bb48ad83ae077c51694d5115a0e32183d2a1060d22b652b8a5301d610bcbfc81bd001e00442fe88ac939b434ca7791650ef645a247bd457089648c43ff86290bba15e431b881b253e4d1442888dd2cc2374c42388990dc623dc4e693e90cd257f40c691c91a7127361d18e9a935f2cfc46b8b3c9357206440e85dd105a1b3436986692a02470c4d549ad803e158428e49ab8dea59442fc91fb1ddd2696294850a932f10c462391288b07160c67a88cd1a1d25f621180fd19f6147a4afd7ad14a222524adc1d7122a2dca4a4cb0b19c1247e31289cc915b1774403928c87e30bbcade430787e20c1a3cbc8db11b22d0a3b1d1e70ec5187e0a8815701ed162e1c48b848b0733d4688430791ba214440d86390af2177431487ff2462515c8eb8899108e47441a891c902e60c1a26fc51f003d11e637d8796860f22cc183838c88d307d40fb82ce87e348c43ff862b11ba21442f992d711310fb62b2964687c34834397433f88d25c84b6a427f87aa2d9a058c01f27d5028e54b895b08f2028c1f680b1038e0e2413f8431188e077c6228c4d1892051c48a82ff1e92110c17b90b11d363d8213fc38929320fc430f8d2111c6077c5498f49188a2a540a383e504fe1f7c417883b09be0cfc4af89ad0b16174c629808f0ad20bdc1f044df87ca3d240fd81fd25361c841fd82f90b064ed40c8979484ff312440b83e5078a215c47193c3255a25f462b82dd03fa09fc62986d325da1724554427f828e187c2c48453134a26ac4d789ef1292265c48f827f07de1bdc2f785f109be22b4293873905ee4a62554c08f0ad25c721f8c38903be31141e283f0952f0e2c23c496d8a7a4b024adc1c70162028c0ef8c628fcf207440c954a88f3028c51643c58826105462440a387da02c405183c503b611e23f0c413081e331223cc38b08f20edc3f0838903be187c5918b2130222c940a392cf03361f9a48ed501089e4e3c00f47e1876e0e2c0b98a0b11c6179431c80eb05ee56840dc8ea10bfa182430797fd2cbe1f841ff8e9d11321c6427287f3105e32a46e2950105a51f861c488e302e6179431c8721112a1ff43f9882f107632a454b96668c375becbe844798716077ca7943c581460fb405884790c36077c0ed895b0c3e1f8468c8ce11982066c427840f028e0e2466883c50fcf25b448e81ae8fc3256c0b985e50b021f843f3840f07e22aac5548b2116e34b2c07596ab03725fa40cb47e7964a32d4b9681dd19891f8630f8cc319c62d040a387eb2e5a0cf466946ad8c12070230dc38b014511e61db80a2828b44dc7fa823b208d028e1f680b1014611e40ef81d711c616045bb83d50fc2051430d880102c22dcc0a394d50fce1b4c5b686ad0e420be4ae047e7a9aa16040b08b7f16fa4d942298f7b1f1e0ffc22182f91ec5186e40f8b7f16ee0f540cd861f25da2df41c38b73028e16244d7891f035d05160eb8b7707aa187c5ba87e7071a075c0a287e129aa2dd440b8a5314ae18cc47196ef16e22db416e82f70c36))) (q (ReplayFast.packedGroup 6 0x30a456284d39702048c2698bb70e061ed456747039702134c17c8bc5024e44fc60981e9229a1c0c26d8c2b226a215c44d80471d2618a491644d39702049c89f81230232304c7128e29185214fc2968c0718364c542fc860b0c1a134c622829d001622f42614c45a29a226c4314b8b8a0e30725c3c7310dd23eda5c0cb8721962bf45c08b8721962bf476c81051e56029406380451ffe090c5db4b81a80a2e025c4c10f21952e1e06582f51852304c57e80cb0a8e44fc2b98b870976451c14e8c29176e4534431876b112e20048a8921305665edc7ff4b87853a2edc8a68863112e0a5441d97bc970b2bac5a48071175d2dfe41a85ce932f20d4b6649559a3a4542350d0510db257ca02bc6a100ae08a2478c5d311e124861f88c9b1679103621787572d6507a62068b7f01d62fec5bf840d1e56265c17b90cb2e5a2fac0b78c2d12d2289c4ce8a2512ca288c93b8817109e2dcc0808c130ed22edc16e8bc503d22d6c1c6816b2dde0db46159465047a08dc3108955228e3b647ff87df287e1b4c4228355226a167c6038453184507a60808a81150a06c40c291011d4259ec0f48199180e306c49083a11c5e4d225bfcafd16fe432c5c2810f257d2e165bf90cb15fa2e060848f2a96ff032c17a899696fb0e24a6a4b79a43648125bbc239124d2dd601d957696e753ac600841317c12dc613482fa96db08f45754b2585d62baa591d699228d265e206899717f630a4b968beb081644a42178c2d16432d9c5db49979852265c5fd840d176e5fdc07e8c2d29ba103c5b38bea9617516c675853f19ed2abe29f8b32932f15bc89f9505155d10365cf840d273a265c54c838b2b992aae086811315552b3e6b397bc95872b8c0398b7c881b10345164ab985664142103c2070c2110365618bfb173e103455c4ac3958630a49a2929f056e2b1686582eb176d2b0e5cf8a2d1586218c8a685e52fb52b0e5169599157344a455bc38908612ad640d96952fb12abe599856f19ee14ec89f4aad8c4221d2555d2bf1e55218e61595bf18251bc63788862815f02bc2724a97aefa3cdc135976a952b09a41ec889d2ce23c5a549c23d1f69296e2ad84cf2bc24a1a52bc135282528fe12d82d5294a0b3a50ec7ff02c1284e11b8ffe941b048c0cb4a07829e0c3c97f48bb834a22ea4c2c0371309280ea2195da9357008ca0c49a58af25614a9185ce9323104c40a4975a6b204aa4b5d6e30a05229629588a4869f0d3c10a4963808e559a4afc69d0e850f9642783e492bb14749f9495b835e4b2a430c8612b891f561fc87d4929317b44c3491f8cda52ea2a8c0330aa111663388458923b0484b4949198eea52e247ac5c1157122b6120967891532a4ca9441af889a06ba453c85d29790a361468d9690bf00c48cc485990be5baa414c81927d11f8608b93408ebf0a5cb9a474f806654c23a0c0472ea51a969a287490e9e1d5400f88808c4b579cab1461f88d21d7a20bc417195d17c632686a4869f0d3c9f345a9806a59622c5c2412e95125e0c9976087e7238495a43ef8b8e493a1f2c4192a050f5604f9756878b19cca37439f943a225a1a8c06d2e250cfe0fb970a86771a6498d4307a386372cae3427f844e4efa131c5072be5020639d80811ced09560bb84292fa5093697f81c683bf18d4414941083b7132c4d241c782e6282c6cf41af8ca6198c48e419bacee1eec9c0416f885e1d5c07596b282d3113422797c88297216493940a384aa071c0ef80a3029606bc62e81c703be05bc626838b188a2a646318f4905ee3af4207884f03360f941b0950312c60bfc218844302d242c4a218aaa82df077c0e38a93152a075c630816f1d79075e3ff92310c52238c91e88572f5a22520b7c1df038e2a4c1c58c4507ca2a64631841306c23d2417b81db0c4a23346dd891f144628945138a2b132a250c96e8965133a25ec52d84450dee30f416e929b04b205bc3ac951501de0b4ca63944a82df2a543ef81d7102e179462c816f02a2069c97c813b0b3e58c4036808f05fa114462b8c5306d6169c24b416f98b22a541c587df03ae510c12c836105ee31142f293eb1d42314c126821f06ce59a417e832f02de098c1c785f50c02180c77283cd08a2485c06082c91a8e35e462b8d9504ae267a131cc59152a510c9f582f71d42314c126847704b215e42f295951952020c4d5812b1066030429387c72b56315a126c25905ee0b4c06087392692315a0ebc17102ea54b20d7c1df03b6075c1c581df03b60edc12681af16422c9455781db03be06bc51f8a3d049a231c46698090ffe48c4314923d0c3e257a0d7c1db03be0934319838b076e604473381730bca5cb4a2182f701d644043f08ea12b4217f40cc860d0c1e555c13f826319aa2ab46628cd119965f2c4278625199257c4265813d035e24644f789b90b52229a131c3b7071605cca2180eb05ee3a8488085fd0c1e09fc201972d1556076c0ef824d3022098c4a48ce11982110c969427f8ffe515c471936284c744040cc85fd07160edcc0885e50c4a36ec48f8a230fbe1d041318eee849b0e2c1db98111cce05cc2f28acf16822b446618ce326e24b2cb9682f701d65f2c0cd84090a4e15a42b096ab19a634046798d09032e0bfc3118477027a06bc48c896112ce26641b3839b241e087c126960283af17945628ac315f60e2c0b98b708297) (q (ReplayFast.packedGroup 6 0x12244a7894b120247dc03d8003298532d68a690cb227e1e240f487cb182a14ac0778c1c9893040408d8f2b00a240dc04f8945121a075406a409b818e026c0528f2b020a014481b8945121a03540d894a8963f3b64865914d03d23ffc018824304f22af44958903163e040465a8101189212249bd4cb582363cac02881e500ed2c7e76c914d21963ffc13c8243157a24b44e0892b1206496c01880cb054a02a40638047226a1d3c89f8b1f22a232d48a387832d323fb4bae905105963caa65ac7a72e6615cc79584892eb92c7e76c827904862af4492894d1246486c3b895e918ae414415e8f2a93e719cc89f8f2b0032389471491510a421dd428391b113ea27cc4f092030c8a32d411d81fd01265b2c82885e3031e56540858385163d32d634c86bf09123cea657d0cb21223edca3c4ca785224244134803b1c4a38a4a1f9135194e45443ce848f095212f441a8cb4994f00ec7128e290efa329c24484a9097a32bc11b90512d8a32d6b9f85ce995f4eac96289250a8a523a653c03b194a08dc049805d20a132969d5892323ee1914a848f2a8dc33ffc865803b0dee149c0928ca1228e09146539565019242447db809b194a45443d093370ae61ccc74984890dc1329e0928ca1228e091429386f704d20a448488ca522a21e849e485731e561224257809f0dc344d49d59541258a248c3098a2123ee271412989950dc2138a652cca1228e19cc1228ca5091212bca42913513be24949d54ca59942451c3bb82450ada5cec28291352362570c9d54ca18f66328264fc0330ce25d749e69484966b1a0489f8c730e624cdc373915126b61df459a4c9b9ffe19cc76c80512196090c01891352d325d74a7188fd120a3edc90d89c1035a5214645d051057e4542640cfff21961a043d987410e624cdc89a86e922a219fc8488fb7299251b2639c489048600c43b4879d22a2249c148909128ce0bc40049470988b19cc1218031125624b448189c12eba52147958c4522a12e1e7ff86731db2432c12180310ae61e848a8886f226a5a64a4289dd13be278c90d89251206082cbae8fb71e560af4af49050899b3ffc86586810f6613341348b86899b1d0489a867f0f6615cc2448527048600c437b946b2a824b14491892b0c26288490d91f712062714bae89951e56138c62284cd22a25224af4909118bf0af48284b81824600ec7128e2918be451c11d90512e7e354402e819501265654253837f86fe173a269c03b024655c484882730cf21b7462f914709a6122425791351702082c8a8892d138227b2269cc5f228e00ec09195712122134c3d791510d3254240498f2b00ba352c8284c5f8f8212ec2694b0d88ae00dc7c146a18076389471481252b7642443509147047e414402e89e9ae7e024c25384b92e991a8636e8125097631c42b9856d2a1201743b487a70a0a3cac8289151206e59ac4af46418c8244fc35087cf2e5d1a8689f914d287e44d4b9784db0f962c3429c875919011906865803b229a0494add9091137e1a8424484bb18be451c7958783013e042432046a1824a45342b9856d0a0a27a479586a10eb21f1a350c76918e21e9c02e86a122a131c601d812523b531be26d92c4891f123c631c54519d131868ff8acf226a00cca30874e966b32942958ca695b32b6459a4c5fa29a451c33690cb0f060114052811b01920a2484886dd18ba414416591510f8e521434c856f13ba1414ba24c5d8d361afc4e096b898af04141784c49a19644fc567811326f52dfe7ff8ed91c4a38a4bde82390f8241442b785730d52211447a847b16fd27b63b594828e073ffc76c8e290a4e27b489a80470e065ef411c96bb09621284828950d0d5223d441a85188e07011c33c8ed900622af4495892d120623e44e0870318ae1a148a384930f0222b435f90510d32312262bced9265e122403d805100a63cac626c2b120a11c0e08085450a9e55c4381870893db3ffc33c8ed9091a136c3a792c524b608e44f690512d8e312615991508c830bc44a7894b13c247dc12986410c861afa622c7a127912e0648e82b31e564144596c23b164f5c5c491820a958b047c0494a378916115a4f4c03f197124ce35189328e071b7484846cf882a44a2247c48f0a862cb2269c1290ae5123e59a8549164d07a60f48b81150a304c54084d321961c0c24789e9010a022c08b8bb724ae28dc6b38fff048a08dc8a390510d9e1e744c694c6946f15a489f914d2b82136ca1f913493d3134c8658ed913d22edc6b382431ffd27a676c87031702123c2b4913f09a6432c60981e9229a57043e584db176e44d4121823d008e12c42508fff20a25a24a1d82c906860f0a247c70309a62a046098a85170207a4603848f024a045c01d913f2a561d4451b936b226a122c8a386810f3a470c4f4895d00be5e44148954b06325e4a51bd13f229a1f3c26d8ac4891f301c3818ed9159e44fc24787b3228e5a64437c68b265d123e76c84d321964534437848f178a26fc13c943b1ffd21be8a68c1317021c0c6038ed9159e44fc2b08c1b0996134c8a387c72d32124439c932f2d2e4d247499153133630ac437954e891f2e0405e8c070e062b3c89f8561183611dc08d8c1303d2388cb5d87a7226a114c2478c23270628dc97493f7185a28b45f58b9f26ce177c615966f2e512b3e249848d228e2b16b5d91348e07) (ReplayFast.packedGroup 6 0x451c12480d7ad32034e620960f13d902868a690cb014244fc3c480d3178e1f3c5c1809c81a7432c76c80a1227e044c8a68789013a026c060828915fe42443e580d31e56014481b809f2612251411e890d0eae414406a8b0305921b3a069ced921960b2c5b690508143453404e8ed92196026c26c84f5226a19dc0508b83228e1e0c124969901a63102050c09b09ea44d433b809d1db2432c26c828921221b7405091470f0624f462040a1813a026c06090cb1db202848a887a701ae2c9457f40d797123b62050c4f5226a00cc33b804503e61364b6489e713d6486c8fb91f32bd2115c62090510912451c3548687196e2e0c36a80bb05121564848801f206e3cac31e80632aba0b1c015830f0731027676c809b013a432c7ff82430062136427c84ff227e44d4089867f091a4b1422b8fb713122414bae807b1e56014c62f409da19645347ff82791db200c4121905d124a253404e913f0f12044c178409da29a3b6404e8fff219609e476c8243124d027604d84d9219645347ff867904f200c4121905d125a23e4b6491511256496c27a91351882451c22b8489270a240c15280c103ee1bbc1628f2b020a014403b8afd146a026c26c892d11f25b248a886a303d2149c7118e270c2628842b889c3138a141436280d7014202744dc86db0e164cac4338aef18da454a06bc923120e073c06b41e98ed21e9c38486d922a1026e0f4809b099a1b8614e8123019507a638190cb0dc244fc5558fff099a026c0f4940500763cac47f91470ce61e3c1228acf09122cd406580cd270e24ca59ac2690522424404f82f1129e252c4f091f72f821afa567d0cb227e451c3c784cd013607a4b9d91350916300c60495330eb21f3247fc4cd280a1b8489f8fff2196026c0f48acf11fe12a459a8b7f1d56026c34090cb1ffe1b8489f84cd280a07a456788ff166a12a45bf94590d461b8c25e808f010a38947148b810a8654925c0ca89150e19a4971952d23f220a409b85ce96ff3cac89f91510a461df45c54b35899a023c795809b03d21e7494891510a0e2c7e0f28b5691ff13340f4809b21961b8489f8681280a3cac01d8aab166a33b428288ff1b8a4cdcbc8895c91ff23fc865877d163d2cd626694051e5600ec86586e1227e2aac04d81e90ed21e748a88507163e3714bc8895d2a66303a58fc03b1ffe432c1348291212232bcb5e8237009e02548288af78712534a567cca701951b86266809b0dc207a2266c09b1ace2bdc89f8ed91ffe00c4266809b053a032c08081191e5601445678489163e451cbde84c300f6011c34588fd019a5d544e880a922a224648484b1f9e5644fc04d81e90f6a3aac8a891b70a0e303c2a18c1c959f026c2668af7227e3b640f48acf1806150c60487b52f7a2eba57bc4cd013627ce093829d019524468f7913491ff34e48a844cd899a1c0e6b3809a899b3b64266870311fe12247ff90cb03d224448a384c3008e27cc13492a71f6d27ce080824310be24ac4aac90326f5244647f913f21963ffc121809b03d21a0448882691f6e1ba4398960512672ec42958bb2922312240808fff048600c459a829121222444a35867d123b20ec8a949118202248c49591f712065d7403d8f2b0012014ca44895491ff122404d90cb1ffe090c018811b1e565d7447e88ff120a486c49289c11222451c339885f035a52146458fb69223432c7ff82430e82320489a826904151c0e76c8703227e432c7ff8243175e090c0f4853d17611c0e266809b02023b64437811b1e561c0c64d91468e070144437913521963ffc12187b3190215ac13482910a0a082c8488923013e537a266cfff21963b6404d81e9019609a43818489099a44fc5558af70a56150c57c8aff08f631ccbd444cd9ffe432c2669147188a217a381d0cb1db2026c0f48703227e2aac5678af48e073b642668b87228d1a8613482188c83079c57544d38f4e24ca04dd14d03d2026c26981270232048c89f8f2b1db2190414a93d5228e124c8f791350986136c60146419db23ffc381826904e6424405482ad019a454402385512269134e04d914d03d2032c142829521223ffc32094050076031c0e580ab09a644fc3508911228e08ec55c89f2922344fc0f4943f095244d428f84db181e14e457b46a195d615145d844d39702134a320c0cb052a3ffc142909104d23b643818031227e2dfc55e8923125647dc48186411e56014432291510f5e15cc244976c8c83032c13482951ffe2af449191f724360a14848891d22a25adc626409ba29a07a4865809b280a3cac3208101024a44fc3c486a11ffe50ec84889bf0dba40dc04f8945128e243447c81d527e2036c8a9852b0cea1c22350d13f219645343508245046e451c828943f00ba534c89a972d06ee136c89481b317311a868a690cb227e1e2435087cf17711a86a1f913509b62ec2320c09b280a00ec865914d03d2032c06380a901560a9432086a1227e2aac3c48af715fe14acad98af88137432c8a681e91db22c7ca1d80452122026c624913f0f1224448a387cf04922ee2488d14d219607a476c8b1f28764244022809b18921a1c630823d2d06414419283432b26441c7c1812f005e32d4795903712822444a784cb5859632d2630d14d219607a476c8b1f287642444df80450136312489f878902024c247958cb5059641440298c6105e2)))) (q (q (ReplayFast.packedGroup 6 0x451c8a991ef0cd61a6489a8449067745641a1833b1f05035e114826922a2453436c80570136136476c849b01ae42440f7804527aa451c336869923de44d4b4c803326f255cc10a915306861f4c88340d79db2453402b809b09b20a9c8288551228e19b412091ef01ad15469ea805689373b64114826922a2453436c8057013613647ff86790936414411c8551228e1dac06b84f50d2244fc1318f2a8aa3454411c914d045209cc84886d900ae026c3678f2b0aa244d427a913f0ede098a2a8d14d04d21544919913e8d9f0aac02b4691808e08aa24dd14d0452126c7ff40d79db2035c89a449b84e602748484229a2a2453402b809b09b208a48a3891f13ce27ac8fb91f309361b3c76c86912122191479582950fc11a46ad182810d221a4c8a9913523e245647c146cf8936454404d84d9123e27ac8f98c41226a015c29ac29523dd126e8a8809b09b2247c4f391f72436015c7ff849b2122191479582b120a208ecb5b449b8136136448f89eb23d23ffc42f8ed913ce486c02b809d20a208ec63a8f2b050a1f82114c05727aa08a219dd10723e21f4c9c64229a29a454402b809b04523b647ff867909b2389471481232d86424419d8f2b0c8a251c47c96c12d8e44fc1e2c4bb18e2025c41a9702867719e402c950918e2122425a913f226a5b1c01c889308ad08a67ff867922a2015c04d833b21220f14828805304721a747f08228878b00c433c84d905623cac3228941128e47a48f988f9041e5b1ca7f913f09ea44d49c287eb12390cee02b8285013a2ddc828409d854e015e04e8d6700ad00064ee89df24362604114800108ad027604e833b227e015c865809b1ffe126c8a3878f0a6a3edc15f82c509fe4144795913509160f1229acfff2196126c8a38245067644fc02b809b09b214d224dcfff00ae0274371833b0136389471486810d461e7424d82691f6e52fc16284ef0a023ba40fb83bb10ae4c5c44c851f089a220224dc09b00ae0274865849b20a208dc26c84ff226a4b142448d3889371e7435186810dc607d469c82cb237607a204ec33b227e015c04e809b0a3a126c134942104d2454486584d91c4a38a47ff8fb709fe44d401c867f0d3e451c122848b08ae583ca42469f8a0213bc77483bb099a1f8416b44cd8d0207dc02e94c7057a133224dc0571ace126a31ec2a129d1126e19d913f00ae432c04d84d91ffe126c8a382450a6b13fcb6b913489373ffc19d913f219645443be849b1e56043429a910520a114d67ff849b00ae1a0404e94c70802027402e81f50676147402b84cd80763ba492b898c8937432c8a88057013a026c26c849b20a208dc27f84cd226a4244962848919491336148892689370cec28e8057013a026c7128e29298e1aa40fa868100760294a84817b095212f44b785cf0e1e208cb12433b839e015e456913f229a1a7c8a3866d21961e0c02b809b09b20cec24d9051047e1a6c2668269137e0b1479581ad1272270435f848b1221133636786db1e560b14848449ba29a432c1658f2b057e42444df863c86771a7c45687cf227e432c8a691470f0602748a886d9067609a44df849b20a208fc13187e11e55126e8a8913f01360af424d433ba29a454436c88ad0a3a1a7c3e7913f2196451c3c1809d00ae00fc0f9809b09b2133448f80a5022e01644f388f9005627444a8870b20a208fc4af833b0a6a0bc2385c05922a200fc26c8e251c52024cabb84892c16178c0b8870b01fe565489a8a07242d22b634f8057013a026c8a6914709b213d4456893d024a19b4865878309b223fc828823f0d361b6c8488289124d23fe01f8e251c520174a528093012205dc25384b906fd22b689a914d228e432c8a887c7115a414447f893d84d238d44df48ff847e1a643368783123e48244f548ad824a00fc8a690cb00ba024c04884890e16219e13489f08e1719b448f89eb23e60644586470380b22b1234fc09d00ae53a41348687229a432c04d84d901820a2484886dd0d3e134c89f878927e2564cb6091531de23e0c33a94550e1244d44f591f31975134e25d84d28d3f432c02b809d29d20a2404d80c1229a45443b88703227e1f2c34f4703813a358c63846db8dba4e6cb5c469f822a2bfa2e9c4890125015e8a690cb00ae44fc3c4809b1ffe09e433c84d90ba6414411b869f22a21b3c79582c521221b7438489e713d647dc8f494c300064172367c789021a1fb4178922528c51a7e11b82790cf25b1c4f389eb243647a4a3d800120b9174e8a690cb00ae44fc3c48fff04f219e404d84d90ba60b2c15f8f2b212218f636e91dd206d174e8a690cb00ae44fc3c48fff04f21f2c26682bd054a2f1a266d151227e026c24dcf2b06cb58645c5430f832250c202bd14d21963ffc13c8679013a026c26c84f5226a00e402b91470f06091482e892d11f22704a3186bc80af3ffc01c914d219609e433c86b70142414411b905d258a4dcc491892d0ba6486c47c96c922a2015c152892680af149c0368e231c4e0b1479580552cda015c112869f0936262c4d88365058644a2050c05d18e1027604e8d67014107a61649316839f13e404d40a1a29a027476c90cb014209a44df81e9227e073c15f90511706451c0f18adf1159073e8a891ef039d07a676c809b09b213d489a81cf22a20afc82895af1706451a0e7d1350cee3b6404d84d91706) (q (ReplayFast.packedGroup 6 0x3b4a04dcbc3048608dc74b40578072015c41190c5218e3ac43b6809b04d202b410487cb2182116c0f5420984d238d442d40ad80764a9c42d409b9046431401c90c70eda3f3c33c86d900ae3ac4336851d0f96430404d84d90e1227ac8f4820b20ba082485f8035064a13b427e8f5f03d600ec862876d1bba377c42d81f700b20b0405690bd0c22228c4598c3081374314863876d1f9e026c861943f217e136c642409ba18a431c3b686790d320cec85f809b13be0a3c4f690c909125a5a04dd0c5218e1db433c892513a6417404d803524ba3d7a336c03900ae208c758803b218a431c3b686d91f9e216c0548125018e19e426c84f50e12310c85f445b84d21f821b2c11522710cee2458c6e845300ec09280c6840324944a6810905e102760848b1480af015c3e5809d21824314863876f01ad07ae1b28f1881af00e4069c63b1851027601c80570f961b3c5dc405780ae136427a88231f9e431486390bf0cf20274861849101a50276411803900ae431c26c8fcf218a1b643b680d704023c6427a90bf089219e401881eb013a40d434e8c75296224c419289d3130226ec382845b0fa21f94432858118d2432204ec0571046431486380390eda027401c885b00ae13a441184d91f9e431486386d90eda035c13482bb0d52080411484f5217e02a4bbd93211ebe0cec495925b23e2432434186db284623044518bbc867757d4b5f8325065a4324857837128b908a622697c8840343143b686d910b60af4100903481af19e4a348abc813b159c5dc40578072216c02b8229154a035c8d1833b21823f3c86290c72186124c018867913da277c4f1898112061d3c85f80472aca04049e7807b013a014415e8f188677468c3e9833b1ff23fdc7fa86d90cda1a64249948513ba486c4e895e9013a0af478285070e850cee01882792272450408984930ce652149e789e3013a240cbae82bd0675035e42d80a908863f3c86290c7218600c433c80cb02363c6402880d70e16278a06bc69913da4944244849101ae4322456c48908dd224e2488c9e845300e402b826910463f3c86290c721865a8c33c8b45157a21a449690c9138227b4244849101af5a5c85f40578072216c05480570f96224c06b822921824314863876f115923feb5d912e81af09a447f90c11f9e4314863876f01ad23fe02986cf11fe452489d8ffb022600c455e892b24b6240c3a7807b22621224b5d48ffabd224c490d892512960bc40898ff5157a44e2449c03900ae1f2c42d80a9045243047e790c5218e40d43b7889304d222b60668c15008e136c85f48938062430455e892b24b6240c3a790bf2d76122415e8f1900a2041c03d43bd82260414791422980721b3c02b87cb1771015e01c885b0152015c02988231f9e431c01883bd0451208e22180388fa7452413c8ffa845308a478c8c75126e1c2e48180cb03fe0404a9c8f5e84031a7416094930402508a36dc1f7238659c21dec74104d2110c7e790c5218e00c41de86790eda24b447c883b0135015e01c80570db64314863876d17711b6e01c86cf00ae2ee204ec09d1f4d1b3e3c3877b2291015e01c885b00ae2a943678fcf1f4e0aec21d94228d9f00e402b8aa510b6027415d843d28450cee78c82791e4d08a608d80ca813b40d413c904a80af1da401c826900ae027481a8fa720963c3455e81cf993a315a04ec2690ed21d0401c885b057602747e7843b1fe10276018809d077a24944a68c57218a431c06bcb4510d220ec864409d9e3210ec790409ba18a431c86486d910d21c1a02bc85b057a110c81a40398072359c04e805700721e8c7128e291ffe026c06b8ed90566414411d91470d025c5469c84bd106a173c09fc03b02465cfa06bcfff04722ae204dc039013a015c04d80d71db2073c84882b320a23ffc14e8123027e3caca6d91470d3608a4b3991d8827f0a743f040d79ffe00e404d80d720a204fc19d913e8aa3122436a433b80a600c426c84ff226a19fc246845713122414088807a839f02741568056827f073c01cc09d00ae026c8a68039228e04b633684d9055a42440f786dd025a3ffc02282952ae608548f79153226a112415990510d360cea096c2b320a208ec15990510d360ab484882730dba352c15c8f2a8073027402b809b01ae414435187a9229a13649ea8fff055a424436e82730aa208e476c82b91e56015404f83b9128204fc01c812c878b5b041e24551a7aa3ffc156909104e61a8c3d482b91e565c5c4918abd04163b6409fd135096a5b7a06bc09d0566015a04ec0d71ace035c8a8809b1ffe04fc8a3809d20a213e427f8229227e44d492d87750916278c7f642298ce6136427c84ff227e44d401c8a36813b454409f91471ffe19cc06b80570136136404e909109f213fc89f91350072122c22b897f13a224641588f2a827f3ffc11480d722a2015c04d84d90f6a154482884f909fe44fc89a813f0d2319fc01c823900a61234b3a947a8aa31a043da915109b2389471482b10d5249547958489054e424404f84f909fe44fc89a8507007219fc22b897f120e126c76c9715298e35440bb896e8937014408380d8827f5bc476c412da3e647a40f584490cfe4e14476820f0b0204b409f83252de63e0a114c0d7053a015a06bd15100ae026c26c914d0db208a413480d72d8642440f782731ffe4f54ab994cb29ce) (ReplayFast.packedGroup 6 0x8a611494ec82cf059c4b549b993724302114c22902063c62624c85127a531165e38c4383ce2302614c4890ae52f1e0518afe825b04b402bc0a300ad2f0e04a8bb980b628525c5c03f2abd263e41a88452e7e263c3a140c584d203125c4ccdd047e08f47694b87aa364a125c0c5fd25012dfe04d89bb1f9d22fe40d9343056e22fa569c0a316b923260e08a2c8f0b340c4698cfc8e17028c38546eb81462edc46d8bb8825b00e43758285055a04b417d812702460aa44ea87852ae6225c5a246eb80721bac0918127025a232414a878510d2225c41d8ad3158b028c5dc47858f0a230c56248c98dd6048c093812d154a275446481f3008a55cc10a88971a362deebfc8acb871628b2464c7850eba230e31d88c1814630a2375c6eb0071035e46480d68dd71bac14a812d118200ec46180a5056a0ae4a8494052aee0164b0580ff15962d165948d1a95973a7495748c3825a1bac14a88c10076230c68d8ac72ff23d22563cacb158d276e2178f48918704b4375829511823a7409f9730918327544c688c1106a20ec15a82b9112e230c68d49d596da249c434cb4510d1249e9a282b7253d23064c688351076225c68d8f49085e22fc45cc60f03791bae09682fa8d571bac35588b90ecd04b601c812d055a07dc4608119024e56843e2892716762d8a493d79f0f89230609682850152032c1568927055223045b1492793aa276cb38412d80720bdc09682950f5f0114ab9822b0b17225c5b1840d1e9104b62c587a90f5e2dec8a6905121223ffc8a3913f0dba1a6c139823b025a0cec4938d4b226a0be4a038f2a96f70bdc2c587af05ea1d4c3ab8759019626ac00f8b6312d75f344ea862b0ca23a4c305896a96ef0e2ca6a4b6d814626c22c5c58b0073028c01c458b85ea0bdc4d580cb154a162c3e0851d0d8e1b3459d97cd16c7028c3e9458b81961da43e2856309ea208c2c5803b2ee52326464970719252d1646b88db19212cd668d8b2585660abc594476d964a45043b69142964b1dcc3bf914895cf048c01d95428f0b2b143c28ae6958b2b147684acb91ae236c5654b0d8a9a339a573cff9209608e476a4ad395a644e43bf913695a71e143c59140958f2b4c46c8ac695cb2b9489d876d22712b963bc878522912b8e5948996958b3fd411c90468d9f3fec139908c8b172b443678ac50b16124476a4ac596c62b147404823904644ba56fcadf225a124c7674adf891612347694ad59e4a08ec7824ad1940e4502567d1371fea091c7684acd8246025a4cbc99711b223346494ac99d023b54562c2731d4d2b0e098818d02c51d763ae91389573040c08580049557420c7f88273224929762f2838c931b26345bd4a3788560abc9f682348d9f1b3c8254a079fee09cc844498d931a08ec1208e808b1745248a08ff91daa412c339858a93a7312c4e988cd19e527ae78282731e2524f64f5893d00ea312c59549eb80e601bc6258ac2932f32444698c98931b3fdc76982392091262e2bc93a88adb1494223856c9303114c2c148c1a70659c4460485ba08e3a5c0838f0c90473fcc13990848ebb421c1398ff48d9f3e9c139903280af208c8628039132e27ac4c6805721861dfc54486cf2672225a367c0391046431402b90c30efe27ac385405793d600e402b898b00ae26344f58823218a00e4385878521821b3c3b2885b0eba26043688570931b27ac41190c50072281c4f58057007228dc4c5c8971002262c4c64a3793d6346c01c4a07a1861dfc61489ed91a630c24f5c039132e015c3a987590eae1d3400f97b90fa527a60f28b5e93a7312c67849bb84723ac2476c12f11d926e60838f1893632edc4698bbc931b263444b499783e607dc42d498b912e1fcc9c986a303ee1bbc559898a931b216c8d28cb0931707dc37797b88ebb1d743b28a6710b6260405486d104ce03042b549818eca007c0fb82c3154d1c2e3858c2e92df006400880949147526c451495f92be08dc11f8ff692bf3e9c122904892a31e5c59e494da26e411c89586712e7924f65738ae511962b8a495c6392e55247e52e8ad1119a2b3248ed4a11c150ef61de8ed1021a39923f2c3c10fb60c8a02bc7e51046431401c90c70eda015c617870b0071015e02b88971002484a488c8d311b230c49a28c2e91472b544698ac8868f00fc1a34869991e236464a47e58072015c41190c50f961f1c367c741217e1a1cac98f5f006e19dc0228cb72cde0d0c86486cf215d1f8657e970d1601018607f8061245d105e0b6841681af325406b8c8e885710acab547d3af7623644698c328fa31f4468088cd19fd1f4646c88d31a091d3e11e95a68e87024c04b85e52e051c2e46c8c288e1308fc74b4705849208f4824406180c203fa367c58510d248d233cc5b7108d01c60388c7c8cdb388470685851ac90a3e8fb96b68453043ca1640d79196325a069c6a9108a265a02bc03900ae208c86290c70eda19b406980d7045240d4a1390c3051e1f2c8608aff1852152c29c8c092c163072147cddd1bbe0f1206bc66d1046431401c90c70eda04943e580d7218108a601c8823051e216a069c823218a00e4863876d04521f2c06990c0845319b401c885b015208a2336c8231d6200e4411885b1f9e015c11c9035051f0aec85e843d0071082613c914083d7017401d812513d102b60568e8104923fda056c2450486))) (q (ReplayFast.packedGroup 6 0x2db42c5c1231319137e0a2805701921b8c34086a31a721d9cb1b829d2ea90d3e01f821a850f07cc97188290686085a0a2c1450433359c02b419b889a113c26f414580ae03243ce87a30b1503260a280c916520b040cd8145268622ccbf88aca833703240a282a91651051610c81450336032468d805716da1af4382828b007e0d3a0a2c19b1a361cc40648057050e066c10c839f0cf205145b6467983ee0aac0b4943d0ebe19e23c2c9ad11811cc60648057050e066c17d46c39356592c4688b408337015c6b3805703361c7c5b1430b80260c6a0cdc21906161af40cd89968617066c10c830b132d066e10c819b0b171af45b6455d9632234c589419b80ae032410c819a86170324155858b0d85066e0fb931305561eec3908769061638b417b898d0336157442d8ed100a62532185c12313e10866064805706161cc43c292470c56491c14586810dd250e410c92bd15811e1602b87b30a3a0a2c34086e903ee1b1c8fc9439043219a4636801110b21392398c05706160324a1e87b30a3a1ba4340828b0e6a0a2c34086e903ee50e410c801109ca1b1c18986688617015c1858291019115d62fc860b0ae91a7e3c2854511810c2e18587c500ae1a0406486e90e6226bc32d86cb16da281c4fa94b703ee3ba4054869f25d615fc3f84a39876e3d22503c30b2de21f12185c7c500ae03245b68291140e015c3da94b70dd21a043d9851d0d8e0c2c34f8734940f015c38f87212f1d27d604b8f3b031e1394a7d8f4893e71c7c39092a693e302a493a48a38cc6228a4d7cd1b0dd207dc398839f114646b23e2c7c501362db23e2c0c900ae1ba43da82870d021f143974773935e1dca382cb890e0a40d24f0c1731e91032602b8d670191208e05188d111b630b23e2c8230f8926f606a890d1379208e05188d111b6208a4dcd2e310511dce8638773218526be3bd878d22851c165c487051d2d230e5528a4911861de43c890c6935b1e2c3bc91428cf31c4c39291ad23f219e435a49abac962cf2067d53f135617e430580ce873f1fcc1cf49ab8e621b9ca9f495f935646b4065495781462bf24a8c4f9156912f658a84bd1625151e9619240897b233c58c443d89f227ca064c0c9087a151c434443d887a032416980a500ae52dc04d86bd0d0200ec6b18c710a3a045ca849577097a25445638d1b2ba600ac0b893b10929254602b934512231af404d803b18e21db4487892113e21e44b2585450e561e12487c6bd013652dc6ee898e819310f416980c9121e26b408d87cd0a8e265c59d8aa311b22a7a487c43d01920b444878997085e244458981d11879244646c8c3f162d243e02b87af8e3e1c8406547978d8e5ddc98840c9887a0b4c04d811701911db686097e1208d1af64af9035284e430a064c43d0192026c16980570e46501204dcb7f013640d2064c43d05a62a9435e80a52a1200ec064856312ad1af65bf96f91f4d151e0519345136110f635e82b50eda2d143b686bd02320ad497e80a300ae0bec3958547087a15bc07e94a88a8f015c39585270a3a1e5c3d788c111a2151c68048ff91024c423d7c8db0a8a1e123b6c6bd056a015c3b487b50f760bd417b876d15c648ec0cd855d226e411c7fa86732e7a5d040298ed08abb1c7c3d78a9f19064c4c2a0852f18f2322423d971d0bc22c1c2ae47af91a6321a3b6c2f500ae1ed4ba0898c8d872b5478646bd8d7a275435e87af0d8605164c6876d025205143bc88c28d871ebc35e816900ae1a0417980a30f8a236c46886c31047249c61646c3958e1b0c68d47c59182028c48847af8d7a015c3d4c29d05f51e5e3d487270f2e26ba3d4c7a911ae236c4688b3f147a5fd45a047a992a22cf452097f52c951b0e397865709291af602b87690f6a1eec17b86c31e1a3ca47828f231e4a1a74339823b0146066c5db88d30a721d14a7286bc8d870bdc02b87bb0f6a1da42c5819b0d8641348a187a91ff51b0e3b487af0ed2141c3618c8927164a44641854118f11b0e28388d30a961d144fa89e111de1b0c63a9048833728e458988d911a62c5c0cd8b188f5f411c7fa91370f530154766458b80ae1ed43dd81450216263401d81450eda141c17b82f50c7628f42c58b368edb41348a1823b1ff5162e4ae938b0042032202bc057007102b60568fcf1d62091c86143bd871208d2096c3bd13723ac202bc12d00ad154eb968dbc82cf0e1caae412d825a0a9c2c5908b02ce04040918119024e3b5479391390c7631a4028809f22724524572850701b2243c4d189710aaa154c48c8489091a136447f914082cf04b4159816705ea1db4630816785f604b4159858b02ce04b43d791410196136455287c522925d442b1882321161b7c1578ae7155631cc76a4167819604b40fa86a905621f043d481691e4e31340b391391daa041c62f458b825a0acc625858b0edb1db40968ac9140d31f631d8ace9593049c46082af0c7610f621e9120940f1db462246d9acd624622c5c12d05620bd462587c5024e04b455280cb2ea213642b182af15ce162c50386cf10462aac56486d918e73104ae482508b1755cc2c54c6f801e482a625cc4b154a04b417a979f166931a6159812c98c304b415881690d5207d417a8b3527264b8cbdc97ed1135317e59d87e181461f82626c12315ce1b4c17d4c4b825a4f5421e82af155525ae054828923d9) (q (ReplayFast.packedGroup 6 0x250c26e429791d239c41968ec282970dec1bc40cf8c66205c9918dba8193014412b40398072015e06480570562033a02bc0570192033c08b8b750712045c5ba81f52ba6521c42d40578192033c16581f500ae0af41638d67029610ac14d8ae31a36247c05686d313a60bec14b8aa5080201cc62f429780ae033c06482c71ace052c165842b05362b8c17d8d1b015a1b4c40f891f046207d4391954b10de0dc41c4883b108a0a5c50887dc8537052c02b80cf05361c7c39080cb05f703ac6de429b8296207c06480cf059610ac11880571ace07d45b680ad1c6e1a0436a85e105360dc41be883b2a6e19e44dc895e8537015c6b380c9019e0b2c0a5842b16da02b4340881f04620af40fa80ef0236007c1b8883b0cf2230a0a5c0571ace032406782c700c607d4aee94d30c9a196c056814b16d90a5e49e812d1d9d05a600980432c0d04b626687d081af2b7c14b40cf819207d406b82b3055e0a9c0b480cf00ba28dc17d8d1b1aa204b41c486010c060f2448e40cf80ae035c14d8d670f76033c06482af05660bec5718acf164a0dfc27f84c315be274a1bfc05701ae0a741cf80ca85f7015c06b829d073e5dfc14dc05701ae0a741cf82fa850f028c5b9421986fa0dfa096c05d0712179411a864d25560e2c287885a81af03241cf80d7025a2d8c1cf80570f5e0862096c12d00ba18dcbb2842b10b64b9a10cc0c9073e033c06b812d00ba015c01d92e72a864eec1c48283046a1ac442387ff1c5a12fc91f84f903d61814a9f412d80ba0a6ca5240d7819e015c06b8d67015a04b44cb840d292d04b6067812d01ae08a43e68169073e03240fa80570e3e1c842a3855d015a50548f7838710020a0cbea856c825b033c1cf80c903ea015c37186af01ae1e843ab819b025a1574056868d0cd21f843468721050d035e02b80cf073e359c05680d70b1612f206bc39f00ae035c10c84728aa746ac4af44cd9302274a10cc9510259033e06780c9073e1b4c10c80970712531a10cc39f019e015c3da87b3025a1e740b480c903ea317c02b80cf0f3a05a434080c9073e07d438687970bfa08641c4948d15b9086606780c903ea015c3ce81690d021c343cb85f50d522c6c2be80d2819f015c34080c90d520e7c0fa86d50bc2033c159816905f62cd438a8219235647e447f857d06e226aa0f4cad91679033e02b80c90d521a041cf81f503d205a424a8d1b0d86033c096805d298e0a6e1c492e6819f05a427c80cf2a7e1c5438241e98d521a0436a85e103ea1b8c14d947d03d20b2498b88a323f223d495844018dd63ac21cfc401024e048c02b8d6701920acc17b89d5073e2b3c63e8784873f015c200829d05ee032415982af1652346c1cf8127033607d435491ad0aa63602200c6bd0c3e568402b8d67019207d4200840d16761f3409280ad292d100635e861f00ae359c20087cd024a02b45b644018d7a187cad0805701921c9c39884cd08011c9e3d994c702551c1644097d48d7b032430f875700ae1e746b386bd132e02b402e855329491af606482c90c3e015c3ce86af0dc656840fa8719259a23fc2dd85e50bfa232230fc61f0d7a05a406486bd08560a0cbb280571ace162c31b8b292686206c434842f0e0a02b402e803b2776173c0c78a2c8e0b07d435486811a261b5235ec0571ace162c38280c90b161af41c394a50fe221a22c5c58b2689187e68d80c90e4e1d7c30f877300ae359c3d44417902e213c20b461f81921abc02b86e30ece0b2439382bf0ebe359c1cf8b6d015a017401d8125294a4eec0cd881f28a6187a3afc05703ea1aa4340839f0ebe05a433491ad0dd20b541bb8d808ebf1aa4371875f0ecd1c9e68d80570522359c064894d02d20b5439387730f532db446080ad024a18ec3d447278e2a1c9c0fa86a90daa46ac47f85e123f20ddc2be89ab8bea5b324a6c0570e2a02f46b380c90d5e1d9c3af80c90d5e015c38a872703ea228c5b692cd015a01749dd475f8c6a1abc0fa88f50ebd24461c4885a921f0694516485b80ba1794b8047f180ba02b23e2c15324711ea68608ff5048a44da3afcd39053620d442292b08e631ecc09546eb9d4e09ac74044598066116235ec2c92e3507a635781f50eca07a22c5c0c905924a7a10cd1f9110219e20a2c4470ad503260a280c90eae015c2c586bd0f52086235ec0c90d7a015c37186a30d02162c563814512a21d7c398458b8d7a21a402b86eb0432359c2c542198d7a086443446eb8192015c38286bd828a1af49868f488d7b015c0a289271ace1f1435e86ea8f8b0514493805701921a8c3408d67028a4c34375809b2f9e28b23d1c0a315011db60478a2c8ebf1d9416693168e63015c3408ac7028a066c4ed8aa68e0b1b8cb8880c1297d14a66768cef19fa14a4683469f837e28b226fc13706350a5e89b8ed1092244aa0a2c4df052e051406480571ace2db468d86e30d7a026c35180590ece03bc48844df96da137c14b821984321af233cd2e30fba46aa2bacce51615137e26f814500ae032437186810d4634e43b39221262a15d439644bd845212f226fc29700ae2db426f8d670d79137e02b8d6700ae032437181450d461d9c69c91bb0d862db414b809b19421db434f803b0f22243a14bc0c90572137c0a280c900ae346c33c868d052e5d54a0a862b056e20041c588990c1e06f451646798f52) (ReplayFast.packedGroup 6 0x2b3e0518bde9593177c90b94012abe5d0a563c0a315e123d60518b4e8a83318c47a8cef0a8233f2560c781218526be2f089ae956b542416b4aad90ba495c1e44aab9d7e042473443db85fe0f6c883430b86164e82553c301228d0e56889839521292a964368efc953f18342fe82a10a0528663148a1895270d54afc4a85953e2a14b4e8a9295475e140cb4a9f950a3a4411b8ea2950b3afcb4e8fde9503011410d4a798fb25602539c01b063d2856b9f8a15012101c60388b16883705b420d9201134d0c5618a838294ab1f3c27a869494a314dc2a78af894831b8c3b34a3f803636e251ec0cf2495245648a8b08946f509447b40cb84d2032a3aac721264e0be49da45d58bca1a9440d87550baa211a50dc2f9130928468b083932141281e42089d693eb49842a486bb286d27b641988410b9e0a0c74a8fe91f4a090473f49d581da46724e9d45702c926e63b590e48093564490b8049282d26be40e92f4930b1b4cae049518ac24a62494c5fd2439245e42888dd0ea1233e42080ac8aef23442bb457586622612286c19b27e9041e467850c8193041c06445298aea14a247ac101161923ce08094d491d709a4b0948938492224a1f6c5e107d92356bd98c6e90df028ca974829814653aa3f7c11716e91f8606792888ebf171c47a4751819e499a1afc0cf06bd101e067840687ff033c1ff4403819e100a325c4ff10dd186e42988288bab1b1c47545c982e65fba1b4c32506d10cf61e8833c8b63008493140818a5a02022bbc40f16cd11e62bf92a2884309049e743fda0623e8a0d7c1af2f950fe61e88a1a87ef08fc6c640f781fa007c07b437b83365ed491b437991aa11e202bc05721950c064638056819f0e2c051837b16b6535c067930d071628b41c594d50716028c067837b16b65cb40a0816b185a205c075830105ee15dc60983fd0f4606241fc880111c60de45db8421180e01d460d85d92a560fdc61186290bba29448eb92068aef2ddc1bd80a30fc216c4067837b01461e8c0c4857729ad16c61c58a2d019e4c34180c0cf06f6028c1fe8bc511820b941fc8bfb079e30b420788d10b620c040a045b181460dec61685b1070a53522d8c38b019e0dec46080a307f22fec1fe8bc516b607345cf94f52e5a2faa2bbc80111c618ac05c92ad0c1e214c05f89fb2616186a210c2f701d618e4af195570eb21d4421085b70b9216f48f282d308525b32202c2f70c6a5974af185612aae03bc2de85f90c165ed4afd437b95960e2c067837b25b207940f380a307fa0fe41e78adb16a22d2c5b0972d11a6103c4278b4f135228ac4bd95b716910dee1c5837a8803028c46d89ec86f7079405180cf16ba0dec9868b6086f7033c0f280a307f22d440f38adb2e5a2d3c20588db079e0dea1fbc57711e216c4a9286b726a10de617b88e314a90c069728968819f033c180875e86d7075436143018716028c4f480cf8802254406788fe8313028c542414181462faa067c38b29aa254406783f704d2600c20240cf86f20e1c051895108020c941c7884b079e2d6c53f8a830fa62dcc5f58405176e205c6dd816b1252288c5128943122e2594060836b06da304c18083030442088c11e8ba7155a19d437c864b244e1fbc2bb85d5019e062423a81412bc623cc60d819f0c610a6e14d89c4935b028c5d249ab83aa2e3a4a8c38b12a1260605181d517292546516838b29aa4bac1c5895112eb028c4afc1e516a1228e05188a292a30e2c4a88401014621ca4a8d4d506f25dd417c88cb109a185c1e78387014607945a78969144628a44a189cb10ea1bdc4a88b530ad21b4c3e487392c0a03045ab88a52a492546a2780a30a7a0304a92494d8d5e1f3249ec5670f961f3436396e2923f0ad416687c888431d64beb955686f30de43af840106f2108447fc0a3185910861c584209193028c5cf4421884228b21fbc0a307ed10861c5837908020f3c68d88c1014623245fd83f705ca24a42108bea91930de405184011a36103c46083cf29aa5cb45908bea8f5f028c619437987160de43d748c381462e82434cb5516a648845ab477381fa2be21bcc3870802346c43483790ee607940518bfd16ba028c0ea83b717411dce051877317c2079c57892eb1aed1dce42580a30c2e0f3c0f289a91446250cb5886fd07161dca1bcc40106f1228e0f38b0290e707945b0486990d20e2c3da48698802346c1bc81e5014621a41c58b4e90d3103c1e781e516ce0e2c42dc0a316910de605181e506f11fc605181d517490fde5fd83f717891f861c58b5a8f772cbc03a8b1688030e2c2008a2c8f6b028c0f28b5c88030e2c20097f308091ebe05189e888035354179881b0b36007c20047a99ed243742c290f48f2f07dc9ca89f68f0b177442341d983b22da45af41d983b2373a3b9cb4b07ee2d423afc0a318551cc60f08b5680df01bc5c2807316a51c9e11d8ea280df06140378b848e2b212c4278bfe8e0b028c60f46eb814630ba361c0a317451af6468939e8d630ba4222467988d228fc015461f85e64fac4ba458b814629ca2b6c0a3173915760518af28a8f028c57444dd81462e5a266c0a315e912f635d887314f111ce0d383cc88574f64bbc440d848e401a200c42f01d611a405e84c8873f028c20a841317250dfe05182eb05de2baa1bdcb6716910de61c58b6085f70e2c5ae429b932a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc5f54c5f84ea41b2626cc5f189a43aa62fc26d04f6428a626c27520e5312e57882ff15e530fe05f8a90987b028c575428fa4360a3a617c3012299307e89c8ff504f24302607c7cf0f8e0494a5289d68ff31bbc3344017802e1fe2130c01704c103d600b80f4849b005c1264bdb802e5b823cbc0170f2d24f600b893c8857005c215461f802e187a33cc0170cf1154e00b85529797005c9664bc5802e503a36dc0170db5296e00b8a5a9257005c4954495802e1252501c0171405075e00b81d6838f005c0e34255802e0952183c017060d1f9e00b87e6977f005ca3a4ba7802e5f8a5d1c0172f712e7600b9776972f005cb714b91802e47e25c7c017268d22ee00b88ba9043005c4104b89802e552a58dc01716352e1e00b930a867f005c19f43f3802e0fca312c0170c490fbe00b83ee96e7005cb044b3b802e2cea5a4c0172ccd2cce00b95a49663005c92f4ad9802e5632557c0172a5905ee00b817a955b005c92b4a91802e48da264c01709912a3e00b9338951b005c9b74a8b802e4b8a544c01718d927ee00b89fa950f005c9424881802e220253ac01724d929c600b91f494df005c8e149f7802e27da535c017238929a600b91ac94cb005c8d54669802e19a2015c0170055298e531901f04e2428a531c27d04ea3f0a530c017155908265308ff70412430a530ca6104ee09f48754a61a03e09ec7eb4a5f84da39ea523c0172591291613a906e946b507cb664a099ffa40a413d8fdc930742e47e748a7802e06445c3486f81462e62408c0a310c51d568d7841f28b91c860f28b488ccf52545c645459bca260c6b0420792a6081a29cc0a3180d14be6c48d8b0c2107a6333854503d214bc29c8cfc83d307a4333d5050cce14dc29d8b328ccf5414598854f19ed15166838ad90a8a33e2216c89707071c844d5417f8f4607940ea817f085a028c2018a5f076e290a0bfc42d1022229c4378a650cce0e0c05187a3004e00541f38a6d02ba075452f817f0eaa2a3a1edc19907c905fe05181f902fe29a447083da914f29941c181f303f2197a437d5e7084622a2413d3b51355199e3d18667014629b4bd880a303aa0edc52f481181462a2a333c42d01462a2c454838f085a028c0138015004607e400e8a650cce05fc2018a6b085e0fe2333c38314ca0e3c21681f911ca199c20183da8ccf1e8c0f280a31486028c0138015004600741c48a6a885b22a405181f703f210b453681a510ae108c1e6442d94ca10b41c187a30cce028cbd887a28ccf199c1e880a30eab0e2453483e503ce06648808a308b93028c52f442da61a22a21c1c4430f46234c46c88db118e028c0fb8027002a07e45328a8f150e2a2c45983830602079445481e70c765bb45218a37114e28c453485e502ca0ffc53682f90b9242ca1c1c1f703e6005401183cf07c61d544d5417f904e07d40fc842d02fe0e0a39bd3d11355199e0518a8e8cc73bb488b8f4a8cbf5a6c41c8328854b0a9478b89aa8cb75d644d546538bc256a230cc0a317b515ee0f28b4c889f028c5c8444d8bf64f821fac3f52b1e1f6c44e418987a60622225c3012251062639b95b68053028c5ec4025979a2f3c5e8884f08322aba00fca971f720cc47e44017804a007c00b844d238221ba00bc01f0312112c0518a7526fe15ec0518a890a86198c32d88652ec628844e48a01138627bc0128a910a86028c00f8017089e00a4333844d0162149439c81d52a6a29844d591b92d5a29ba225c1890c3215ec012801f0896197c329872d1022239468d80a314122a2453a8a8d05b61bec97891770abe04a4538963d1dfd28262bd88111a362394329865f0e5a028c5448a75151a1bec87b82eb14c52046408906310dd204652381888af7113400f95e3004915662eb9408838b5bbc4d54025804a07140518a448a3b122c76f41c583c2028c51a419b84fa3f7a012c559002e0094063851d0bca007c31a94af0cc615ec0148667089a18640c481c502e6418c07b93912fca028c2e7819b0e722a44538865b16e620442938a088ab3007cc0281c48a3b007c2ac87590a392d067e68fdd06623ce24dfcb41137e41ec13a90f696ff11041804a098bae28225bac291254d2da60d983d489a31344906850296cf214446e937c969715a4b174a07940e2a124d5c0a313562f12576c8e30e3e3eb24d5c1e513562f2c5a58aed03aa49f45c749ab91422bb45df89aa968b185caa44aed95da2f12573c2db15ce2bd25a0c9bf04da09ec8554b3f894612cc2e74b3d91821bfc5954b37adce2cdc81582751f952cde138827d21552cd65948b2b0a5a2cbe0518c1a9657028c6094b298a6e150c592c0a3181d20260518bf307a22f42233c6291012370c2338694964318a4ace4b1983ce28c2532c0a314c909860fb8260962f3bec11c906496271dd43b7901f20c208e477a4b0d97b60f445fe4b0b9b3a39541238d42961359fc87c91910f1e461a4dcc9b921c243ac3b790ec937326e43c0877521e526e64dc90e295eb3bdc3be878923152b9e3bb878f230123a63bd878723150d461a88eeb249a23a2572c2451d052b8e13a8f0295bf587460f4add81620b52016c02d1e2d2b563139742957f2ff42a18bf4955f2f3455f8bda8a831fd499440b181de02c2247c541091e2cac5578b3c956759f4924831c8cb7194c32d86670cbe2aca3fcc6290ff1) (q (ReplayFast.packedGroup 6 0xe245e685771751346606780a3089e06c40e387ff0c520ffc1c188950c1e07940f38dc722022bba51bc44f0362033c51b81c698bf317c0d280a3019e44042bd444f83aa113a0e3c1c7089d31f61c4857a838f033c051817f03ca079c5a68aef220217940d09413038d317e0f38aee889f033c2274c338eb25512602c0a3179d2c86377826695bf028c5fd48738d1a1cba434c86910e64344136909290e709ec62f4869a24a420c13790bc8eab43d4873878121dd1c160518c2b07ae2fea200c0a31a31041e05181071a860bec6cf84011a361d5439c961b1b8a185c3828565180a49844e189ef10d21cec975840318fa3002434c0eb184236eca6e8be68e0b041c6a182fb1b3e1d5439c961b1b8a100468d88691b961c1406048699a860bec3aa87392c36371426c848915be21cc0f2886895bf03ac0f983632516533405f835502c91d560838d4305f6367c2008d1b0eaa030220fc40f0826107c5fd4755880e1bf41f59151185e1a345904705880e0fac89f41079a860bec20080a3185630cc3aa85fd0c4e30940f28b5f02e606e406880ed020e1c123aac4011a86028c61982fb0eaa1ce439d8ade8eab367c2008d431a36028c17d81f3018202e405f840705ca2e1c3aa8dd716ca1934327869325c21d9a6ebd0f922a208ac8bd8d188eab18e43468b210e5e39748a8920d034a3462200c401018119de33b926e880348546cf87550802375c3468b649baf033c0f98e9d137e36266c496fa9ba7359c97044019a8610046a18d0f05f51d56060875525d60ffa687c0a311a230b23aac0c10eaa215c42a8d088eab367c31580eb01824aec67480111a1e215c0d2842311321d541e34d9f808a367a439c73b10e5373e2f281c6980b303439d8c04883f107c0a04dcd9b96306c2998c069b97152429b8c049b8b30b439d8c1a9b3f350c47280c11912367a6e1c8391139367e0f98d9f042a18ac0678801113a4b7c226811b017236e65c381b89b3f1a343504af5890a365a573c6932b2526e64dc8ae70f062bd235ecb5b185a2fac5ec86bd17f5350e6a180c09b2f2e444c54d8d8c5632243509223089a54ea6c4c17d02f2291a6a1c0b90ace07cc6a18045170e06e46b38c8917013606a66812b22f6016c5234d778d0e1f226a5c6b50cd1350e6a180e503e634745234d43a42a030269cc873185934de0f28b529a43330c2814ca38c72328c0f98a469a3b0d541a192fe9a330fac1e98bfe9a2f0c047124d158ce212442104d1383aa21ba688c86f03aa2caa631c8d3184d30c60518c228c3b0f9c30e4b5d91420bea586c3891d350bee05188c1161a079417d4b0d9886230430c8c3111a62f1c05181e503aa2d745d08389161909a61348c629a1f09a4bcc4d0d84d2487a684c2692e712c86134925893572c844d54017802e26aa130c2611355341e1348d14805b09a40164a9f953e26aa682d3c513552f6e5ed89aa9a07500c4d54a1b943626aa680c26926591016134840499ff09a4aea4cfd84d24ada30fc61f135519e633c89aa99f709a4bc749f184d227c25b2c26916c9312662489aa99f309a46e64cf784d24c8236dc2690db502be13480ae99eb09a47e24cf3abde26aa3f3c7e713552efe5df89aa87c309a41f04cf1a74626aa677d369135533b68d289aa8be717cc4d54ceb84d257ea0c0c269030133a613497aa99cf09a4bd74ce584d25e42671c2691b89235613488d499c309a4bd24cdf84d25e6a66ec26929c1336e1349574800f09a40034cd984d25dea2d8c2690b613356134977098d709a46354cd384d23dda272c26909c933461349158999b09a471a4b89971226aa005c2690015332e1349336845709a41154cc984d248ca662c2692ea122f613488bc998709a49224cc1adca26aa50fc269143d32fe134941a8c4b18944d54cbba37226aa65cc2692ce12d265a489aa996b59944d54cb184d24eda657d3f71355329ead689aa843b09a410e4ca584d2562a650c2692ac92b6656c89aa955f2abc4d54c9f84d253a25c1c26917053276a4f89aa993752744d54c99a9a226aa64bc269216d3256a2589aa992709a49b04c9184d2532a647c2692829322e13493b883ff09a40ff4c8984d247ba182c3051355321e13491e494cb29944d547178e2e26aa150c2a113550a4e14989aa85470a8c4d5429f853e26aa1fdc3fb13550a2614489aa852b0a544d54299853226aa14ec29d13550a4614889aa8187030c4d5428b851626aa140c28113550a1614289aa84bb09744d543e984d20fa212dc25b135502ee05d89aa842f09a410b421584d20852388c71113550be617c89aa85eb0bd44d547238e4626aa179c2f313551cce13487328e6b09a439a40cd84d20332133c26904cd1ca639489aa8e3b1c744d54213842626aa108c21113551cbe134872e880f09a420343ff84d20ffa12cc259135502de05b89aa817b02f44d5425f84be26aa642d61713551cae39589aa818303044d54c31814630c2641c03b00863b540c38f7e99030c048484c7d87ae00e249fc41327ad187630e87eb082a212c49f4c45918207545f6c0a317da30c45d0927d188931ce8738f6506723f525f6c0a3118e2e846218aff07160e2430c8b0d97da028c1db910117fa2c341ed4c6f9ede00aa636c03d18da09b41358d8298db37741388d7a98d32a5405482a498c7048c95b4c6197f6) (ReplayFast.packedGroup 6 0x34a60518d289bcf028c93e8dcd95de34a60f38bd898fb2d340f28bd89847028c5ec80a318f903ce079817f0146079c2ac8aef17a603b42ad84cf299a4f6c05f802a968b308c9188c2a8ccb19946f3496d8bae25b2554c5dd1551062620581889197232c5a24169808a05a268ad4ad1b9931760198d1498670bdc61944678e4a119a378c7db0de12d9e0fa8d288a2707dc2894a798c522d9a1bac37514f1237e1c5817e8faf07e43eb86688bab214446f971f0d4a0fcc9a1881b108e1e7444b83a3019e0dbc2ea838c878b04941e24533847e317225ec533097905a619281688b6315fc2d8473181461cc2718c063025538be2fd93a49c4f212c1f3957c9c175e8c73e4e09807a382413682751be538266ee826f1c35381e0af835e80df0404051806e9b97372c75a4c0b8146302a6d9c06b005536c61f38bba929b1aa44a646f187821bc25a4cb491af6364413d8d8296932d2413b827d1be52d2670d82791bb92a966d88db310e236921a9c6070c0a2d241a98e1690d747844358aa51e0121ae43588711dfd379e54488589bc7378c8714de19bce381c6f08e7c9c0f09e413d8e809bcf3aec74582771da9378e13e8fd49bc309f47584dd984ee403a6e5c2771d0935de13b900c9a571a346bb4d29814a018c015435b80a60d6caf44b8b955a0f2a5a4ce4d1c9618424e6cd2b1a52184248bcde72c5923de6f78df10c211fe6b828f488eff06941ff45138d461fe226bc91711ed10361f183d318090cee19d8cda86d3144c26b433b8c52339a149c3890bca0a8c067817f0052100cb3e87f3110e1ff441d882f17164a7c623833b139a2d2417d8dd905262db41b4911285270a8c067840d0526372c82d877f20ad3766151916922c63b7c82a8b6d0f0e08e4867829320091036a89877f081a3b826e5c241047e3aca4e6c2a3019e05fc5a482fb139a371e1798f48939b27346e38dcb0d5e5b3219dc3890806033c0bf8b8b253e311c41d87fd110e1fcc151833b00ba52947a48b4905e6273417d4b8b951e10c219dc191019e2e2c41d8403110e1ffc1c4967d054600a494f95b51e92023c044934b1bb240fc88791091fc6443411d833b024a442a6eccf49054600a41b48dd9200e3ea4802941d0efe0be417d4dd9865a3e1411d8f4c879b29bc13083cc8b2b033c0bf81611baa411409a859527de00aa6ebca671a3537366e6877d0f1246526e6d1850ee2461a6e5ce311c721e1c6f04dc79c7638cc3c38de29b3f0e2452eca5d108d35fe24480949ad706340c982269a33275c0c8838c8b23079c5db41638036003c2c885e502c52086470882096832d0462dcc5b1eba0cbc7b54c5b865a35fa5e7cc5b1ac12f2e5e78bca9a1f3f2c7ad833921590d2696d87d7069252ac0dd4c659fbe3db419c90fa98bf17940cb4c5b865a376262ac029019e31547034c599fbe43ec19790ba98ab366c1978e60982b236c60a4c53851e248a628ce091b3a0cbc7314139819e0eb409c831a9563362c6b583391c8d105e20b82d48cc7198c7f78ab1223d2dae623843122da402c19791128ae72dac2b94c07a21a0cbc8b34bcf979e40241988fe2979f0ce4196911097973dc479f832f1f0d047e655811f13ad2e768b6900b06723e2259ec3b72fe528de51b901b1fce0cc47a14a37946e44641968f94959f40748c483391f2d2ac619c8f788d7b028c06786bc946f0cbc19c8f72930b0edc201427f8e3a09fc5c449778146246e0e38b9a91e329d4b2248d781463732431c1c710c6230462a853118b5218e46b88630a66314a46bc5490a6e314245fc1c718c9218e0e38c588f2b033c9798a2c8ddb3ecc79a83311f49113e7358e7e883705cca6a41c783aa071c0a080a3039a0e245ad441786ee0b4a0e3c1d5089e071c014816d0822028c067817f079e30b420b8bfb07f61f4c61581cd134e106c5ad8a2514560bf4a53896512f659a4222821f05b62edc3769223140d1bb6044808303222ab4a8d8aae8a5b0544015444f838e028c067817f11660754ae594a71036113c201852d0dda2ac4460879518365bd448d86d12e3e2a341d1883b0fb91e5605181d50822071cae594a7089e1bb45db873918560f3c3b488d705d6204c4bb8a010182218ca6c8b2a8ddb07540e395cb294e113c201881b2c8914b605181d5038e572ca53844f1856100c40d84110a5a59144708c45118e028c39c8bb70146301c1e782eb10261aec4bb8a010f2a0304595452d889e299c201446ba0ce3ed41979042889f179440d80cf11660d84051817f07f64d1446e88f72bae308c460937f151e22fc60d85f3108e2cac5db852d05d6113c603846b0ad61bb2227c5e502fe023c368968f0ec5071e0ea81c710ca101a0e3c407038e028c1ff839d1859071e40b88a102da104405183cf1856529c0e382fb1a1e0b94222897312ee27bc50088151156306c39c961d01de566c5958b3d180e14fc5db86bb0f35071e1ff88570146033c0bf88e303ae0bdc20281c71846306c60388f116565f4495695eb0e9a2e720e3c2f70bc21b4c2b489852f2e1c643868bca8053033c01480cf0146071c2278c5f0805142606094d488ab115439d8a27133a14220e3c44f0c7206c451b81a507f6215c0e385790c5222f4a2b4a37819e028c5e78a37159e34644718d9e9a33033c0518a37159e2f3c68c8d9f8c3215ec05180cf079e))) (q (ReplayFast.packedGroup 6 0x2a406645ad824e032a2d3cebb1d6221b475f454787ce0f4466b45118dde1b8c152441981462b6a1cdc059005507260ea86171096028c2d9857529aa151c0b9838915e2205c2098dbb144628945138a2b24ee250c4b2899d12f60e2c01283e72dd21924b1187e30fd20edc5798c4b234e0f941b3839b0b5a06642f7819f04de1b74a6181b9128e03443b992110a2106764ab80a3033a079456d419d92ae06740ea83b70a8d06762ae884f16fa255c01483cf0b6622840ce863d01462b1c40b939f12d20f9420c8adb144a28ac0cc85eb12ca25ec20183ff234e0a8c2d3844525aa4abcb8282db01fa0b342938a5125320bea0cec55d16fa255c01483cf0b6606740e483e515e118f62d9891515d116ce05188d315f915d60518a328797488c14a9215068601141e58d670c0e17dcab9889d045615d42008e1a8aeb0a5402286a10c9e488c90a83430796342401e8cd12ae64f542bc814923fa09d43368e211c02359470b8d4d025e38342ba8459030a2b346974459889200dc22c88e712fd0f2e30486071ae907662de85bf17a105260a49217071615e40a48ba9267d05260a4835502920d5c0ec4353a06e041402892ef128907661a981d91bf20524067843f1c410d4e31e85bd0b664f5414a84c50246032a0eccb8f0292033c0ec85450e0e033c6ee86070af217dc150889d1be621c43d341d9971e00f40228149019e18f40f986070b7a17dc2d986771c1a09b41508211113a38fc33a88710796076462791b313ce47dc81b8d532ba613042bf85bd0b66574c5b384c51a6a36ac1a9874e8cef052406784890c12170433b8d650cda227c4bf91f70cf623e409286c891f307cc2bf85bd0b66130425f8c9f179919ee0a480cf03e615e42de85b315f619ec2608e132ba604346a6467b8af22bec5c78149019e19ec383cd671c1119ee01e8149019e07cc2bc85bd0b660a841088e1b154a40dc1a98d4d2ba6131233bc67b171e00f40228149019e18f40f986070bee09b4150821107962274323858510e21b740ec8b432ba6351481b894711f219dc38384db0f0635a425d8d6c968715fc2de85b3098a130468f8353168604146a28b670e9e35725a1d76705d62d0a0ecc6470c1215fc2de85c10b662f3426284c106a6046c408951f037207625c7c63d28750f2e0a481f30afe0a841448211171e574c5e6857915f6181c2fb80cf113a033c30486070af217041a181b9079615b40e9870497a31ad45884bcd810a2aba5c7c6090af216f42e085b3098a13041a98aa515f61b2608d951f0d912a9617482ef19191e9e0518c248d9306e451643538f4e1b2458841498b7a16ccb40814927aa0a5464884c4829301142de85b32d0e16f42d99685097e049431e8045018e032c14f9627007a07ccae993a7091218242bf921304365b2c3268353029253145c78f4882934e9c14f92130292011410d866b17a22f343b4802517a60cdc6b78aa51a892f4e70d8aa51a992f3602285bf0b66541c1bf8c4486a7181c2fb889d0af235846ee8df3278215145e641498c0e17dc44e86090af2385c6b68e511c7a0d4c19b814897a339643c18aa51aad2f366fc833719792a9636e86090bee40dc4a388f90e0e2a941a9823f2e8d18f65e692150c7a13e40678bcd0ac615945b8896b1c110fc61f88afc979b07cc2bc857f17b62ea4a7e83552d2118f630285bd0bee16cc28184c10c7a12fa5d4c6090c0e18142e085f729aa28b40dc80e519452d660518b58969b18242e08f4929aa06e4669951f014a33da577cd9b1b3a1842311c30122a51886311862118551e2e7db8a490f16410252cce0b04ee2962571cfd5047a3eaa568cd9b04ee37f2531d6070049297e1af83290049296652f8e7c949b00f41368dea86e721142e7837309bd087610e8d2082b305648f547758f1e1dd45268a59218d0f86510920d07c25b6443c91d494b309c47ed4a2191121404399407d89223104019807c93d73bd476982751d59123e4f58a510a76306a0f4c52703d246dc24749eb94a22bf2057c2ab27be02ba4eaccb90c2126462e085bd0afe36ca2dbc5b70b7601aa46ccf0913d609f446c475d8eba264413a827d1f81264684e82712031261e73d82751d1523665718f0891a3032c0628501014e467c43c83e0919f429c8a48271204d22965318ad08d4b1ba434687348c3309d47d045e7815233f22bdc21f2ac11156a8087c6885b0404065416f8dd25b62024c8dd189100966e480a317b215ec01281a522021152012c0a308aa009430c8dbf169a0bdc051816f08aa009430c817f005205cc8808a0b0bfa068454388e30bca373c4c38ba90092233a0b7c0a317b215ec0b780a3004a18640bf85e5175217541db80a317be05bc2168455004a18646118bcd00523014880818907063a720b7c0a317b210b422a80250c32308c5e6817f17ba185c0f28b4d12b605bc07592532dee149c2b48bdf081230145e888170bae4f8a216c0a317b2231c012861902fe00a405188d911a60c045ee8bdf14b21a94206842c88ab028c6e640258146009463e40f3902e2642012c0a318462f341db8c051bce2f7c46889691452272c0128bd51b9a05cc05189d517b203cc5e84025876e028c6118de717be34a45778bd90e7630140518bcd11a225a451489cb109e1da40bf8537114a28845e98bd706c600945e885e708a9) (q (ReplayFast.packedGroup 6 0x7f426c96a12306122c22b8989120a595477e803b018a033c0bf8123022e023c1ff8d8115f50cb62818abd223a0cb47ce4abd86720cbc7ba4503a0523d1c1988fea86c71bb4445887b111a221c067817f108200a456b804307fe2bcc702919f19b6001c26c8a5b02020d8c1d892eb117a5a84516818507de5d0c0c988a72f0a130c55e901f20223a2cad78faf2f8656521b1c6ed1082221c446887b11162bcc56b80291c0a001c0808cdb09b2467c1ff8043019e05fc1b1863d2d42515c0b081850a06229c55ec1fd158e0cbc88d8abd22292b1e8c68ac722e918f606781a5263e5d0cacf4503a022407c08083ff019e05fc52d84d900523814281860d28ae05840b281850326229c74584c328be18f4be1880286c70ffc4468ad710f600a444586ed110e21045798e05000e010c067817f19b6296c8cf88bd09ea069498f959f06c62cfc5a19018967f00a444586ed110e2cfc5a1c8e310c52cfe83e832f23052bee0e384dc95e70ffc0218ad7019e295c56d927b07560eb41d1858f252e22f47198f490b8637446c98e4d04d637d41158cc50246355472284c71a7e06cc24984dc95d30eac1ff4adb819e295cba1927a959b014c248803300f65d2447e4ac7a8be3bf255ed45f1d8d2a960e3856c8ddb033c90a444f889e1bb412090231e8a0cc47f4493587a224d247ac1e511e914b60ab852c94eb1efc5b845158d0a49aa032c065096e14542434a398032006cb2b8266943b3f4c808826f1f7d23161ba93528cef028c33b444f889e39ac76483391cdd21fe07594cc84cb1d8c132486f94ea23122b9c8c90a8621ba294d3d91459123e05181c717422ca45cf41d986de51fa0dbc0a3091d047e56981e5118101863fe883b10721fcc400817f08aa2a3c41e882f05820b1c166806103b218e407580fd036a10a40db84232cfa173c08f8ced12b20bec4dc94d50ae2129c0cb411f82fe32fc1528fb90052256454b813b065a03dcbc5803b13ae2db2030c83b058205fc16387fd059a07643ff883d105e287465f82a510fe047c030954d1101018605286f52ca25f7c2ff956f00c2046caff411f90720b04152802912b22a5c3f994ab1f720cb4bc5887f059a0b1c41d87fd08aa2a3c417811f11025944bef85290ae630da08fc6b5090a1204a398863023e2db250ec2c102fe2a3c67683fb1b7a10c219fc33f299925fe63090ba92b30f34443889106b205fc3f987fd151e20ec22a82fb10460d641e687ff02c225641ff82930c7256441c48191107a221c3ef813d014625fc19e8a851006504a19ec02914c62eac5d68bb50c260cf24bfc95907fe0a624acc3cd110e0d640bf83fb1916256450e8193076e28e4547883b071225fa22ac21708a925fe83483fb2826339c67b97c705f6208c01494971616200c4bf4a398ffe0f3250ec3cd06b228724acc3cd06b2064450e4803803615fc0989594879b100c20383cd05e6165651c94d4879b100c203883b105e0d6441e8ad700860a7c1e68595032206341db94971a32507c968459586b20e321e6c17f071210740b08dd50b2a4c7c3fa880302f625641e64a6381462eda528c21716e128ce1c589e783f200540138e0693b3201c0bf87f51006365c2428668864f0c9c804832b1fc50c9e19a83272221261e4c38e811d1e0cac73f4987930e3b2419a8ec0930f0c9c1978ed6922b314c55e43f587b20fd2473c1f303ee0a92436cd6b10d9233ead88610914713e4399489f983e378c13d827720311f8e5cd853b174103d607a955b00551d3e13382f28393079c0e446cf9ac602422c8c8f91e9101be0378419099a028c03a8b84842f245410b42f7808a340210bc7e3042e238417b42f5919e1b3c13a827d1f8d085e4c388a3042d0b661b7837105b1085e3a7821705ea2cdc180889f0fc50bde1c48590842f239c05482ad0fc60bdc17a8cf7130e085c2c8864f13b24d4cb22498787121f8a4bfc1fd0dc5239e054826905e91d1e42b8cb8886f10dc18046198c1e31aa2c8c7e3122a1d1c31c8619042e1944326874f05ee0bd40b98b6312fe16441c5802503fa360c7ff87b90f7e20cc41c88431fee5b3434a8649167e239a4bfc89f05e9255e1c58024922b0bdca6a82f50e8e05cc2f2838b19a232440cb48f982e606e415a92ae81e3068c07881b891cf064451f8a629147085c17a82f70e36032a44fc38b1095186610b874f11c6193432886551636193c5d1426583ee099447844138c3218f4209898680f3453489f91351e5601e476c486d890a545a225cee90862311c805844b04e24252425c3e30049186613e827103f622941238eae8827090430c4217842e0e2c3f1421785ea085c425886d03ce0bd417b874f004a085c425830101462a640a08c2d176e104c0c481fd1fe23d242118ade90db009443682f712ae1d3c17b82f50602227c7ff81fd1879227e05188e103932c040e48b0290db1d3c17b82f511c60c047ff81fd0b23028c57580a30b21212e01283e305e91b3e36788ce8fd30a9c35a47e385ee53523d3c0451b191dce21193f88e9f1d1c17a870787fe1dfc06786efa91a0edc1c646e3a04a3ed41208e908d93033c0bf840703ae0ffa33dc17f1722367a0cec1e7033a228a33bc19d160519d69a98a5c8cdb079420c4649a52a091c11d8e968c7b3ebc80f82411d1517be1c78e9a8bd74504ad7912e8b67) (ReplayFast.packedGroup 6 0x175401485fd2202311c218922317963464a4b413b87f6033c0bf85e50baa007c1c4910108620be4151847914ba17343e3831d02761d3433d8213016219e223cc3fb003e0e24067831d0546286c17c976f02fe17942ea92ab106a27ec36685fd0c5219a48808c4708621d2c23c8aaf0052033c00797852d062f2a3a5c74b12a11c2e68d88c70e16206c9cc470ba53e1c2c46d88c7264a4a7c201929f118e4c9438283008a3b147476e91550922456a28ec51d1db6124c8ab451d891a147206dc3bb13a9002606d800901b91e5672b8e4f1bde1dac6fb4193832604aa383c24704923f6237fc64f16c91bb68388275218111ce13d82751ea9113e239844e8d7b09b475746679eb209b47b4463d8c7a1e24560463da26e1e0c860457ba18a45043bb9148889f587c22790f488e7587c13d826d2151113e13a907887e30d7c0bf43db808a1a3446843cf81462eea1e0c7810f1e43121d9cee9078247521d8c60f0c0618242fe83bf18d50d9e1b39586875b0ce47af437990ba32e2103cc87040e34221b3ca0904fa09e4864429fa60e5ae2139c1c7119106762de857d1a95007e00f84030f2a028c13981c71082007c203838917262e7c36182a3118e3d240ce88e5174a0e7c6dd8a25145225944e58667053e25dc17fc75919290a7e40b8f4905f2185c067829f28a2232c57d92b3011e15ea0cec2731e92210400f84070bca071c5cf86c30c2e100c1e788c711c2206c5d0866705d65facb22891b0e720a7c4fa8afb011e03045cc86fb06f2067447d429f8a560304688429ba52e100a146c1a502e6033c0bf95ed14164a5c50183a3114d09ce00f8984833b185c23a85a3098a18bc228829a803f007c14c819c84cb238c17d41fb87b644020cec19d29aa06740fd972d145907eea6a801f038e0fec46380b7017a238c46e82fb0d7a07ec051827283f7080c05180cf02fe00a41e78b8701d606e40cc8d3903ca0f945a7419d91ba07ec1c480a3038e26b4146819d003e0fec600802917e20bfc0b98639053e033c0bf9101016e182409c81a1150e2ef42f289ec83f7071c051801f07f607ec5ca8389175a238c62282eb075907ee1c4840f051a071c051801f053e210401488c703f62e4c17f89691e92289451480c112ca272c68883670ab2087c57d808f04c907ee14680a3118e0eb40fd88e3188a0bac5d541fb80520f3c1f281e703f50eb60b98639051a007c14f8887019e05fc01488e30bca079c33b9101141602f40608139034200ac5a0861f282620cc4d2428d838e028c00f83fb00520f3c4638adf185a2e7c20788e3071205041f28969033228ac880897b07e21112139c1e5168d080e051895f17f507ee33b81992201064e16287c8803f033c90a83ff0dda07ec101888b10f6223444388410326007c56b8707051a0eb41d58adb04e622f2146ca2d003e2b5c1d983b1051a113c0c8826502560afcb5085671b2a18dc6c7876b05f5113e22d82bd04c90ece067801f008628b456b82730676064413283b302562d9c163847287672b5c8cf80432d4213d431e426593ae525a00fd2eb145a1674132845b0236522ca8f9353003e0eb41d588bd152e3f2450e83698b0a2a9200fc0291682007c51b83a5058a1e249af87c905f5099651680cf02fe00a41b4801f1ab2356c05483b1117a229c34a812b04ca5a8468883b30dfe101417d4369945a033c0bf83ad07560e8c1398a971f920da4041808f154a161450e88bd269e15fc5234369945a04aca8f96a1233e18441b482d483270ffc37681fb10f6223444388410232048c093819307464f7c2278843145a1bb410180cf02fe065c09b817511c6311452386ff1a21113e1d680cf15ae2b6c52b88bd0b1e351c6c381b31579064e227804315ae1bb4093812302320ffc0fd8203111621ec44680cf02fe21043ca96f703260634a4b88e311ba0e2462288330dfe344452d8863050626246c585ce90c7033c0bf8d2506a22c4c2e788631cf22a84a878ba6957b170c6c78d23098e13742498d8a889f1bb4093812302320ffc0fd8887108200a451b87952dee525c227898983f6080c42088e3188a1dbc3c082b320411bb62ca83fe84e735e41378d3c83f7221c44582030dda223443d827904e607ec014898915d200f45288d3d1f92001c55e498984f207ec0148989015233dc5288b40931300a45288988957b0ce454b498983f63ee41978fc88ddb0ffc01481fd0b434baca4b4503a52e525a22bc8332d990d8e7a48205a52e5352101c6ed111621ec446888706c6080c01490291e8e36446c9832d075a0ffc45e83a30b4240448038585038e10e42b68fd927be04645284203910e222c376802906c60cb41d6887b111a210410183391ade3e646b8919f07fe22f41d583a31f1a2a5c1348a511cea049c08c8491098606f457d42038052221c44586ed06c60cb41018205019e05fc1ff94d5145a0e8c61f420580520cb41ff80cb145a0eac1d193df02325472101c887111600a41b18e5b1cb21bb419683ad10f6223410188bd0409080e446887b1116221c72c86ed00520d8c19683ad1cb6184410184ed22e90eb61d683fe840b221c445917500520d8c72d8841231a3964376832d10f6223406583ff19d60eac1d1803b2a3a4a5c77e81270922130c57d4203830a221c445802910f639644468e5b233e21048c68203040a)))) (q (q (ReplayFast.packedGroup 6 0x4b410f81a9028e488c0328407003e04ec0c88dc7150904b609c812d24460e2409d801f0052315462880d308d504ee0a38065117e04b409d41a9803e04b491180650806299c00f802916c6198a0a3c065130904e600f838900ca488c09680cf14ba207440d813908063d240d286ee82731734201801f00522d8c331813d032204e45319497079e4a5c14680a30c2e10245da8e27177904e600f84070546100c139916b2bba45ec0608d1102720bec40886fb06d504e620382f30546007c3e382c9038e544a096d22300ca101c1518403003e0e242f280cf07464c940968a5d2e6e0dd400d8139028e4a5c0d48d1b132e0be460741a9803e00a40e38b9c828f28fc462413980ca100c1d181a9003e0e24067812d14ba023c462412d80ca100c00f83a3264a033c1c496410272488c203812d0e16051c0c892af03ae071c71d41d7a92e007c06982991509051e014922300ca100c1d1812d0e16007c5ce93250712075a096c06508060e8c203812d05f20d8c201412d8da601941c484070bca033c09680472d765b742768ef1018213f40a897271e9104b6032840307561b4c2f283a3019e0e24b20812d237e3b948cd85f51032034c0c685cf05a2146c167412d80ca101c20182a30da6033c00f83892c820e8c1d781390bca05fc09680bb0182030c41a8f490c7205cc98c892b2d420a6a096c0cf00ca100c9118a570da6179400f92ab07464c941c4812d046a53140338196825b007c014812d173a075c201412d8052265c3e98583025a051c7b18f4f046e3d0214dc51b0f9506a614d8f4882770194067817f0bca0fcc5b14065a446007c1c48029019e04ec1c7885707f606a462a806503fa367419683a3074a198c0c883312f160ea419d4331805207f400f8e911f96294415a82b71e1640b4064812720390cb6014813b07f601940fe81a9003e0e24067971b2016075e94b81c7838e0e7c4d64065835204ec0328503003e00a41d383a30cc606340eb949711f231620d4c13b00ca007c0d48a67104506a600f8a6705f504ee0d489270276019414b41a9827601940d4829790460bea0d4c01f07fe0a8cbb783890bca033c0bf881b268a214426b8847112a17dc1ae8331268a007c2f2881b108e1a8c1ff88510be60a8c09d80650712033c01481a90daa194418e832d0f0e2304a51929f005210bc9bf83690ad628da0d4c33107fe0a8c00f8851112a17dc9a285e51036211c35185f3253e0b24bb7813b00ca0e24067817f0da21d8c9bf84df06e6145425b84a9019e05fc217876303520a5c3c3879120310a5e0148ac51182528c1b48ae3052d0da62958976835300a41b48ac52946090c11b81a91d32136c74f43698f0e1e448c183391f250cc61ff82a3003e214444a85f7268a179440d88470be64a7cbb78065071200a4067833106d2316c18e84df0ca248a495884b718e610bc247436987fe0a8c00f8851112a17dc9a285e51036211c1c480cf02fe135cbb7835d831a2c34bc285cf06ba1b443b1435d86d24d12198c3ff0546007c42888950bee17cc9a285e51036211c1c480cf09ae5dbc09d806506620634bc285cf06ba1b441b4d37f1abd0d7635185151fa648a425b91cd0146305459543319fba1a8c01480cf16823ce418e84df0ca214549148fd3096e16148e68c1082770ffc14c813a84e7007c01486e32db60cbc74a413b803e0a8c1ae976f0712315403285e5005204ec3318c59031a06440eb8a07044e007c1c48c550bca5774b6681b9103609ca0ebd497158a06e4075837e8277007c151976f0712315403285e50052033c18e87db161a194432c865d103217cc33d83732d9a1b5423d84a9094a2a145678a6316522b12032c01f0bca033c0bf92ab0baa04ec91181d707fe09cc151806483af033c0bf85e5003e4aac1c4885707f64ab40eb870d0e322c6c33d861b0f3a002c1d583a32bbd075e00f8857255a033c0bf81d707f6488c09d802919ce198c1d58d0f2f02085c632406586d25dbc1ae817300c909ce00f83890862311c01480cf16d62c345ce413b8146007c09d83ff10ae4ab4067817f0bca17549558389066229742e6881916360d7413984790f9e032c08d96f688f35bec528427384e6071c46989ac866300a409d80cf02fe17942ea89b103fa007c1ff8857255a1b2450f86d3163a11e41398afb18c619d413983ff0052085c688863b08a640347a090130f660cc450e83ab1fc919d606786c919cd11e61db83fe8277179400f92ab05465dbc09d817306ba0da4032c1b9042e033c0bf801f05820b343e389e5253220d458880650b9d0da600f813b05464abc1aec5fd0e7904ee7a4801f05465dbc1fd80cf02fe17942ea92ab071200a417c8a1b018204ec328857d0c36206442996cd02720c2c586831b112a4db48808013286a311c218949706ba3f4486a83391ec10d761ae8237154a414c82c85851e990d76804900106d23cfa09dc0cf02fe030400f82a314360be41fd85e50baa0e24014831d08f204ec04186752f0a4db4314835d0c1e44046238431292e4aa433c8c07200919e61248ae48ceb04ec041801f08f20e2406786748277007c17c82a308f20fec1c480cf063a05fc2f285d5255600a411a8679112a183c8808c4708621d2c09d8bca8e97033ca4b92231a3119e600f83890bca4aac11a82f908f20fec067831d02fe) (q (ReplayFast.packedGroup 6 0xebe00f87bd185d0d9e00f8489092211bc8974263912645220c9c01f075e098c617836703250dee00f803122721da48a087c9092619cc21082bf20950d9e00f82631daa0ebc7fc8567227230bc3d681190f7e45249c48f272282141c12380a31765064e00f80c10ace0a941b3819284c7007c1d780c11ff2159c89c8769078e02e4091845b11ce43141528d811e4e0dec5908d090576452436b904b046e098a1e3c217003e0ebc0608ff9218a28b4a4b8245046e07f48a0904b004a0e14a6343af8182350c56592148753412c5bc95e886b30af4825412d803e322c3448043025a0ea443e888f06b23374b6c83ab0dd235f46754359875221f46458359075e33da003c01f1afa31b400343af803e02a40538d7d18da47521acc3a90e2621f4441812d19161a241d781f71a122dcc00f82fb075e07dc05c84f906b215fc09991d5104638521acc04306b202c41dfca8702550ebe00f84ff1afa31b48ea813306b2010c1c589d286b349e43a895d8825b04b41ac801f004a322c41c8fb707c60c02096c04313e604b21d5c01f0afa31b40fb86e90cd10ea600f8839025a322c7db8359074f007c183c84b060104b634486e9025a1cd427785011072007c0fb8d090152010c67b83a7060e1fd4544802502ca069c1f18b31060238a21d3c1f70cb21d4c49e43a5803e18a466785b50386341c6be419d8b7e06721d1c01f0dce1ba4372852f074636dc90643a3803e58821cdc01f203a44fc13890a086ff007c4728d1b1f6d000634d80010d7d0dd664484c286e7007c44b83010802007c44b8dd686d3007c34186db0fae0f1a1b3c83700f10d761c48140840f1fe4a6a41d9803e104c452406f803e294415281d9015233dc03741d9803e294415280a903b21f241628b2125d23d22037c6d30d9a01bc422859f008e2aa20ecca51003e076415281390d2a02a45a48d3311ce33dc0658cd919f2297c27b836918d220843788611077e0b7c1c3820683b3007c3e0806f0e82211415296d50b3e02a48cb4079803e01bc5c1884500f2049c3a08567054a167c05481fe80f301c400f88410d8e07645c188350d9a2cdc054835d00f20ab4288851316420d9c3328025066a3f7c13d902a86bb1ce410b87ca83b3007c5c18c2f06023ffc13c821700ad01be10b806e80f340b413e919480e3007c5bf406f803e2e0c36982a50152076467e8de100e20e240374071803e2e0c15280a906ba297c0ec8cd906d2508c3668cfd1bc2032c06280470d8e1b6c5a483671a66210444b88350da60b7c1df96a10f96144416285130cca009403c807086d30dbc1da82df8646197413341d9803e2e0c1ae8a5f054a02a447382df06de0ed4161826719aa0b0459d865d03b2533419142df803e21045c1837306ba297c3638b491a66225c41a884505be1f2c08d856719c24a943af82d685bf007c4208b83054a02a41b986c70d9a1b6c5a48d33106a14442898b210cca0efc16f836886e71584b5742df803e2e0c1528d3316920b7c36680a911ce20d442288410ace02fc3e582c50a260c640158bb902550da600f862d119d0b7e41a86d30d8e321c1b98a392aae121a0ecc01f054a0e1c0ec8c47284501c600f8ae10fd601c40fe898305be1eec20c407180e22dba03cc01f030a0da41f1807886d3007c21b435d803e010c5c182a50d8e1b3405486db106a210401681ff0ace1f2c28885131642199452b87dc86a739c47c58f912b5e3d421a6d6cb19f90d2604f8352867b4d2419dd33d0ab10cc65c3917a82bb057456a8164865b00ec052839a85474f642d7429b8246294214cc6450a0e59ac3a242938db21912146c2c5058606fa067d6a30f1a23a2030c0612322463c3b890f080c353bc87b876b0f0643e200fc0cf003e0e34030801f301909ce32c865115163212126d0c1142e431a0ebc6550cc21cb447341c7a2c210d489f41a98b724d7209dc841203900a6014827d00623c8cba79046827313d40238ca0825b1a24374872e80cb028ca994061945a007e1c4813900c201942f2801f019e59f41a6945d07560e8c0098171264a557c09d8891025a0fec50681c71f7904ee03280cf00c25174b3e801f07464c940b8801b069a179409d84071076065c179801f080e0a8c09281a905f626e408b94a519e506a617c87ce82773d2409cc06106920192096c0cf2cfa517466c83fa80c301840968f4880c30edc0308299054604b41c4801f005204e433b813b05f60a5c051837f03ce25fa09dc0651076007c3e38065019e05fc20187fd0fe6540209cc065019e05fc547840280c301942038891025a29447a4877f2e0a0184957412d80ca20ec41783890bca04b409c813b2446101c067817f049a00a41799497017a02dc0eb81a907ba2f3c6bd41d781062ab445341a993ae507c14196cd0b9e05c4119413b825a100a09cc12d079a0192096c0651076033c0bf801f11221ff43f9845500ca224441d83890bca033c09d82fb025a0fec65f8959052e033c0bf801f005209340e395b5074a04e40a3c1fd292d04e6812902b2f161dac15b902c825b01942f280cf02fe04e4ac8812c8273179403283890276051c3ff883b0fbe007c0d4813d03220a5c09c82872a2506a62f280cf02fe04b6126812c828f033c0bf843112b2093209dc065019e05fc547413981460cf2096c06507fe0a4a032c147292e) (ReplayFast.packedGroup 6 0x82c8a08741225d013e00f8ff900ee431404e805d209608dc027947b1262249406e803b054a02a400680a0813b007c06e809d0ed200ec03b82a501523c9c86288e71ff200340158c71228209144b1912f19b2032206ec01f00ee0a948628f270e72003489c810d0a0e06b4b0c80dc835b02a400693c6813b007c03b82a5015243147938739001a027489c810d0a0e1df459c9619278d0326100820a814300b400f800d0191027600f803b00ee0a9405490c51e4e3fe4006809d2096015411b947b1262249405080c98416258c89740a1803e01dc006802c813b007c03b90c51e4e3fe439c800d014245042bd8245013901de00f8f271ff2386c70e80c91daa0534142908b0c8a25044778077227206b40f1c1eb209506b600f8e1b1c3a31d40c9c23b078a450203bc217003e0534142908b1e4e19144a389711232450403b801f1e4e0a148458b5d053105360068a508193007c7938ff9001a294406440dd81462be2064c01f050a422c04f8645128225148f4890d10be4504064820b225e1d0489c85070935032600f8285211619144a091e910be450401880c9041e01fe33e807e8193007c11c904b1c363874069837122060cbc03fc83b229501ee244859680ef1de403f40378b0a1162006c01f006e098c79381010246049c76a913900a201dc9ea914101920034120904b06860a9c15782b3211641fc12b9148801b007c01b81231daa01dc064800d005e0d547bf400d803e00dc093913902463b5403b93d52282124c1318f2700a20034080807b11fa486c29a84c318f6078c8d182b32095032690a829480ef007c01b81231daa3fe401881272272098c793810101ba0324825807721160ab41549149224a141c63a81b3126e24340044077803e00dc0918ed500620374064904b04c63c9c02881272272040404f8077224a0adcb87914880ef027c018805116d206cc31f80d5121647a44778901041a089403b832506c24a0a064c01f006e098c79381231daa01440939139020207d415382af0566422c8929149013e06cc28380c901aa41fc48582d912020a0c03b8523190610ac61d40dd803e00dc093913902463b541318f271c36387411c82472096450415382af0566422c8a480c920fe0b640694037803e00dc0f6857b229243143bd807e81b32e0c144407f9082453201bc01f00fe412c01b90c480ff0be400f82631e4e431402a9141035a24dc4868101029a422c04f80d90a0a08fc34d83d5054a011490d894b120624c4901800d16d244940c981251daa0bc43c6914d116e03740608253039a1b5c03f87670c9a0d9a06ec01f024a3b548629141047e040456680dc85e3007c8629141047e0bc462e80dc8327007c862800d2272064c3c781a8829b007c86284390299098e08d826284cf23c413342f99082064a131c01f0232064c89c8263078221048a04263823207b60c9800d035323040ea81e517da2b4a0c9c01f218a110c8a640dd991244ba019c0a31805003600f800d042e4312006c01f03da3b540d4912f04c644e42468033001a040416d81931e4e0be406e914d0f960b2421d912485f3007c76a805105b644bc89c848d0066450426187c904925d7416482bf0eae23f4892908b18fe241c04f841501a9037600f80510ed21e948a4850707ba5d7447e8905120e268c06e81d50aa9064e00f82db04c6064c00682cb0f92534c15e82a5070e32da131c01f035244bc0f68ed5020215a41d78c2f22821f0c3d584910ce243148a4824918f252144aa89e28327007c0d4912f03da3b5400680631e4e064c1d78c2f22821f0c3d582632189064e006806303da064c09541cf803e0924121914117063fe20c9c2f9032633820d4c217003e0f3c8a0804703da3b5400681f5218a09240d481cf0f920b2c35794a505920afc3ab875f06e244944fb83c320fe30e20e7c01f035207b476a83cf228243141248047001a07d40c98569023647fc99782a50c9a525c15d875f13ed06a600f81ed1daa0f3c8a090c5049200340c987690202018c03480671e4e06a42b491ff1ff200c467081cf260106a600f8ed51c3a06a47fc837b054906a68ff933f035214621e7c01f001a386c70e83fb096212841e7821929a50f3e1d783cf0f7e07b4718800c87bb007c1218ff917060a24b5e908a83db048c092801f001a07b43e494c7218a045c20b83cd85760f1a0f6c01f218a003401bc2c9078d003600f81930ed2040482583cd1daa0034897943f228200dc86281250f92045c7939465191210e4152814d8586449201bc01f006e412a006c01f20960f3476a800d0246007c8a083cd1daa43140a681171e4d0536338876907ed003600f904b079a3b540c98769020200347fc814d218a0a9411b8cfb2922082a0a6c01f006f0f340918ed4801b007c82583cd1daa07b464f9685022e0a24793908b013e015400f832508920d0c1aa83dd22063dfc0978037001a244c051814c87bb007c9f88355149e452a1e6c01f079a08f411c8241218a3fe49ea9140879b007c02981930ed20f741e6848907e644bc8ff8ff907f63b348a043fb83265aea1f9c01f0ed2040462e848d22820ebc89c43dd803e00cc018802f225e3fe45738f7e879b007c0298769020201ec48289c1079a450462e8fed084244bc7fc866f242e0d5c8a543cf803e30ba1e6c01f108230ba1e3c4392249))) (q (ReplayFast.packedGroup 6 0x284447885703ee385406a8a6301b2026c06497970d4e578c03280a31761036677486e907620ed461995d08143007c52f83b5145e525a04ec01f013a44fa028c01f1f6e3ba437481f70152385404f80510d021aa41d580c90cd2026c18b80d280a3007c7db82bd057e027c3e680a101b201447958ed9226a451c8a888932195036632585690271014600f809f1f6e0afc3e680a1057a036400f8fb7057a0afc0548e15013e1da437b90df2a4e37f47ef8f1f21f219fc0f586991d7e091c24880510d7e16a40ff8f6c81b309dc80a8e91204a40b44498f0a81931cd433481ff0fa9028609289f0813f007c06487231f6e385406a80a1013e026a064c01f0e463edc774850109f213bc38d870f003e3edc0fb8e1501aa0eec05480c9166233f40d38a87121d03263a99797129a2ad2050c3b10765027e00f87231f6e3ba427781c30a0213e427f871b0e1e028400f81c31f6e07dc05480c9034e027c05880c48193007c7db81f7015213645988753129a032406e80d9227e3ffc76c913522a21a4482840dda1be3afc7ef90e9207a1a4487c40d984ee10cc80540d5803e2b4468b40c983ee036c1608990814302fc5a683bb06c5027e00f8fb7015204ac062409dac5243a204dc01f004a323c90c812d2d35024e049801f01360924384409b803e026c11e90510f4a412204dc01f1db21e947694093803e432c81a8eb10f4a2f22027c01f009d01fe00f83011426015a02ac01f284e430c11b8ff6809f3ffc11d8aa6806b007c04d402f803e00bc7e7823d1d0100be00f823713750036bf38f488003007c0009149185e00d489282c321160b3479382c920960adc862802f001a21048a0823f0d36529c1ea4035803e10e4862802f0002452415c82b3055a3c9c825908b0366015404f814d01aa242c48488ef24060ee41278643081608b2017c01f005e431401a801f00024524017804f058a0a92027c01f009e00340009149185e1eac9e4802f09ea0b2c82580a5059a145c26c88e700fe17ac76a82a3065901fe00f804f0002452401790c509a6043c76a404f803e00bc1b290c4806b0424793402f801a294400f802f209600048a4804f1daa01fc89c810b006901fe00f82951ff200048a482ad2116003470d8e1d05723c9c03f8f3b12c644bc0c98b2680ff007c25d84af22822cb4897404f803e00048a48103006b0ae47934031891215c2017c01f00020acc8a44001809e00d400f90c506ca007c0008ed5006a4314017800d021e30f2000c01f013a412c0498059006a431403f908b0dbe00c401f802f0e7200343818c71091212bc8a0857b225e19c4000853309b20bda04ec01f1c3638740f54093803e00d403f8e1b1c3a078c39c821f05a501fe0188289003e00d4862804f0212116c793404f805e003461e4035806a00c2017c031005e00d60068076805f007c01a8f2700620034862804f1daa01440828249039e15d48a0828919de1a1cac9908b06863dfc0f7809f0c8a440c017807e809f007c0188045218a1ce4006804f068e412c11f914101b21b3a027c031001a25ac00f8195001a00c4022973f218a00d439c8e1b1c3a013c8a0823f2096017420b9594809f007c0068031008a386c70e898e806b007c0188035009e3b5203fc8ed1281013e00f800d009e431403bca510529013e00f8249047a45048258167196d00d600f803103e6003402c803f012602941968035218a01dc8a084bb003e00c401a90c5014a07cc1968077228203640274077803e003401f957702e2016404985e31c36387411f904b058e56549ec821908f616ba027c01f0062003401f957703e60cb40b880590126178c39c8e1b1c3a1a1c65b84a9096a4ec40a785cf2d6a2e04226951b2ca21f64334403585360a52018c01f1ff2013c018803500ee3b5402c801f1c36387463891410476078a03bc01f048608e403f4035803e013c064801f1ff200d476a804f0562412ca498931124a003401882ab013a01dc49c89711382422c36f869d056a4494050914d04a233248a040a1803e44bc0068a75228219cc24886c080ef13d40238d00806b007c018804f1ff2003470d8e1d023a29447bf803505620aac825908b051e0f144919301228100c600f804f1ff21ce4006913900623b5402c807701ba04740508a511efe45048d180350ce61a64980892d13821afc244848b0126010489740dd803e013c064d0c5054a007c16083c680ef007c7fc8077218a0a9411b835880ef007c7fc80a1228208ec03b40a1803e003470d8e1d0076263a03fd0c500ef0ac48254031803e3fe403b8031003e44e439c9141234619cc9f24031803e01dc01890c5009e3fe4158904b00fe0a14845407f803e08e4147892300fe51aa03bc01f006205348624031803e013c16d82a506b2007c03b804f1ff2090c89c8113006200341ad848d225e011c6494077803e0b6c1528ff9048644e43be811307520b6c050404f803e3fe47938077218a013c76a8243019244e4283877d01ba315c4a7894b23d227449de946a81bb007c86291391e4e141c0828739001a2c3cb0c80ca8193007c7938077009e3b547fc82a50192007c03b90c51e4e013c76a800d054a04e48978893228204147fc824301ba2c5441d806e81bb00343b488668193007c862824300a20274491921b28f6412c050c01f079a431204ec01f10be) (q (ReplayFast.packedGroup 6 0x337a385c01f19011c2600f8b228e07007c44f46ff803e33c2377c01f10d11b6600f8c848daf007c4134209803e0822367c01f14c11b3600f89828cbf007c32f46c9803e29e2360c01f137d1afe00f8b368d7b007c4d546a7803e2aca00bc01f002d00b600f802c80af007c02b469d803e341234cc01f1a050c0600f830082d3007c0b440ad803e02b2114c01f04511a2600f95108d0f007c48e4683803e2a5233fc01f25bd19f600f8cee8cf3007c6764677803e5ef233ac01f174519c600f8fb687fb007c1fe466f803e5be2333c01f2cc50fe600f83f88ccb007c5824399803e0e62331c01f26ed195600f96a48c87007c524463f803e4c4a31dc01f229d189600f93c08be7007cb8c45eb803e1892194c01f0651175600f91a28b73007cb4d45b5803e473a1ecc01f07b116c600f95528b5f007c65745a9803e579a2d0c01f1b5d167e00f8ca68b2f007c9cb4583803e23622bdc01f2a3115d600f8dec8aab007c6be4533803e3a32297c01f1939146e00f8d328a33007c64c4517803e4102289c01f2845141600f93f88a07007c9c944df803e486226dc01f125d135e00f91d2896f007c53544b1803e3842254c01f1f4d128600f8d848937007c6d3448f803e3692243c01f1c31121600f8e1688f3007c8244473803e3fda235c01f209d119e00f889888b3007c8914455803e449a225c01f2265112600f91348887007c842443b803e42fa21bc01f225910ce00f912a8843007c44e4413803e225a203c01f1135100e00f8f2287ff007c89d43fb803e431a1f9c01f22850fc600f915087bb007c70f43d5803e360a1e7c01f1ffd0f3600f8ffa8793007c7dd43c7803e3fc21e2c01f1d010a9600f82a48787007c6e043c1803e3d7a1dcc01f1bb90ec600f8dde875f007c70943ad803e44821d4c01f1c510dee00f8f8286cf007c87e4365803e34ba1b1c01f1a590d6e00f8dda86b3007c7114353803e38921a6c01f07910d1e00f90ae864b007c89b4319803e3b4a18bc01f21850c1e00f914485fb007c86442f9803e3b5a17bc01f20690bc600f8fce85b3007c86042c1803e3fd215cc01f1da10ad600f8f7c8547007c74b4299803e3ac214bc01f1a9d0a3e00f8f2484f3007c7824271803e0f0a132c01f210d098e00f908884af007c8484253803e41aa128c01f1d4d093e00f8f18846f007c89f422d803e451a112c01f20a1083e00f8ed8841b007c795420b803e432a103c279000107be00f81ef00023d5c1378f5e8403080435e8eba840309d413d8ea483df11cc33341ed803e386470f8ddf1a62353c4498e0e83c71bf400040cf8dfe3422030c0cf00c1066e13d819a839f02a413441ad9e3a09d47884187803e2a2c53492928193007c0038801035a064c064862b030e4af444c892910a20bec27f945710463edc00f838b070e29444f38d890895061e0038801035a1c940c980c910f2073c0038801035a13fca2b8a33035a13fca2b84f90326237417d8007100203240f18841071657641af82fd29aa007c26c80bf148e235446b8a4902463b0c516842b055e0d441a9818710b5078e27f84f9108217841c584c3097e00ecb53834c839f070c2bf81cf07c1076600f9137213609c480b41cf838604cc2d8835e8377007c0d28423079106b600f81bb099e0a94003880125be06b456596fb0b9650aa0ddc01f054a03240dd812714a106ee00f862b000e200444e92df2cc60a940c980c90eba11340238acb14a202e408c96fb05f65c145c388d72c9e279a0c9c01f15da001a09cc4cf2c71001e0c98139000e09920a7c01f03b22632003c0070325051e0b8802a800f007c00380c9028e0a94093875d029e215c206800110821e04452414f803e051c3158dc2828f007c0038769004a05fc0648725110621e427c84ff028e35f46368a4907c2053c52388d511ae2104a9e41478ed2220c27784f910f21c94003802502fe0324091811907c6051c31a93db2856291c2de814f07c1051e00f84f9110605fc0dd81cf11ae3fd489e8147065e30fca66969f21fd073e27f84f9300106ee27f84f9017202fc198814711ae0fb42f084c114d230d418c861a828f007c0a38ff48327009406483e30071001e0c9801f000e04e406482a50e3e06ce00f82971f6d001e0128139019218ac0d6871f110621e40c9800703660b9417d41b3803e260c84797a1075906b600f82a5032729440644167803e13e41524165803e294415241398192249c46e8138829f007c2d88133065104e600f83071f6d00e600f8038825b4f640fa8b67099104360fc83f08193007c096872b25be043406480c30176030452f81f9027105360518bac825b20e400f872b0e6e043406180bb018204b409ccf49170e06ea096c01f1f5a05fa086c01f0e56043439b80c1054a0ad4103410d821a007c39580c1054a007c39594d510724b7c47c40dd890a173c03386b481930324089801f02fe2f6c06181650ffe0374642411d8f46028c58c411387161422086c0c11e91037642a860102ca49e42ef846702ea2bd4545407d848201f2064c72b0182032206cc01f1076210444b40c9803e0a947a480a1a99a0ad49ec409d803e034c1c3837706e234144a44051803e014404f8fb719f62a1406585a11dd1026ea908a8680cb007c04f8fb70dd21a0439a8ee900a21e743d9809d019602a40ff8cfb150a) (ReplayFast.packedGroup 6 0x25c35b883312221d0c01f827f80aa0bdc12284a884af17f40d28c6a82d320e43bf41058c86145c249879101ad034e68482a48007085c069825900fe0a943cf8597108620e43d887b7013e238c4638025071a0edc08294050322063c169865f05065314b2085230cb2089c18f8ab12866023c0b4848707ba12841e18003076105a62818d1102bb028ca954105842e034c12c807f054a1e7c2cb838d108620e40bf87e70f621edc47188c7004a057414f8a0706b2507c0b48f490256187c163857f02e209fa069c07f11c6085c082820d020a034c03f88e31292085c54c8839071206443bf94970862311c343895312221992106c949108205760569496820b027c08280d2800709140014105953201fc47180a302fe04143db895b039201f2082c17301e21794082940501d6465c0cb4105842e0a940b980f1153201fc4718949118e028c012817f299a5c14a6e81bf03320aec0828035150e4f1a082cbbd029a0f9409740d380fe027c4638025145a5354075972d299a0c6c32f8dd5232e21fc93c409f8182535406082170e46030c152809f067e3d2204fc0c11e9201fc10b872301860a9412c817f17b605d44208389051a0c6c3e484f5107205743bf407f842e2a64012817f020a083436380d3013e0a94165825704b203044a4807f0146072453142cb874e206204fc723074e027a0e5c37b0672188a069c0a301a501fe180807e81a7083436386d3020a085c54c802502fe034c5d78bb1177a298c4d886150ab220644e189c504ae27bc4a1829f177636ec27d83cf025e1f7c19c838909be49ec1bd40d3841a1b1c0828217153200940bf82cb04ae072c06987d1182e0f9c03f41cb804a1b4c54c850318163034466807e81a705fc082820d0d8e085c16582570da62a6401280d32e46072c5b18a8529a620ec16740d382fe041410686c7042e0b2c12b802515322d8c03f894907ce16bc61587b30a7a407419a883b231101fe397807f0752089441d80d3059f0dc426f42cb804a0f8c16e8056859320ec3b14257842e0e0c36b825d0ce908360828217004a083440c83e3060108361068383004a095c391871d02fe1f9c37b8a9901461f4c1f38c170f5e30ac4f4861507ce25240bf85e50712211c5f7850f0592140c29e85590bae2714ae789950bd10b261b5863902e61bfc4d78a6e853f028c6d84257841a1c8c082821700ae1f7418083cf048a298c148825700060fc43ac87a1046e028c499420d820a0a7c180820c853f041410b817f054a1f1c3a9874d0cea212c124c2591291083e1fc83c0800719cc92189dd13be47dc492948900064c02106c22d079e19cc10b820b0ed20a943e382bf058a08941fb820c820b4e9c10b8cb70f8e05fc3a9874d0cea2a645b19215042e4e9c65b87c70ea61da40bf874d0cea0a2433c8045043619443e792170cd604144a4820f071e26d401282cb05920a7c45d8dbd04920e3214fd215042e4e9c65b87c70ea61da40bf874d0cea0a2433c8045043619443e792170cd604144a4820f136a0a7c40f841d06290a7e3b48217242a4e9c65b87c702fe1d4c3a68675051219e4022821b0cd61f3c90b810512920e3c16482cb0ca2083c3ac8025071a0a7c21182498492525a164d0f720f60b2487d42cba14a463c8c982c9aca621c46d44249847e09248338ea3066e06447a9429f871a2524010801b042e0b3c08d83b701fd083e164869d06e229cc11a410586020d4c1d4805700021c2c3ee84490dba0a7c11281eb0596083c1068249020a5d6a14fc69b047e0a7a281c3e7181501e603c806e88530afc15243f9866a0ccc7cf43c1a05e0f3c19b8f4a86b315f432c8a3513ad0c0e4208502825f028c5d5403784a60a6418b87c90ad2046c8ff824f08764854686834319a20bf41a383c1025e00da17ac5830ea2141c17a422394a6150c525422182ea48aa019c5430a9200ca0c4c8d70146302460e8531118101f65318221085e30b40388b3d17f610a40a08969145625ec20494d515fa06c441086b100fa0622110d4d5167a2fec9ec8b7d028207161c5819f804a0c6c1fc418980e223243198a8314fe0e3c427840f10462bf4075972d2cbe050460d8189135203045118a25182649dc4a189650996209c5ad838d02d60714b34893f18561c14310822304420c0c43a8359041a26dc38086f9033e26f2413d1010716066449a802490470e3c10b82e900ae1c141f483d1070632d4012482197f623041c5802507a215dc1ae407d91c61c12029c05300f9140e281883b0d962a2c23341458a4a051240cc05103351fe606480ca840f193cb69419b8ff2066c10383ce8337066cac147f980ae066c87b47f3835a093a139c75522fa1e0c8c1401f803e09ca126c01f0499035e00f80d68c7b007c31e41c7803e071a376c01f0dd9113e00f844e83af007c0eb4623803e188a3eec01f154d1f6e00f8fac8fb3007c4734775803e1dd2324c01f0c911f5600f898c8f77007c4c3479d803e382a3c8c01f14b11e3600f8b488f17007c3c54773803e1dca3c3c01f2bc9169e00f85a687eb007c1fa477f803e297a288c01f0a211dee00f8e088093007c0244779803e27aa3b1c01f10d50bd600f82f48ebb007c6f04751803e1d723a5c01f1c5d1d1600f8b8a8e6f007c39b473d803e4a4a39ac01f19d11cbe00f8d168e37007c6364719803e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac5c892b1036d018e03194d483a7070449082ed03a62fb20f5c1eb05b1018e056803500c62bda0f5c3b107720164638831703d609fa160c2d902220a6215cca5105390a4e08a810f0571035e0048d67022e046408d8293029a192c06b91e30d520eca149c29305810ece01a812e8583045c08d98008527046408b8d67008e094c097803500c6534c5b382c7071214a2129cd6704a900266b387b10f720024129811704ab02b40974253801202943dc87b11ace0704129811502220ee41d88317053200ec3f780592a12178c097827f03ea063caca825526760862129c7b90f6e094c16c42798212100a004c79f0f621edc3dc800904a709e409740099ace0bc41dc83b105b2093c18b810b03825ed4095812f04fe07d402e80091dd20a440548cfb25d22ab41d988a714590026127810b07f6141c3b48253052646c40fe89f9004a243400481b1159509e63db87b10f3e359c16d80ad04f209141928115078a070213cc2db0f62359c05687b70f3e0b041e68473022a070408b827905ba0a4414983c8878b359c091812f00aa1da408b8125048a0fcc192828f08f2141c02e82dd08720a4422c826306ee191436f8235128e1a5cb6743bf85b20c5c245843a87771dc43b58316875f10ec52290dc861f130c06b814c85f715a40a642a3a99a31ba0fdc29514a2322409381231ace130c0a680d703f60a8c246917304ea425c154843522ad0a8e14a8c8914a2048c09384c3029a035c6b3917904ea426c15484350a3907ee14a8c8914a2048c09384c3029a035c6b38779055210d476f41c98922053201ec03d1c560e4c1d741c588f605320e0c1c101462bf40e485950aba2ddc151826b004a07ec0e2841883f7028ca6741c583820f440518b03071207ea0e0cf49038a07042ae41c5a9aa0bec009842f07120e3c05181c515e10bee0518a312ff107ee0fd8af085eb149c29f835284d7047c5e3426981462e6a128c44304ca1234245825104c6327c3d881ae823f23043da8269118649f417d404985f6028c134826b17fa012437583d7023e2fb401c404991ba01241e9803884d72304051826917420bec94e87b484d30754460426781462d52115c0a3184106be09182a483271e743c883c504d609420b4c1f503e605964eb812e816716c48c4401589fe085c18784f51912005405987c9029f21043e540b3854a029cc058b20802b0c3c0b2812f042e3224152801501660b140c940b3842e322418780b302ca005415281af029e144c0978169022e0af421a8034832717f4307804707de0a9405386030a222c8415f81a7155a2a1c4eb950f00f22764b6e4169842e322418784f502ca0054053816902660efa0b4c7cb02d2069c1df4169af0605a20a7c2a50c1a180c30485fd07762ada00ac4ff03e607dc0c983f9002a008c0fa80b3061e183427a8b630d7e1efc3d6822b04d2148417a814f153902ce10b830f0c1e0fe464484ff054a13d413380b30eae58aa1fcc4ff0fb1099e3a4931c816702cc3ab826687e3070c42543e58bc25bf2187c4f509fe0f940b280b919120c3c10b82a50db61d4c1f8430f991213f427f80b909ea1a3c342845f042e05343008607054a1c0c341820914aa0de437884930efe1d74419884317720c3a0b2cc8909fe011c0b2802c87e31b1c3e4416589fe011c8e5816487cb0f941f883f78af205248fe43f189fe085c3c643e589da13f430881c3004a330c09781fd07c612821efc38911e50f76047814c820b04141eac4c302990f0e62384310ddd0eb60518bf6874f17e4305840686d704dc098816886a74d6c0a6433991ea0502180cb9701950816039812e8383109c102417d9cce0c040be927d023d05f6bfb818900e20dac180835301460534217927d01d60c6c0be8c1b16b6070439c83a6838322e4be2417d885e21942eb8617289a27144a183392f8a21240be84012c6505f6075842f2f8a183c0e0817d27b20bcc2348aae8673185c39c8338874f12f4097436b884e4f7c075830196fa53541a9830106b30f9c4ab43019036028c1ac8af106020d942ae430186020d4c0518afd0c2e05341b58a9b15fe49844e7897b0816204c097436b814619b457e435990360d641b2c4270be65f9c162935e86b3028c0f38beb029a2b7c0f0840b16b62a6c460854d103610bc2cd857107590d4e1a980a3261a30aa1a9c0a303ca079c9868b5f24fa2c0219cc9f5025d0b2e37d8000829b053426681e70a710536051814d181a14e40f281d516a649f426e414d8a720794165814d01462d4c60488e3059d0b2e16580a317e62d4c1c5880907122f8c0fdc577025d053603882cb01460534012833916a6028c5f98547114214e40ea81c909ba0e240fd8be28673079429c431b85d604ba18ac3df00010b3e1c5807e859714e40ea8b3d09b9053629c80a302990a8e471807e829b0e2c69b412f829a04bc0518a63292e079cb968aea829b028c53187210146298c165814d05462ef44d8896903aa2e345119277081e213c0f3882715d50b2e59e94968547028c531872114c6028c0ea8b8d24fa190214fd2e91dd108feb268298807f01cc3e18489059601cc3e184890c7208fc01f848f053e0a8a01fc4890f8601cc31c803f06ca20cc42184890c720b3c20d8226859f18e43af96cd2d5232a201fc245053e550c01f83d4859718e41dc8299053f) (q (ReplayFast.packedGroup 6 0xad215cc2a50152032c0ff80cd023628ec8bd8a2c842b01b40f6829b02de1b4c26185690ac6032a0b7c14d092220ec10440d983da0a9405487470fc20ae40a6816f0536124406c820882df08549a6816e85730a9405487470572011c17b80cc857301b415c8379070a03642614385854a02a40ff80cb023620041af83b527be2b2a1bcc2a501520bfe3a382f7900205ba16fd4491e910ae615c82a4858305342488208857302a43a3880102de07fc672835f070e0b7a15ac07105690a6e2bd827b05350ad6472819a853715ec13b90108533124c2458ee704ea3aa214bc0a3163d0a4e42581ec851f172c2dd8c89193e12fa13fc447029909e600a80c08217042c0004265a1b21244870425381462f820cac0a9032909461518a2c849f239401c42418e66337454583a4845313140a6421d8bfe070c10e422180020b64381826f2876099210ac04723fe09020f6c009007107ae004820a832b0de43a388e482df18ac210410782fa041a096c8890071047634087b30aca5b6208ac56302990446428842082170eec1fd878307e5035e1ab8a92818f5f144724093879e10fc7ef407d8f621a040b74037806e1e243b783fa806f0b643b883fe80130884004403582e60a8a004c035001200dc03e803f8716000a004c035001200dc144803f071619f201fc035051200fc05b80c1025e094c00487d9006e01f404980c7023615a43d5859f05a6105c0f6828301ae00ac0ba85e5071620cc0cb898b2825035e00d857f02e21794aca40c78c3e0c3c97c933e812700d403e803f00120bfc14480b7018204bc12987d9020200dc3b48117024a023c0418a870f9205342cf857f02e2357c1df85e50712529441985cf052e121ca32849a806b00fc097825300121f6401b807d000200d45c182151912024c092808f029a0efc13782510152026c0674093807e04bc12980350d4219346448215170600dc03e830f02361eac2b3838519c250ec6fd4035807e04bc129807d00120a9405480cd0ace00d403e8009025e00fc12982a5015203342b38093006e1f643c6851b080a2a1c0b88195276220c46cc4093854a015415f87c880c70a6415a403f80fa085c01b8f4902e6018c01d81c100fa00243ec8095278e00fc196950927b2158c04986d3064a045418b4093aa12158c35b891e807f05cc09781c10546021c0a680930f7a00fc06b4093812609e416c4093822a042c1274063806e018c02189e118bd018e09781c1006e01f47a4811d02e6025406380c503d608a404987bd00c5024e03e812f04520024463812d01261f2427a82e9022104b6163812c84531efc14a82b10fa907ae0e082170451025600c80a5054500de01b94d480c70a4c160403783d601f4004812f04421f641298037016e09fca1d8063023615a42b087ab145a18e45c381b9106618244218ca905a5018e097822104a600dc00487d900fa231c04a8a2d0f922a44031828e853310dc2c28306851f024c163812a80c720cc4218062812b09fc097822104a600dc00487d9196e02540958a2d01ca3474557409583d609fca1d822100fa1e9409782530da6358c04a427f80fa0a3c3de827e851f04bc1108253006e02dc00487d9015a015451687ef00ba2e1c151427f825e08840048253006e0a9401a883f0fb228b44198062806b00d415e812a84a701f4004803b008a02b401a82a50f7a0af4bda4037801207ac110825319c21f64097807d019a060405482a5242a1dec5c181c3145a0a8c2dd85cb0b9a09fc09287ab05ba00da13fd7dd097e2f0a129cc89008e09062d982a48443085c03e41eb80fa0024a6a80c1017202fc2b38a2d002a2e046a181eb02461efc18741eb825e1f641528b870372116c15e803482230a6421d811105b2158c3de814d09220c5a06bc31702120a3a03ec0a301ae3d2406b81c103ce01f206bc0090002047c4208221025e094c06b8241063207ac18b42418f060a6412082f681af002400082b9025e088442188330c7a046c05680450fb2035c13f829a857312143c183b8853704bc14d8377099228b214dc38d0506070c26296cd029a1abc35d83f30ee20c5a13fc0451912485c1fb80b7070e28b4141892a84a7000411081270baa0c3c29a82b30fa9035e00480010442179406b83890f061aec0a68253024e131c26182830a6a1922129c5e5015a0a64022838b04825a2414182f684430494091863c81af17940048319071220cc06b838b008a121c242921504360a5432683172d9a07ae11e847881af121c24280ad0faa049c11094a50ba9018e08b94cd007618e405b8aaf170e16945dc40099082002403182528013018c004829d057228840938841061e192c71684ff20ee176cab485c310f233d2031c06305360a72031c0d729aa035c03180091ace04940f580c1025e047c1708841049a015435794c529ba28b202ac05504fe11e2111c833177107ae6b38009007606dc08f812f01ae018c175812505b2047c51681d30f46079411141d3a99a02dc092803b155e2e1c042805f037255440c441b796ea033451087330aaa1c6c43c919e81af04bc01d80090352035c092808f029a192c42082eb077d035e09780630012359c0e08f4903a65c1412781a52e12042c774816705b1018e0048d6701ae0ae409780630fde542422d94050bc61c5c3948f4903a606a408e81730772) (ReplayFast.packedGroup 6 0x5e6376853282df0d541a181ef0e9616145fc415f814630ac0f381c103aa1b0c0f28b5f00e25cb493e83b717de1ebc5ff82870e2a25a45119277104d05167e6832b05e104d61938455078e0cbc1b3402f84ba00ba098c3e303d9042603883c1041e072a04ec10f02063c7a03fc8e30132200403f409991c6104c1c18071042e359c40c406f82023d22034c5e30299010e874843f046d00be32786570cc214440e48109008600bc03482d305aa5e1c0378495024a18dc45a88432d9a547c516406f8a2201a4169865703925314084812b00d30a9401786e50a22074c0348165058e5f12034c64f0cae19840178069021203ac15281d30cba2e245328bbf008621047019353145901a601781090cba198432b82a500d202940e9811b03da01bc5cb870d019a100402393830f620412037c2a500d2042408d86430a2207b407380ef005e072432e86610cae047c3ba851729a60b44212809d080101a6152864f0cae0eac017863703921b9428882d305aa5e1c212806900e219c451083e1233e06ac00d823480d300bc32e86610cae0a945cb870d036500be084802f023e01bc03482a50dce144432e86610cae193c097807101321b54a7b8131177e29945578b3511ca358c00290e904864072098c2a506fe190c04eca691669026603885110cba198432b82a51612239453286430eea145a017c1c90a2219743308657054a1c445cb8ce1025e08d416983fd03a600bc0c981650cde08f43d884411fbd01be08481c90a22195c15284f902360b4c10485110212046c16982a509f2072432e86610cae01bc0a28a6480df0424288811b05a60a9427c806900860724373865d0cc2228c55780bd016e019c07a856b29fa28b41c6980b03720c8c2f0860906be20bc04c406980860a9437286e70cba198432b801b002615fc09881351a3601a40dd8745155a0c44037920d11ca35cc57783a906663722037c01b0cae07242888dfb054a140403486610cae197409881d30c5a4be4c054069854a195c330865d026204d4084811f039214440378501013a10c462382d5023603bc68d8068813b004c00d8179013901be2bf81c9054a1b94373806f086218e49e5406f854a04d432b86610cba04c408481c90a220b5408d80ef01d6311c03741358cba198432b8711172e3392098ca6514d23392037c11f1a360854034c8e5166a4582021c661054a195c034806f0036010c37281350e8a04c408481c90a22027421895de813b03ac151406f8cae198432e82a500d204cc2bf86e50c6e47546728b8914ca1b9c308801b008604d43a2862d02a616340b780092fb501a602181090a22198432b864f054a02c456e806f0c6e1094bc38069018213fc0b3850101720eac0d584d080d3195c330865d0a220724021810901620b4c037809d03662abc03480670c6e010c40d898b02be0e2ca0941b3854a1b94b218732813b0a945328a69028901be02182a50cba198432b806f0e1a299453481b7036501be08482150a22010c330810901620b4c15286e700de09e43998aaf016e03d40348d631a362b740e4865d0cae193c472824f2b0212dc297812b0c1215acc05809d0716125c26f802484f30a9437280430cc2072432e871119c255fc3a2406f82120854038806e842b0a94060870f06fd01be28880430cc2042405882d30392195c152806f04131c440a2cce1046901be02181c9021214443308add086218e405882d3043e102415286e70dee047c1bf88e5155e02dc6b1806901ea093c59a816f0e0a0e2c05194290af20274584814508a20ce4a9284e1132626544b089c5256601ba0f4c3290049042615282150cc2197432b85530dca144408487171e920dfc21797c482130a9410a86610cba195c2a986e50a22042447289db2f890426152821500e207043738511041254fc0f481088413072410482a50cc201c437285110c9e074c1638bc504f206ec7a4427983820a1c771810f21ad08260388208842b1974330865706021c42104c2a50a220b4c0e98a85025d0426799810921d1074ea02845b0e2d07262888597054a0e1c0b781ec82fb3becbc6902482df19743308657081a29944a4414f81462d1a037c0a3281a5492036c00d018202f415280a90fb20494a02838b00de047c038806d1372053c5168b871b720a8c2fe860f010a05f432a8d1521d1053e037800d018250143ec81d3159501b61c5800d054a02a405e87d900d90366557809ba99a28b203cc67f1b7228b2037c06f0716003409282a5017a1f640a780a900d901be1c5800d024a0a9405480bd0fb21f24036ca2d170e0a32006c2a501521f64006875d007633ec666845b19fa01b413c8b811b722b2a036c00d0eba0a940548cfd08b6333467d87d9023e01b44dc85111a12360404d8a2c80db01c4420819a801b01b400682a50152011c06684f5005a09e408f8079042a01ba03cc2a502ca0afc4dc406f801a0a940548047019a13d4381802d04f2047c097806f04121e04383406f90820dcc0cd400d83da036420082a502de01e40378f4905ee0ad400688311d0d01e60b780d900f201c40cd8841001b01b40f6829b041200340e4407980da07b414d807916960b0210ac071106e066a0b7c0d900da07b414d816f042a20ec00642f7856a0d947a442b9834a3d22006c1ed08020a940b293dd09860ae42b282bd001a))) (q (ReplayFast.packedGroup 6 0x2b2a05fc1ef029900ce024800b01560a94022807d019a05540dd8033270e2cd2058c2a5016207b205cc0ab0092002c03886c0815700a4024811880fb02ac2b28049001601f40068107159502c65c18c4c815701240d9407d80fa01240058029054a32fc1ec840d03d901f605c8747009200a4203802507c60022024c00b0052041403e81250076116c05580b90e3e1c4c05884e50e8e0cc46b380bf009215fc0d38a5b23aa15d43b681888093012405c845b024a04140058a47150e04bc46a808500ba0b840a686bb071a107418682d703124ae40e782d8817f00a4082807d015602c405c87471ace1394277871f024a002c05f8a4711aa021402e80db10824af206dc12f031232aa05fc1c30afe069c06d8a3c816305e4055c07d007603345ba8d67001600a42aa871b233e21e4055407d80fe01f4058943b0152338427286e900165b6466e868102ca0ef4c0540b1820a01f4054874709ca07b400584f9017e04ac058857f034e0fc48ea41058352338a03ec07d0c96002c08e81310e3e01c4066804510321ec43db8104826305e4038811d00fa053400580cd008a19c4420811f03da002c0f78ec4823b002c00880b900fe359c0db80ab80e219c203ec00b00fa13fc71680470d16338c0668b750156029cbee8569048101f60148071001604c4340813b03ee02a437484e5023a04ac15e80e71ace04bc5428da300fa13bc1f68ba7166104ee0988b8300e2002c33880c90f6205ba098c4c309f215a466e811b27ba002c0b48071026204ec43c8a8b0d1a19c209dc4f90ad2337401481d9029204ea0eccce10236002c01481650aaa1c6c6758cdb147628b4a6e82348263130c27c93dd01522dd414f81ff0261073e80b827721c104e6321851709160efcbd38fd2815f13ccafb4077a2fe12448b8405189ea48b2005c21700a202bc09c800b019216b43a8400b80a202bc09c81cf001607ec0ec814d041201da0fdd09b22f209d4192400b83b2002c0938570839f04e40578051039e4f5406485ac83b3294409c80af00a20764093875102460dd20ecc139015e014409381cfa7aa1d4209cc0af027205e66b380c8827300a409c83cb194a33743468a8b027505be6528029060504ee02293a7038633aa09cc051087a02bc370813b10f2329466e8029027205e41d186090c0633ac0238303098504ee057805100e210f41cd413994a2047c0b7812e815f02bc09c82ab055200a47a4863927be06f430c85c10d5902be09381d3025e0a9c02881cf024e01c40e9812f023e04e437b82a9054e014416d86b70f3627fc49d813b015e28b412581fd0716372209dc13b0472210482f41cf839e0d420e9cd670271064e4008cbe827300a408cc0a90e8e074a04ac85111ba119a005ca51025e0464008819300a2048c093804502720a9c04a800b06a104e608c804514a2049c097811f032601443a88cdd027205be8f1814d0d76076209cc0ef0abe05ba005c7470052081c00581390841046610a8193023229440a68051023e04bc35d81fb19ba478c0ecc43d1ace07620fdc051024e1d445c181fa842b064c5289387019904660c9863500520464302860b19d5083e1a58cb08413047c0f7c6bb025d04660c985ad0231074e20388390841072e12b8f488327064c2ad8a508327133c0148119019229446448dd282330ab4155852080a301440a68119038215342a582171181046608c821700a200cc08f41398052064a08cc05102720ab410b8527023258640c441398a4e04e43d380c883271d1c41b840682731c940d4821700a2149c0c98a8b023204e40c441c987a607b20e3cbc1099e58fa0c9c193042e014429381891782133c2de81190a3d064e306821700a2149c6b380c9055a55540c4405194a201440c981c708fa0fb4365881d1912032415687e883270144b1b8217009207b40c983131095071e293805114a206a453481b381721e9c0f680c905fe212a0d4c1f303ee03220c9c3e90a6e0f4c1d64179adb2002cbfd416f88f646dc3298cca812b0aac15691b680a329440148217023e2cd42938051262a46dc30682b7037a1db498a860d0c16181423d8635117a4cd2028c217023e03bc59a40298bf218ac014819302f205bc315802900a218a499f81a9036600ec0c981f30a4e03340e3814d011e0a3c04a8a2c838f18ac0148193091200cc0ddc07f023d06ce29381ed09860534a1d8299189906a65c18050832718ac065416f9ace0146014852700e218ac2fc819300a2066c15280cb19f604ac0b7807f035101460c980290a4e01c4315888900a219c40658cfb023e4c3c59a4193805218ac2fc80cb02f3085c08f8b350066046498a4033829a00cc29f8b2a82df2cd416280ed05ea34420aac2210e0650ec0bc827b0a6504c651d8a2c805318ac06586290c5633946708c9700fe047c0988127024604640aa8029267e4f54261814d025e1aec0fd402983da0f8c3a8843501520ab4015804722de0aa415380052006457c014915c82ab04c409380711112071c6b382a9073504c603f811f05ca028c03886290c5604c4444888f1c5a43a402b843502360f8c1e990d7004a0554a1d834306aa1d2c6858bf882ab01c4338829f16ea3ba41da8a2d02aa0d7a098c131001a0a4a098c07f023e0b9405180710c5218ac99f943b0d820ebc442844f026207b401283d302dd) (q (ReplayFast.packedGroup 6 0x2b7c0f38adf03ba07940838173058907760518bf915be02e40f2810705be057c0ee82e18716301216fcadf03ca041c09782db0c1e028c5fc82c70c261744038807f04d6204c175897913960b7c3178207157d0b7e00582791072015a16dc17301d606e2162c42f05890b56145812a858f102456f81e5020e05cc0f382c581d606fa160c11d03b10af60e2852284d7310c13542b9829a542c0e942b597720242156c1c50a3d040608085d2853f04046144031820200c2062c101018902460808090853704042b740ff820203fa14cc101068107060808a50825704ac0e041af835e07020d6c1ad0381022e04581c0851f0bec0e04085810a0702145c3dd0381030606081c084f30bcc0e042778ac2070208dc11b0381048609081c0824f049c0e0412982520702091c1230381049609281c081df03bc0e040eb81d6070208bc1170381039607281c081cf039c0e040e981d20702076c0ed0381037e06f81c0816f02dc0e040bd817a0702041c0830381022604481c081c7038c0e040e181c2070213ac19110d901963d8806484df102c49a421d919a1872100c5f5043906a610081ec830f06a40c342658b521b3a00bc00b002d0146023805084c71a9414540cf819e0a2200fc00b003d0976009833e84af002c439424b80162992121c00b0cb509060058cba847b002c660422180161cda10ac1fd0e79083e00584008413002c399420780161b620ffc00b19fd04360f9810c83fb002c39541fb891211c20f4c48908d90536263814c83b312fc0a641d3898205320e7c4650299072e2ab814c838f12b40a641bb895e05320dbc45d029906ce230814c835f15940a641ad8abe0532045c08b0299069e253814c834b128c0a6419b893e05320cac6d30299064e231814c8313117c0a641818d9605320bcc6d1029905be252814c82d312d40a64155897605320a4c4ab029904ee25c814c810b02140a64087810e0532046c08d029904c62ed814c823f11fc0a6411d88fa053208cc5e1029904460518be4821f028c5fa410781462d42082c0a316ad036e0518be681b3028c60c40d581462d82065c0a317e102e60518c00816b028c52140b1814629b204dc0a314ed025e1f581ec80ef01dc779408f8dc62c5c123872680f3182c30680b5069901b62de9596808301fc0af4033801618ac3958110805b0134349933f286a035c90b402980162a2c5328420804318f4000401d808200740108693267e50d49328ac880430104010925d0d1e48c49164021803a0104010926508da002c583808f0d3219fc2c84021803a0084014808f278d00a6014801c804300740108029943246f2010c01d0322002c0208021003a16749168651004a0ca4190831f06de215c2f5401d8082002c014802d003a00cc916846d0ca21a3c03696cb02c206bc18281e880db53540bf80850056045c04d4033803a05fc0168041001600cc05b811700da4c1404280d880db05fc02080788067007497b90452461007601680290082002c00e846f237a1af442b804108de193c4b78097035e1d3c036401d805a00a402084b3003a17dc31487870386002c019401d8966070c01680290082002c00e922d0f0e202c2108607006720cc50a82f300d9007601687e10f8a16642bc84b3038600a4005801d010a06bc0fb8aae803b2154020801d016100b6014943f160e5cec257802d00665352058cb911429007600e92f68067002c1c1811f025e02c40fa858b05e600ca058c0850f8a002c55740339956150c3d1402dae76128c0208b070ffe05fc2ed857900160e3456c93fb125628b2014c0410d2650d499f80d7069d002e05c800b016200ec019802d019600a4058866711c6002c05c8033032610841ec819501aa0e241e1817319a5035601994d481a73134000831704de098a065c0b10172002c2098029080e215442b93f101a502c605c80330bce05e405840bf993e05240a682e30c12181c6f28deb091623da05cc0b90066002c0148071017e19c438c819b01aa032c27782de817f02e403f81ed0066002c01480bf10ae036c08280cb09b206a439284f909fe13bc03e810707e22cc41f086a90d46219c6bd89cd122e37ac6d086911bed041e05c80db006602fc06580c910ae182430181ca820b00cc38980ca81b702fc42b80b90066002c014878d054a146c06d86f30572184206dc0b900160a9405480bf00520f6442b807f0066036c1528f4902ca069421182bd0379036e1528655104a109415c8368817f02e400580bf03da003420640bf817200cc77487f8817300cc0658045017201fc0f680330016074c90a81c3017e21e427c80c519260f6c05381c70292062452640bf83a6002c0f682010066070408781d3001607b41008045006607040818c93035902e602287351ace1f6a058c033019502ae03888188093130c0a680490156099475b40ab8916124c75a4049898601240a6407d898605340f6807d039e02ac2468eb904ee3a22055cdd921b501f6261814d03da01f405584931aee0992055cdcb03d901f62458491000901268708eb9091a436a019c00b009201f405582a5008a33840f680b1081a0d5401940b180160a943ec802910ae0f6410787448067002c02480ab0066049405886b703da02e4152804500fa0604670877b0fb200a420681c319d621dcafc933f00fe047c05f93dd0546) (ReplayFast.packedGroup 6 0x98c06b85430ee61c1218ec15f04d61bec18e854303ca0b6406a834307ae198c058431d838607cc47f881b063a2cd40e280ed0a1a262a18ec2d921c60d0c06b870504c61d2a18cc217145a0a3c18bc0eb016e5334095808500550b96ac8834b25fd0396516852901ca1322142c4990b461272140d0eb04cb0c5c43890ee81cb03943cb425387160242121c54f0a762cba11fc23f1d7508f605480c4842b085c13542078f8609aa051c0a30fc507e60518b4483c7028c6e241df814631820dbc0a3083d061e051952482c7028c5f44151814629ea0a2c0a316b503c60518c268143028417240cf849a0c943bb83fe8193239408c88ae814302841ca407f83f207dc2d480b1073201fc050c3930722420203fc1f903ee16a40588395073100de05080b0805300a41358007006e01ee0af884b03c500de014826b000e00940af807b006e1a8c1f38020806f001c0af8025005209ac1f3803680f7030403d8841103a0304061807b00520a14097800702be0094326821b04d6196403f811d02320b040a681b7101e04fc633942f065203241c48087063a03c447240c98cb21934003817f071a2ccc472407f8d7615340398e4322f20c9480b8e41000a21c4199810122fa3e440b18bb880f700a4097800702be19341358659103a01fc03d880f108e0464038809880f701c404c81b700f5026635d854d22fd01fe0c0854d00e220ec0594029842e00a203dc11d006704640ec40298c9a1b1c17886af004a001c540815f025e0f9c02a400780fe001a00fc00b04c9006e7988f2d0ed63cba003c01f005204bc012801b04d618ac0fe800b01820bb4019820707ea113490b8007050a21043aa8021066a0512019c01f107200a600d81fd001605fc10a841310aa11343ff87fd1102030ca09807b02c20f945c881710681007e012801b00e207f4005817f2462007c10a841310aa11343fe9213110202ec06183e5172216e419b81fb0681007e0128029001603040bf8839003e090c1ef831c8053006c0fe8839040e0ca490b844c8037002c019807f0512054404c802900361ffc30d87fd02c220e410a81870c0e180440e80c92ebe00c408e40c989025d7a04cc0290036009403888390b7100a601980290486033a014c01b03fa104c0128099035e04bc08a826b05da077c06486b704a6046410386010c0e05fc00f862b00160ca427a816101861a5456183890052089c68c41df8066002c1424099825e07f420980330036002c198809904d60304097802500e60bb4064828106521eec0c882988193210411e40338192077c02280330036002cb4180c1052a00940978331047a0bb4197423d862e43bc19590b4806703240199213048500ce05881150396077c019820710aa00940fe80c9008a09ac005821b2d0619343b3829507a2042a0efc839019207f490984128037006c190823d236a04dc10a88550c561a9c0ef81fd02fe0c6440f867506830474633433f9056173a19bc17f026e05eca2e41df8632006c005817f066e181c42b88552cfa46d409b80c100fe00c40ef8880866f0854190c83900350c6600585e50a11006e0bf801f04860c7400d83df035d006e31581fd07ea05fc00f82430642004c00d81fd08262104012800b025e0304080807306620c6477c83371ce50cc635d832f80fe09aa193c4d7060e3e6c1999022863f023418f4265850a0a540644037806e000207bc0b104b20a92078c42504c90286211869c80d702840b980f1085600ac07b82af010e047c035431f810e00aa18dc25901610c4e2fc860b0841090612080b0861b04740a643058b2603fa181c4f311590c0603087c704d50bfe2dd85cb03b10bee076812a85ef13fc15242f581525202179cbb91afd05de01d817702f6024405b427784ee09aa178c9b90f9209aa172c27101610b8ead9826a85c3065413542c183020b02163c1d9003a0532020c0712c760102058cadf03ca02c2162c0eb29b909d602e8100820f0bb409740b18162041a129c1b728ad08865dc85cf02020692101c28f07a90776147826a836b1d6413540b181620e24129415180160302087c72304d503d6041808902e603ac15140df81be0a8a05cc68f03f502c656f81e705c6041c05c80b107162522058cadf12ea03d405180b117f202e456f807103aa34ec0b98151021e055c5028587066e0b820abc0690516065a0a8cadf03aa34ec0a882db1072088207acadf0172083c0f28107018203d20a8c1fd0cfe0b6a07acadf1302028c0588bf9021e02e41c580f500fe0c6c13540f5827a01c456f85d1041e0d846028e9b00fe09aca0589c50d8a4ebc3ef832b066a09e416d8fcd274e19fa058c0b901620d8456f80f503ca075421a81071a76499460281358c5205cc663863924ca15e491887ff05b6054474d8ac9034619fc30d81350056092c0da827481eb2b7c05c894903ca0e2c08340b986c22b7c03881dd058a080c05880f50c7e2a6c0af8287017236ec515897b03ce0b6c1c585fd025e2b24adb800281eb080c1628adf03ba079c163826b0162177c0b986390af201c4097881312e625e44f789cb01ea057c30b8dbb24c202e4145881b032e173c0ab811f006a037c29640f582e602c431486c92462331c05c82db02a2205c40a88ab0c1a068c1d6873901e90b8e0f28ade85bf2a6c13542c593022b7a0eecadf1302)))) (q (q (ReplayFast.packedGroup 6 0x3c00c82af03ea009c0148a712f89012e2ea96490726427484d876b213d00a600780470032085c0fa82af054e0a7400d80b10052239400f9435151648b43ff8420805301c45088038804f046407c401b801e001400c829d054e0abc0fa8047042e09c4013801b0312007c05d886102be23c468d804b04660c44014404b80320abc1538271053a07d410b800f14de1f5c06380b280370064158800f000a009c15e82a7055e141428c829d03ea011c13c8079003648b42bc813101f229bc37a804a80370064158800f053a085c13582790d0a2ae400d40278032081413c4019808e003c02b82f1005a049c08980190c6e070c038810b0006239200cc00f00ae0bc4057802d005e0064013830907f20672013c00f005a00bc02b82f1024e044c02a80af07ca2ee40134055815e2e4441983f90f9a075a013c027025e015c016801900aa003c1788127022602bc1f281090b9e04744568d7f05ee0e2c1244027805a015c00c8127001e02bc1f2802f0b96173402d818f0d6a0bcc0488067013e063c02d838d0316060c013813715120d7a033c0eb2dfe0c5a00cc00f00ae0bc40938113015e0f94016802f03ea0174033865904620064aca829105ee1cb43e6836b005602dc129800280cf003c05783e5024e00b401781f51722051c02e8669046a15f42e7806701ca05ea0a3c5cb0b7a1acc0844127801e02bc02b82f1025e00b401780ad13ae07d471690770d660a0c3348541070e0dc430d8948803300b42bf857919360062089c1fd0039042e58487cd04d504262e78221034a530445680ef2c31027e0168057025e275ca5a800f05e202bc27f8e2d052222b41688131034a052a033c00f015e48b44568131005a00bc0fa86690afa015c2e385cb0b9a019cb6681770299015e038802d025e011c084810b140e003c0578047021200b401783f917220bdc12d83e500e205a4a2a8579013e19a4363805705e62ee40a385f080af09ac4208056813f189c2bc86590fea154404f81c3251e0bca085c02d07f20bdc15d80c1085601ba084c047001e02bc038802d005e48b445685790302065408481f5172209ac420875f00ae1452084d43f00e204bc0168a0681fb4be401540f98d520c32072c25b05ed02be345868505e1029e15b82c3054901b6159842880a30f5c165404b808e520405395d0801f003c09740199c5a0a92007c0510032071c0dd802d0096275c0078071011e1f0c692819b029202bc05c84f5053620cc03685cf02e623ca05cc2b72cb623ca057c0fd09ea0a6a025c00f003207d4025821705620acc1578051033606f4215860d0366149414d405180de003a025c019037601c4007804b28820272025c04b001e1edc131404b805a012c007807104d60bb40288fdf11e620e4366895680a300b400c81bb038e003c13582ed015a012c0288e6d11e60ccc4ab4051805a00640dd81c7001e09ac176802f09ea02b402582471ece0ccc4798263004a1a2c396926500a1012e025800f0032071c0cd81bb005a02e40fa80e511e6098ca0f868b015e15e4baf802f172103960dd81c7009602e40fa82b1055e0bd205cc16511e6024e037806b0047079c3d1400f8032071c0dd802d001e049c0b2400f8032003c0e78193012607d409781af051e071c0cd81bb029200b413c802f0046510405b8eef0bfa50d46dc872d145a0a941c5867b04b20832011c57903ea507c10c8803005e02dc01580671b2d003e0978019051e09ac0d781c7033606ec0a4802d001e4eccaa3864d0ebe09e4a0f82a5057e1e545078300801f00640d7802d04f2510402880b90c9a08d40fa800f00ce57dc0ab8022812700640d7868f012655b205cc37d06ee055c34f4093803206bc92e812f051e071c0cd81bb029200b42bc9231012655ec03888390ebe2c2c55d409382be04bc1358071107209e417580930b4e091c0be4023854a0aec0724019803200b4011804702260a94155812680470964011825d1b8e0974009811309ea098c0f4812525f228b2011c04703ee0064126802d022600ac01184f5021622b497d81250ca21a3c0b2822f06461dfa011c2170172008c273829f04f102e600c821703ee00ac0d58b87051a09e414f803101f258d2011c24d005a02e40128109004607bc103410980e204248da85b88033006405b402381720094011868525f620dcb1881fa8173070c05c835f070e58543f283230c22194427888ac804720e41934019860613d414f40118046004400c831911e50c0e0088302849b13d41264319806a01ba126c24d00960c0c14f80b6860702dc089821704c50936025824d055713d4a4042a985520aac17ac4c900dd098e01684f5021509360258113005a13d40938741024a07a445687d9054a05942bc858f0c9a0afc15d8301049a08bc097941f08ad0936015852d0a51044e345830282170a9402382f48173201c05c40d7854a042c09282bf02c9033e067824d0f1e1df41f9409d813a2aaa02bce491bfe1df472f402da42e0e2c479802d145901363a580b0805b044c016815f03e61a4c026933f115a061c18c826b0df604bc175807100ae066c13c832111ca093c87b83d704c6035c3b980b08643044c99f8693009a22b409883f703e6206c05b892a863b109c058405783e6061c18c826b025e0bac13c815f04d61bec038831d1142239487b90e900ae) (q (ReplayFast.packedGroup 6 0x16616c960d026101260038031013a007c02a8765048500c60198023002a01c405d80c3014a01fc5c3804900620282024c2ef00a900ce00f8023000e01c40088055007a00cc12182ef21d100ce052805505de00ca01ec8b7013900ce2678023000e0044019809d0062051a019c01f004622dc018831c803f004402a801f196601ba00fc0590022008c00a82f1021e033c00380710216007c38b82910e52015404e8243103604cc03788f32f7e05cc21785e510de29c4168803d044d008e10a801100aa0054061812f00de001c038805911e6008cbfc8093013a026200ac055038201240088033002a01641ea819d010e0154046802300de116c01a404980be00cc00a8059002201241f583be809323ac02a4033802201640198021000e01aa019c01100aa0b9c02c84ff009200ec11e801100aa0b9c02c84ff009200ec280814b00e61e2c09c85550e36190c28b87750066071406088b100b500ce02c8011006501ce008805505ce016427f8049007613bc2808179040202fc372805ba33e031202cc19d000e057c4208957009f0f9c01c4031800e01c4008805521d2082c2a78168803f18dc04e4011825e016c008801f00e20a540ce812f0186015403980c7020209d40ba80590062081c051804f010a034c037403180e600440618055018e040402c803101f602e403740c780220674061809300a901ce008801f00e2067427c80c300aa024c0af812f042a00c403980c7013901ce03982c918ed047e08f8228833b23cc02a40c18ed22902058c0c101610106020826a83370e7405840318ed200c20cbc769296504d61c78134832b080c135403f807e09aa0c9c769049d063e1c7819e802b00541354003800609aa0c5cb3d01610196032826a8313602c05841838ed2075a0becd2b04d505ee1c781de82f31da412b4177871e083a0b7c769041105a61c7870482cf1da4408415584c202c20a5c76903fd05263b489a4828f25f4058413f90b202c209dce6704d504de1c7830a8267591405841318be602c2093c7692e2104562da80b082271da4abd41098b4202c2081c76909d503fe3b4956881f34ba405840e5a9f602c2069d17b0161032626d80b0815f468405840a38f8209aa050d1a9016102763b488e480c30e3c218405b800e015402d88f309f2057c030811500e60b3c1748839047d018602a826b05da00440af88f300e213e400784d90bca018404e883918ee169c878838921be08a4ad78283207902760308055002223cc2f2826b05da057c27c87d9018613dc05d800f047e02bc1c5807311ca22cc114863707de16f408f96a1005604cc0cb406180aa004447985e504d60bb40af807109f21f6406184f70176028403981cb02f205bc0c0809d015e239453883ef00c2028a057c071015700e487b887121f502760388837105a37fc6fe892b060a0272050cebf106e08fa02dc05b00bf057c003c05511e60e2c003405b89f21f6400880bb001e015426c886500e2016c0b3825900be04540aa813b034e09ac47982ed063e15fc0b880ab21e2082c86f8fdf0d7217b49ba405f8022016c0b388650186015414c8101007e09ac176805e80c318946f9405f802209640388055006203ec3b282c311ca435c1c4828680b72194030801100e213e406180550512028414c827502020b4c02d805f09a602bc3d582ce815f09ac17686bb1bde43ac8788df104ca179419f40a180220a24432807109f21f6406180bb00aa045409d81a704d623cc176831f0afe05c405080ab91ca028e31b9038814305c42bf820b21ee37fc43885cf21f6484caac881f10360b94a9084310141018627c87d90022030c27484f70176015419694870fde574c02c8171020231c408a81cb0276069c13580ff0b9e068405180c90d560182054d579045902960378054811b02344794011815e015427c80110152031414980450019004627c80af00aa059c0228011018a07b40d480a50156040c3f9401180760042051c5bf0145031ebfb806e81832cf403740b38dfa0c52057c1c100a902ae27a805505ce09b413d826b2132045403884910d821ef4069401180aa031422d801081471714b50409fa1be3afc24890f081233224016408587ae057a03cc0891459013e02782248017002c0af83eb03d501ae1f5815e80cf0214145825080bb082c116878f046d015e034828b03a5015601480c080970034425807b04d6002405540298016025c0af402782320b0200dc25f0161006624180e90a3d001600c821704d609e40078029003209e40238005042e012c00d800f005a18e4038821704d604bc4798023006a01ac35d8099202e210c013404b8c721a140b494550aa20a642bc81730be1001600d801904f2003c016804b00aa001402b81031e1e3c1c7988f2f1e2a08e448a4057808e006413c81f70551015600c821704d609e4007802880970a7400c40298a9a14ec2a782bd165d009e0138e410445009e11d8dad0445006e00c821704d609e400782b1055e006c2a682bd0052596c013402980320ac4007821704d609e400d854d057a09ac29d8730804f0744051401b80320a9c15781f5008e085c1358279001e0a7400d8d5100ba09d40348169034a012c058851904e22ab41a68607004e53140bb8380804f04fc113401b80320a7415382af042e09ac007801b0162012c34286a90aa2) (ReplayFast.packedGroup 6 0x16e0b281251955013e061809900fa01fc017403b80c204ba013c05901410016038804f06ae0e1c41c883b105e070c41e80cb000a04bc04786772d9a021c357916b0602016c13e8084800b032c0278805100e1fdc1ab8839107620bc1c581c3107a001401d82f3056a048c09280cd0216009c28886688197013c1ab883910760e2c6cd80cb025e394c6cd8245047637f46a88db48197394c6a08247025d013e41c8025009e057a02dd025205a016c8154085802609e203bc07707a9005600a8043017d01ae345808500d60d4a037c39f0195004e0f38012807b0c4c41b83a6802723cc4ab83890716050409787a300de062c1e880a511fe5fe42178013031d000e01e8002816702cc001405d80ba000a028c0510005035e06b8002800f000c003819680f701ec00140e9800e0b1a010c0210005039e00382b8803b001c00e40e3800e0442070c1930005036e0038d1081b3000c0038b3481a309cc00140cf8006001c2b940cd8006001c0c140c781e6000a062c1e30005030e003816f000503060038167000502fe0038b2a817727d400140b9a4e2000a058c0070b15029e0018007029102060408002814b15dc00140a3a88a000a050c007030d027631d80028133001c09380028127001c08a408da7fa000a045d3310005021e001800702250216081800280ff000c00381f080fb001c07f800280f33ec40014073800e5012035c003000e51da032ce7700050186175800280bf1cec001405b8ed6000a02cc6fb00050156003927f000501260038c10808b001c13340438a7e000a020c781000500fe3c98002805b001c31640238d76000a00ac549000500463cc8002801702740014005800e32b2001c005001623cc058832f02d2004410a800b000a0e241c5895702f604bc00182e9026e0d1a008c007085a0012005c1e7000b002c00282df1459002e09d800580160014516400da1b210fc2194005800e008c006801500221e8c595800501a203bc07080e7165e00ac0ed817125f2266c61886c50b1204f462f4023822e0012006c00b00f2001c00a801111fe002c4648b2b00e20014068800d04ee2cbc0ed899d144e07340a2832f02be36ec1ae400d842a003200ac071042a077400a808b001b02f402280470526003403e40158022002c3d1800501c2039c0158a2d0022002c46488ff051601a40b892f92c02055c6188025027a0874016400b81d6001600888ff002218cc038802329ba03e40a08969102e28a40058125000e53740a080f912d2288c5148a2525ba2594319881700160774513899d16561e8c00a8b2f0996149c28593490e721cfc01f8a2b12f6213c0db94cd039202f400280b71b7200ac2fe81990c62349c618802502b205140b59669088a087c0b485b7101a5ca201fc00703ba149c93b80f9109e53740a087a3002a2cbc0db8b2b039202f400280b71b7217f40cc863104de30c40128159028a05ac2ec966928ca4b1c3f6400b800e53740a087a3002a2cbc5958215025603d40a2816b0016057423b85d9136612c421f8de880170854095803b062e04bc16e800a802b09dc00a803b0067143402181b90033183400c4023800e085400888c92b960cbc0af803f165e2cac019815d082a11dc0118739119210540388389012e05040b689a7144a2594b34821f05a60b5c030831a807f001c10a8277036a0b8c09584d5007603341c5803f02fa086a011d2690081004600380111a22001c0088187058a001c00880d9009205cc069884f2e0a06642fe80330bae008c59285310b1601c410a811101ea25a4ae7812b0392288cb45800f24ee05641378024809303ac00380111a25008e0038011004603b4688402384ee004410a812b0076008a021c50d0545008e003858b030e34440418034802301c410a8023002209dc0248a2d006614f40218009065e0d640af404980461fc4011801104ee01c40ea8a2d115201542ac89c313de012202ac00701d2038c0e2828b00d2015c0a6804701fa5b42008c0230022075413440238022185407594dd01f20154115802301b6213c29e85d72b9d015607594cd042a09dc00a81b500765bfc4ae402380660a5a008c011145a06c410a84cb0c2a14ac03880110046034402a81dd0ab227144ca84e30dee1f644e189670bae0494a6e80f91052072405e80b71b72066402c40558a5601c4018812b00860794516803b016a062c18b81770011008e008852b00e2085401181dd145a03ac78d843f08050046295861500e20154068802303ba0a2c02d862f0b464c0c4cd8011132a4cca02dc071004614ac30a89c3138a26644ca9303133e11d4228805680ab14ac265861500e2085401985d70ab2008c4e189c512ce27bc4ca803109c604940ea805502e65c140df80d30332102402cc02d00e221341eb935707420d8c1a4835a80ab26b4024c32f0712057c6dd8d488063175c0388030806708540ee82d4806315644e392dd138a26544e189990a7a185426580232692138c06887390dee04ac53e82f0805b0cbc0af40238676076a00fc0071341005610a827705f50036032800c80230b840ca40078022015400a8023000e043c00f80310176030c3ec806f170e0b34053802d153e06e2018c055002a01bc0118007021e1f6402d4007800e01540198031013a0124037810700460044866805903ee005402dc0c30855))) (q (ReplayFast.packedGroup 6 0x1c4004837b0286007a004c0010006009494f83d1063a28b2003c0010006004c0038023020a0514008814f0482002c98680d4800f00a40008003028a01c4008814f002601144e18999000e03540138105001a03b4007945716b209e400a40078002000c008930d029d000e008800100e2000c00388c9001201144e48a010b92179400b801b268a09a439c8034802f000401480710012000c00388c9008a270c4cc89ad004e09a4006800f28ae15b4009827901de0056018812e8013000c00388c9002e033c0388013004609a400c8009135a017ca2380371156031c1c4806e8013066c000400782e60392001c009005a000c0158007165e000400a8071071604bc012806106620f44021823711ba23fa015c0290026000c13c8029001a003c0009457071604bc618802500c200841e8843a800700a40008071008a27245008003001a00bc00785e528ae04bc0a8838b003600941c480f107a202940b140038052004c13c8013000e03ac0099705299a000c09581a30136020c044802a805b00a40048013119200b4003826904f2000a016c02900020024464800d001e00b4017c029000200340078071008a271c96e80170026008401787df025e018419880bb0172011c39c86f708ea0c4c292812108760f444ab403180520004006800f004201c402289c725ba005c0308331017602e402390db0e721bdc23a803d0a4900261c58001002600941e8803900462374004803111910026014800102fe0a2c0348173071221040ab88390bde0b6c004867f0c3604741254031935a002c1344023835a0032008c0232b9607541ae80290bca2cbc3d180d9002601c4208803111fe031401f8817011a0a2c01989fd08ea002435b803b002100c6000838b11ba2a3c0cd8025012a104c1e8812c80470004014800d001e004c0d6945700e2075413c8c31004204bc030802321b6210486f401b80020034293934511ba206c39c875b0ec2006a001c0310005001600281f8808f25b400140458ab2000a021c081000501063188002807f028c00140378b56000a01ac33d000500ce0458002805f161c001402780ca000a010c453000500662658002802f1854001400d802600140018017008603bc013815f004204ac00e800d08a60064016d4570ad900660028003002e010c013815f01de04ac00e800d08a600a405e8019006600b40bf926502a1005e07782ad0c1a005cb82802e802f00140e2815f145a015c0238016805f008401688c9003300a405e80b7299a1e8c00c402d805202f405b8a2d03ca533405a8019805600646dc402180420744013c02904f100860028003025e01840e88029017a057c0d88071145a008400bc5e5038a0a2c02b80e901ce1a140c088df1082005a010c0430042210487440218006010c030802321c1006e4408675108e1bdc35b803e8017000c30a84cb00f100260a6800f0451000e00980db01d6036c004804502e602c40148003001602f401a400b810617941c58aa28007036c00180e3001201140b980d3081602c4002815f24ca04d40124003800600260f280be800b2194000400387120112000c00100520212000c00502be01c40048001108200ec055400180260004048815f00120004001827900f602cc1c581888007057c025800f00420f5c13c80f68003000c020815f012e0024002800b00360d141c5800107ae00dc565400182be009c000401b825e1604012942f07ce1fac3ea806d0139002e09780610006001400480410d2a057c04b801300e200b4419800b0092008c017801b004a0f9c13c80d6803700240af80050716006c02880a08093000c002800900821a540af832700c600944ab83d7003704fc00d402f800a057c03880090026000c030802d10860f540ec828b038a03640139074805b02a43fd8d0b004609fc08c812903b1006e2c0802d02be206c00d8059005e030200dc10d0c8e28b40498a8d015d000e002800902be0154002800900821a540af8097025e01241f383d7004a0d14001838b009d000e0e1857902a6056c2ee8ee50bf617f402680c926aa04240aa801b103a00ac3c2800301b90126020815f012e004c004800100b202840c88279015901060af80970026002400281f300b6084c108802507ce000402c8041009201542ee80c11dca07942fa80450322063418780e11036029c29680df01b501060af8009012e016c108802507ce000402c812f00c200142c080410fd650bc0b0809d08960be417e8307030a0acc029846a80b7016cac980418b02004c004807102be0014097806100ba0a043d485451a161a24011804107ce0f5c438895701a206b40168a2d0126002a02ec0970529016e0af8009000a564c02ad1bf0092016400083e712ae013e00f8b58805f0794022400981860a84004401f83ca30c2004c07d01860a440af801f00260f9c02780710012013c09282548013002402e401f804a007c017805500ce004c027808700d60e1c09794c500b501ae038815f061e01dc1eb800b02622b2a033c0c3002602f4066804f00e204940338b7b0015019e384843f013d015601780c3004a004c05b80bd019a013c0338125023604640668229023e172c01582a32c0228b2017c0c30d1600bc02a401f8186004c05e80cd009e149c039801f00d60362039c527002a019e0618013017a0f5417f807300cd) (q (ReplayFast.packedGroup 2 0x14618835528ae00745034013800600040038071001e0044006833912d2289496e8a23109e07940208b2f00460cc403a80210509004600381e5001223fa007c0030311003600780130589002e293800d01b100260058008801f000c516400b8002206c46e94f9159500260008003000e1b240b0802511ba) (ReplayFast.packedGroup 1 0x703c200a413c800b0006001c000812f00220034004800f10520794038833902d64e7c40b8969014a00945128965127e0db41cb821f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41199 : (runProg 6 (evenMask 217) (s41199,get4 s41199 0) p41199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h87 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z2985 124),Z7461,(R u1 Z3 1)⟩,⟨Z896,Z3829,Z896,Z896⟩,⟨(R Z1567 u96 96),(R Z5147 u78 78),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u109 Z2320 109),Z6498,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z167,Z3193,Z7587,Z167⟩,⟨Z1122,(R (R Z4170 u78 78) u112 112),Z1122,Z1122⟩,⟨(R u107 Z1827 107),(R Z5390 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z6784,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z3353,Z7700,Z353⟩,⟨Z1266,(R Z4766 u78 78),Z1266,Z1266⟩,⟨(R u70 Z1989 70),(R Z5831 u112 112),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2751,Z6883,Z2751,Z2751⟩⟩,⟨⟨(R u107 Z558 107),Z3633,Z7837,(R u107 Z558 107)⟩,⟨Z1401,(R Z5037 u112 112),Z1401,Z1401⟩,⟨Z2155,Z6308,Z2155,Z2155⟩,⟨Z2852,Z7263,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z3037 107),Z7480,(R u65 Z28 65)⟩,⟨Z944,Z3881,Z944,Z944⟩,⟨Z1611,(R Z5177 u78 78),Z1611,Z1611⟩,⟨(R u45 Z2337 45),Z6594,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3211,Z7622,(R u1 Z207 1)⟩,⟨(R u70 Z1140 70),(R (R Z4296 u84 84) u112 112),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1866,(R Z5459 u112 112),Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z6803,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z389,Z3469,Z7770,Z389⟩,⟨Z1305,(R Z4833 u112 112),Z1305,Z1305⟩,⟨Z2046,Z5970,Z2046,Z2046⟩,⟨Z2775,Z7137,Z2775,Z2775⟩⟩,⟨⟨(R u109 Z657 109),Z3691,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1490,(R Z5069 u78 78),Z1490,Z1490⟩,⟨Z2206,Z6354,Z2206,Z2206⟩,⟨Z2869,Z7398,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 (R u92 Z3096 92) 124),Z7517,(R u65 Z65 65)⟩,⟨Z999,Z4034,Z999,Z999⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5217 u112 112),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u49 Z2491 49),Z6654,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3261,Z7654,(R u70 Z289 70)⟩,⟨(R u87 Z1188 87),(R Z4656 u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1885,(R Z5645 u112 112),Z1885,Z1885⟩,⟨(R Z2652 u60 60),Z6830,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z474,Z3521,Z7787,Z474⟩,⟨(R u92 Z1334 92),(R Z4897 u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2062,Z6026,Z2062,Z2062⟩,⟨(R Z2809 u23 23),Z7195,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z776,Z3756,Z776,Z776⟩,⟨Z1510,(R Z5090 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2234 107),Z6416,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2885,Z7417,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 Z3151 109),Z7557,(R u65 Z125 65)⟩,⟨Z1077,(R Z4124 u78 78),Z1077,Z1077⟩,⟨Z1770,(R Z5305 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z6710,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z329 87),(R u124 Z3295 124),Z7673,(R u87 Z329 87)⟩,⟨Z1214,Z4745,Z1214,Z1214⟩,⟨(R Z1966 u6 6),(R Z5745 u112 112),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2700 49),Z6859,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3572,Z7807,(R Z508 u78 78)⟩,⟨Z1360,(R Z4920 u78 78),Z1360,Z1360⟩,⟨Z2085,Z6186,Z2085,Z2085⟩,⟨Z2830,Z7230,Z2830,Z2830⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z3795,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1529,(R Z5127 u78 78),Z1529,Z1529⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6462,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2952,Z7435,Z2952,Z2952⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2989,Z7466,(R u1 Z8 1)⟩,⟨Z905,Z3845,Z905,Z905⟩,⟨Z1572,(R Z5161 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z6532,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z178,Z3198,Z7600,Z178⟩,⟨(R u70 Z1127 70),(R Z4176 u78 78),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1837,(R (R Z5398 u84 84) u112 112),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6788,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3384,Z7705,(R u16 Z361 16)⟩,⟨Z1278,Z4772,Z1278,Z1278⟩,⟨Z2017,(R Z5846 u112 112),Z2017,Z2017⟩,⟨Z2757,Z7078,Z2757,Z2757⟩⟩,⟨⟨(R Z589 u28 28),Z3641,Z7842,(R Z589 u28 28)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5049 u112 112),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2177,Z6326,Z2177,Z2177⟩,⟨Z2856,Z7271,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z3045 107),Z7484,(R u65 Z32 65)⟩,⟨(R Z959 u23 23),Z3885,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1615 87),(R (R Z5183 u78 78) u112 112),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2361 109),Z6600,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3235,Z7628,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1176 87),(R Z4450 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1873,(R Z5499 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6811,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z398,Z3493,Z7775,Z398⟩,⟨Z1313,Z4870,Z1313,Z1313⟩,⟨Z2050,Z5982,Z2050,Z2050⟩,⟨Z2779,Z7142,Z2779,Z2779⟩⟩,⟨⟨(R u109 Z664 109),Z3710,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1496,(R (R Z5075 u78 78) u84 84),Z1496,Z1496⟩,⟨(R u43 Z2217 43),Z6372,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2873,Z7403,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3105,Z7534,(R u65 Z69 65)⟩,⟨Z1008,Z4088,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5253 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2500 49),Z6672,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3266,Z7658,(R u70 Z296 70)⟩,⟨(R u87 Z1192 87),(R Z4696 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1889,(R Z5682 u112 112),Z1889,Z1889⟩,⟨Z2660,Z6837,Z2660,Z2660⟩⟩,⟨⟨Z480,Z3531,Z7791,Z480⟩,⟨Z1340,(R (R Z4905 u78 78) u84 84),Z1340,Z1340⟩,⟨Z2066,Z6118,Z2066,Z2066⟩,⟨Z2815,Z7200,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z781 16),Z3761,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1516,(R Z5100 u78 78),Z1516,Z1516⟩,⟨(R u107 Z2238 107),Z6426,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2889,Z7421,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3169,Z7567,(R u65 Z130 65)⟩,⟨Z1095,(R Z4142 u78 78),Z1095,Z1095⟩,⟨Z1775,(R (R Z5322 u84 84) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z6747,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z333,Z3318,Z7677,Z333⟩,⟨(R u32 Z1218 32),(R Z4751 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u70 Z1973 70),Z5792,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2714 113),Z6867,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z3591,Z7811,Z512⟩,⟨(R Z1382 u28 28),Z4935,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2094,Z6210,Z2094,Z2094⟩,⟨Z2840,Z7234,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z799 16),Z3811,(R u16 Z799 16),(R u16 Z799 16)⟩,⟨(R u32 Z1533 32),(R Z5132 u78 78),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u45 Z2300 45),Z6469,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2964,Z7439,Z2964,Z2964⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2999,Z7470,(R u65 Z20 65)⟩,⟨Z927,Z3861,Z927,Z927⟩,⟨(R u32 Z1578 32),(R Z5166 u78 78),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2328 109),Z6577,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3202,Z7604,(R Z188 u84 84)⟩,⟨(R u70 Z1131 70),(R Z4188 u78 78),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1853,(R (R Z5410 u84 84) u112 112),Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6792,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3415,Z7710,(R u16 Z371 16)⟩,⟨Z1286,(R Z4793 u84 84),Z1286,Z1286⟩,⟨Z2022,(R Z5856 u112 112),Z2022,Z2022⟩,⟨Z2764,Z7095,Z2764,Z2764⟩⟩,⟨⟨(R u92 Z605 92),Z3656,Z7847,(R u92 Z605 92)⟩,⟨Z1467,(R Z5060 u78 78),Z1467,Z1467⟩,⟨Z2197,Z6334,Z2197,Z2197⟩,⟨Z2860,Z7278,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3083 124),Z7489,(R u1 Z38 1)⟩,⟨(R u87 Z980 87),(R Z3978 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1621 u96 96),(R Z5189 u78 78),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6614,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3239,Z7635,(R u65 Z233 65)⟩,⟨(R u87 Z1180 87),Z4508,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1877,Z5508,Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z6820,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3500,Z7779,(R u65 Z434 65)⟩,⟨Z1317,Z4876,Z1317,Z1317⟩,⟨Z2054,Z5996,Z2054,Z2054⟩,⟨Z2783,Z7160,Z2783,Z2783⟩⟩,⟨⟨Z724,Z3716,Z724,Z724⟩,⟨Z1500,(R (R Z5080 u78 78) u84 84),Z1500,Z1500⟩,⟨(R u43 Z2225 43),Z6386,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2877,Z7408,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 Z3134 109),Z7538,(R u1 Z89 1)⟩,⟨(R Z1064 u23 23),(R Z4101 u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1731,Z5278,Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,(R u32 Z3273 32),Z7663,Z300⟩,⟨(R u87 Z1196 87),(R Z4708 u112 112),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z1924 109),(R Z5700 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2668 124),Z6850,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z489,Z3551,Z7795,Z489⟩,⟨(R u92 Z1345 92),(R Z4910 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2072,Z6140,Z2072,Z2072⟩,⟨Z2819,Z7209,Z2819,Z2819⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z3765,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u32 Z1520 32),(R Z5118 u78 78),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u43 Z2243 43),Z6436,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2893,Z7426,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z159,Z3176,Z7572,Z159⟩,⟨Z1100,(R Z4156 u78 78),Z1100,Z1100⟩,⟨Z1781,(R (R Z5358 u84 84) u112 112),Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6758,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3323,Z7681,(R u87 Z340 87)⟩,⟨(R Z1224 u23 23),(R Z4756 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z1980,(R Z5809 u112 112),Z1980,Z1980⟩,⟨(R u113 Z2725 113),Z6872,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3613,Z7822,(R u107 Z542 107)⟩,⟨(R u92 Z1388 92),(R Z4961 u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2100 u112 112),Z6220,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2844,Z7240,Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3818,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1538,(R Z5137 u78 78),Z1538,Z1538⟩,⟨(R u45 Z2311 45),Z6476,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2971,Z7453,Z2971,Z2971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 (R u107 Z3028 107) 124),Z7475,(R u65 Z24 65)⟩,⟨(R Z932 u84 84),Z3875,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1585,(R Z5171 u78 78),Z1585,Z1585⟩,⟨(R u45 Z2333 45),Z6584,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3207,Z7614,(R Z193 u84 84)⟩,⟨(R u70 Z1135 70),(R Z4266 u84 84),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1860,(R Z5417 u84 84),Z1860,Z1860⟩,⟨(R u49 Z2576 49),Z6799,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 Z382 70),Z3451,Z7721,(R u70 Z382 70)⟩,⟨Z1299,(R Z4798 u84 84),Z1299,Z1299⟩,⟨Z2038,(R Z5868 u112 112),Z2038,Z2038⟩,⟨Z2771,Z7109,Z2771,Z2771⟩⟩,⟨⟨Z618,Z3680,Z618,Z618⟩,⟨Z1477,(R Z5065 u78 78),Z1477,Z1477⟩,⟨Z2202,Z6344,Z2202,Z2202⟩,⟨Z2865,Z7283,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 (R u92 Z3091 92) 124),Z7507,(R u1 Z45 1)⟩,⟨Z992,(R Z3986 u84 84),Z992,Z992⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z5197 u84 84),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6626,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u70 Z277 70),Z3248,Z7641,(R u70 Z277 70)⟩,⟨(R u87 Z1184 87),Z4592,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1881,(R Z5620 u112 112),Z1881,Z1881⟩,⟨Z2641,Z6824,Z2641,Z2641⟩⟩,⟨⟨(R u65 Z449 65),Z3506,Z7783,(R u65 Z449 65)⟩,⟨Z1327,Z4885,Z1327,Z1327⟩,⟨Z2058,Z6008,Z2058,Z2058⟩,⟨Z2787,Z7190,Z2787,Z2787⟩⟩,⟨⟨(R Z772 u80 80),Z3722,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1505,(R (R Z5084 u78 78) u84 84),Z1505,Z1505⟩,⟨(R u107 Z2229 107),Z6402,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2881,Z7412,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3143 109),Z7544,(R u65 Z115 65)⟩,⟨(R u87 Z1070 87),Z4108,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1755,(R Z5293 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6694,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z323 u23 23),(R u32 Z3280 32),Z7667,(R Z323 u23 23)⟩,⟨(R u87 Z1200 87),Z4732,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1943,(R Z5733 u112 112),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6855,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z501,Z3559,Z7802,Z501⟩,⟨(R u92 Z1349 92),(R Z4915 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2078,Z6174,Z2078,Z2078⟩,⟨(R u87 Z2823 87),Z7223,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u16 Z790 16),Z3773,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1525,(R (R Z5122 u78 78) u112 112),Z1525,Z1525⟩,⟨(R u43 Z2251 43),Z6450,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2934 113),Z7430,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z163,Z3186,Z7576,Z163⟩,⟨Z1108,(R Z4164 u78 78),Z1108,Z1108⟩,⟨(R u43 Z1804 43),(R (R Z5385 u84 84) u112 112),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2529 49),Z6779,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z344,Z3328,Z7686,Z344⟩,⟨Z1243,(R Z4761 u78 78),Z1243,Z1243⟩,⟨(R u70 Z1985 70),Z5819,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2742,Z6876,Z2742,Z2742⟩⟩,⟨⟨(R u107 Z551 107),Z3618,Z7833,(R u107 Z551 107)⟩,⟨(R u92 Z1392 92),Z5010,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6300,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2848,Z7247,Z2848,Z2848⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3824,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1552,(R Z5142 u78 78),Z1552,Z1552⟩,⟨(R u109 Z2315 109),Z6486,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2978,Z7457,Z2978,Z2978⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z2986 124),Z7462,(R u1 Z4 1)⟩,⟨Z900,Z3830,Z900,Z900⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5157 u78 78),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2321 109),Z6504,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z172,Z3195,Z7597,Z172⟩,⟨Z1123,(R (R Z4171 u78 78) u112 112),Z1123,Z1123⟩,⟨(R u107 Z1828 107),(R (R Z5392 u84 84) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z6785,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3357,Z7701,(R u16 Z358 16)⟩,⟨Z1267,(R Z4767 u78 78),Z1267,Z1267⟩,⟨Z1990,Z5834,Z1990,Z1990⟩,⟨Z2754,Z7069,Z2754,Z2754⟩⟩,⟨⟨Z559,Z3635,Z7838,Z559⟩,⟨Z1412,Z5038,Z1412,Z1412⟩,⟨Z2171,Z6314,Z2171,Z2171⟩,⟨Z2853,Z7264,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z3041 107),Z7481,(R u65 Z29 65)⟩,⟨Z945,Z3882,Z945,Z945⟩,⟨(R u87 Z1612 87),(R (R Z5178 u78 78) u112 112),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2338 45),Z6597,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3220,Z7623,(R u1 Z213 1)⟩,⟨(R u70 Z1141 70),(R Z4306 u84 84),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1867,Z5462,Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z6805,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3488,Z7771,(R u70 Z391 70)⟩,⟨Z1306,(R Z4844 u112 112),Z1306,Z1306⟩,⟨Z2047,Z5972,Z2047,Z2047⟩,⟨Z2776,Z7139,Z2776,Z2776⟩⟩,⟨⟨(R u109 Z659 109),Z3696,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1493,(R Z5071 u78 78),Z1493,Z1493⟩,⟨(R u43 Z2212 43),Z6356,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,Z7399,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u124 (R u92 Z3097 92) 124),Z7521,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1001,(R Z4050 u78 78),Z1001,Z1001⟩,⟨(R u32 (R u16 Z1645 16) 32),Z5220,(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u49 Z2495 49),Z6656,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 Z292 70),Z3262,Z7655,(R u70 Z292 70)⟩,⟨(R u87 Z1189 87),(R Z4674 u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1886,(R Z5646 u112 112),Z1886,Z1886⟩,⟨(R Z2653 u60 60),Z6833,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z475,Z3522,Z7788,Z475⟩,⟨(R u92 Z1335 92),Z4899,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2063,Z6028,Z2063,Z2063⟩,⟨(R Z2810 u23 23),Z7196,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u16 Z778 16),Z3758,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1513,(R Z5091 u78 78),Z1513,Z1513⟩,⟨(R u107 Z2235 107),Z6418,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2886,Z7418,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3153,Z7558,(R u65 Z126 65)⟩,⟨(R u87 Z1082 87),(R (R Z4128 u78 78) u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1771,(R Z5306 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2518 113),Z6712,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z330,(R u124 Z3301 124),Z7674,Z330⟩,⟨(R u32 Z1215 32),(R Z4746 u112 112),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1967 u6 6),(R Z5746 u112 112),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2708 113),Z6862,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z3574,Z7808,Z509⟩,⟨Z1371,(R Z4921 u84 84),Z1371,Z1371⟩,⟨Z2087,Z6188,Z2087,Z2087⟩,⟨(R u87 Z2831 87),Z7231,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u16 Z795 16),Z3799,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u32 Z1530 32),(R Z5129 u78 78),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u107 Z2277 107),Z6464,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2953,Z7436,Z2953,Z2953⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2990,Z7467,(R u1 Z16 1)⟩,⟨Z906,Z3847,Z906,Z906⟩,⟨(R u32 Z1573 32),(R Z5163 u78 78),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u109 Z2325 109),Z6572,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z180,Z3199,Z7601,Z180⟩,⟨Z1128,(R Z4182 u78 78),Z1128,Z1128⟩,⟨Z1849,(R (R Z5403 u84 84) u112 112),Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z6789,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3385,Z7706,(R u16 Z362 16)⟩,⟨Z1279,(R Z4779 u112 112),Z1279,Z1279⟩,⟨Z2018,Z5849,Z2018,Z2018⟩,⟨Z2759,Z7081,Z2759,Z2759⟩⟩,⟨⟨Z593,Z3652,Z7843,Z593⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5050 u112 112),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2178,Z6328,Z2178,Z2178⟩,⟨Z2857,Z7272,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3079 124),Z7485,(R u65 Z34 65)⟩,⟨Z960,Z3886,Z960,Z960⟩,⟨(R u87 Z1616 87),(R (R Z5185 u78 78) u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2363 109),Z6606,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3236,Z7629,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1177 87),(R Z4452 u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1874,(R Z5501 u112 112),Z1874,Z1874⟩,⟨(R u113 Z2612 113),Z6812,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3495,Z7776,(R Z404 u80 80)⟩,⟨Z1314,(R Z4871 u112 112),Z1314,Z1314⟩,⟨Z2051,Z5984,Z2051,Z2051⟩,⟨Z2780,Z7144,Z2780,Z2780⟩⟩,⟨⟨(R Z665 u78 78),Z3712,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1497,(R (R Z5076 u78 78) u84 84),Z1497,Z1497⟩,⟨(R u43 Z2222 43),Z6374,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2874,Z7405,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u45 Z3108 45),Z7535,(R u65 Z70 65)⟩,⟨(R Z1015 u28 28),Z4090,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5257,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),Z6674,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3267,Z7659,(R (R u70 Z297 70) u78 78)⟩,⟨(R u87 Z1193 87),(R Z4702 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z1892 45),(R Z5688 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),Z6838,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z483,Z3545,Z7792,Z483⟩,⟨Z1342,(R Z4906 u78 78),Z1342,Z1342⟩,⟨Z2067,Z6124,Z2067,Z2067⟩,⟨Z2816,Z7201,Z2816,Z2816⟩⟩,⟨⟨(R u16 Z782 16),Z3762,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1517,(R Z5101 u78 78),Z1517,Z1517⟩,⟨(R u107 Z2239 107),Z6428,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2890,Z7422,Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z139,Z3171,Z7569,Z139⟩,⟨Z1096,(R Z4144 u78 78),Z1096,Z1096⟩,⟨Z1778,(R Z5326 u84 84),Z1778,Z1778⟩,⟨Z2522,Z6749,Z2522,Z2522⟩⟩,⟨⟨(R u87 Z334 87),Z3319,Z7678,(R u87 Z334 87)⟩,⟨(R u32 Z1219 32),(R (R Z4752 u78 78) u84 84),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1975,(R Z5797 u112 112),Z1975,Z1975⟩,⟨(R u113 Z2718 113),Z6869,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3593,Z7814,(R u43 Z522 43)⟩,⟨(R Z1383 u28 28),(R Z4946 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2096 u112 112),Z6212,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2841,Z7236,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3813,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1534 32),(R (R Z5133 u78 78) u112 112),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u45 Z2301 45),Z6470,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2965,Z7440,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z3011 43),Z7472,(R u65 Z21 65)⟩,⟨Z928,Z3866,Z928,Z928⟩,⟨(R u32 Z1579 32),(R (R Z5167 u78 78) u112 112),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u45 Z2330 45),Z6578,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3204,Z7608,(R Z190 u84 84)⟩,⟨Z1132,(R Z4234 u112 112),Z1132,Z1132⟩,⟨Z1856,(R (R Z5411 u84 84) u112 112),Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6794,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z372,Z3417,Z7711,Z372⟩,⟨Z1287,(R (R Z4794 u84 84) u112 112),Z1287,Z1287⟩,⟨Z2025,Z5862,Z2025,Z2025⟩,⟨Z2768,Z7098,Z2768,Z2768⟩⟩,⟨⟨(R u92 Z607 92),Z3671,Z7848,(R u92 Z607 92)⟩,⟨Z1468,(R Z5061 u78 78),Z1468,Z1468⟩,⟨Z2199,Z6336,Z2199,Z2199⟩,⟨Z2861,Z7279,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 (R u92 Z3085 92) 124),Z7492,(R u1 Z39 1)⟩,⟨(R u87 Z981 87),(R Z3979 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u32 Z1627 32),(R Z5192 u78 78),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6616,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3241,Z7637,(R u65 Z237 65)⟩,⟨(R u87 Z1181 87),Z4512,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1878,(R Z5593 u112 112),Z1878,Z1878⟩,⟨(R u113 Z2617 113),Z6821,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3501,Z7780,(R u65 Z437 65)⟩,⟨Z1324,(R Z4878 u112 112),Z1324,Z1324⟩,⟨Z2055,Z6000,Z2055,Z2055⟩,⟨Z2784,Z7162,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z732 16),Z3718,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1501,(R (R Z5081 u78 78) u84 84),Z1501,Z1501⟩,⟨(R u107 Z2226 107),Z6394,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2878,Z7409,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 Z3137 109),Z7539,(R u1 Z91 1)⟩,⟨(R Z1065 u23 23),(R Z4102 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1742,(R Z5280 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2509 113),Z6686,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,(R u32 Z3274 32),Z7664,Z309⟩,⟨(R u87 Z1197 87),Z4714,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z1930 109),(R Z5701 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2671 124),Z6851,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z495,Z3553,Z7796,Z495⟩,⟨(R u92 Z1346 92),(R Z4912 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2073,Z6142,Z2073,Z2073⟩,⟨(R u87 Z2820 87),Z7214,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u16 Z786 16),Z3767,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u32 Z1521 32),(R Z5119 u78 78),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u43 Z2244 43),Z6438,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2902 49),Z7427,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z160,Z3181,Z7573,Z160⟩,⟨Z1102,(R Z4158 u78 78),Z1102,Z1102⟩,⟨Z1782,(R (R Z5368 u84 84) u112 112),Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z6759,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z341,Z3325,Z7682,Z341⟩,⟨(R u87 Z1230 87),(R Z4757 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1981,(R Z5810 u112 112),Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6873,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3614,Z7823,(R u107 Z545 107)⟩,⟨(R u92 Z1389 92),(R Z4986 u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R Z2101 u112 112),Z6232,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2845,Z7242,Z2845,Z2845⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3820,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1539,(R Z5139 u78 78),Z1539,Z1539⟩,⟨(R u45 Z2312 45),Z6478,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2973 124),Z7454,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 (R u107 Z3031 107) 124),Z7477,(R u65 Z25 65)⟩,⟨(R Z933 u84 84),Z3876,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1591,(R (R Z5173 u78 78) u112 112),Z1591,Z1591⟩,⟨(R u45 Z2334 45),Z6586,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3208,Z7618,Z194⟩,⟨Z1136,(R Z4270 u84 84),Z1136,Z1136⟩,⟨Z1862,(R Z5438 u112 112),Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z6800,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 Z383 70),Z3452,Z7723,(R u70 Z383 70)⟩,⟨Z1301,(R Z4808 u112 112),Z1301,Z1301⟩,⟨Z2041,Z5871,Z2041,Z2041⟩,⟨Z2772,Z7112,Z2772,Z2772⟩⟩,⟨⟨(R u45 Z628 45),Z3682,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1487,(R Z5066 u78 78),Z1487,Z1487⟩,⟨Z2203,Z6346,Z2203,Z2203⟩,⟨Z2866,Z7285,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u124 (R u92 Z3093 92) 124),Z7510,(R u70 (R u65 Z62 65) 70)⟩,⟨Z993,Z4008,Z993,Z993⟩,⟨(R u32 Z1634 32),(R Z5201 u84 84),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u16 Z2455 16),Z6628,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u70 Z283 70),Z3258,Z7642,(R u70 Z283 70)⟩,⟨(R u87 Z1185 87),Z4596,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1882,Z5626,Z1882,Z1882⟩,⟨Z2647,Z6825,Z2647,Z2647⟩⟩,⟨⟨Z455,Z3510,Z7784,Z455⟩,⟨(R Z1328 u28 28),(R Z4889 u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2059,Z6010,Z2059,Z2059⟩,⟨Z2795,Z7191,Z2795,Z2795⟩⟩,⟨⟨(R Z773 u80 80),Z3733,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1506,(R (R Z5086 u78 78) u84 84),Z1506,Z1506⟩,⟨(R u107 Z2230 107),Z6404,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2882,Z7414,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3145 109),Z7545,(R u65 Z116 65)⟩,⟨(R u87 Z1071 87),Z4116,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1756,Z5294,Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z6696,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z324 u23 23),(R u32 Z3284 32),Z7668,(R Z324 u23 23)⟩,⟨Z1201,(R Z4733 u78 78),Z1201,Z1201⟩,⟨Z1955,(R Z5738 u112 112),Z1955,Z1955⟩,⟨(R u49 Z2686 49),Z6856,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z505,Z3563,Z7803,Z505⟩,⟨Z1352,(R (R Z4916 u78 78) u112 112),Z1352,Z1352⟩,⟨Z2079,Z6176,Z2079,Z2079⟩,⟨Z2827,Z7226,Z2827,Z2827⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z3774,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1526,(R Z5123 u78 78),Z1526,Z1526⟩,⟨(R u107 Z2270 107),Z6457,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2937 113),Z7431,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z164,Z3188,Z7577,Z164⟩,⟨Z1110,(R Z4166 u78 78),Z1110,Z1110⟩,⟨(R u107 Z1815 107),(R Z5386 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6780,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3337,Z7687,(R u87 Z345 87)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z4762 u78 78),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z1986,(R Z5823 u112 112),Z1986,Z1986⟩,⟨Z2748,Z6877,Z2748,Z2748⟩⟩,⟨⟨(R u107 Z554 107),Z3619,Z7834,(R u107 Z554 107)⟩,⟨(R u92 Z1393 92),Z5023,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6302,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2849,Z7258,Z2849,Z2849⟩⟩,⟨⟨Z883,Z3825,Z883,Z883⟩,⟨Z1554,(R (R Z5143 u78 78) u112 112),Z1554,Z1554⟩,⟨(R u109 Z2316 109),Z6488,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2979,Z7458,Z2979,Z2979⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z2987 124),Z7463,(R u1 Z5 1)⟩,⟨Z901,Z3831,Z901,Z901⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5158 u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z174,Z3196,Z7598,Z174⟩,⟨(R u70 Z1124 70),(R (R Z4172 u78 78) u112 112),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u107 Z1830 107),(R Z5393 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),Z6786,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z359,Z3359,Z7703,Z359⟩,⟨Z1275,(R Z4768 u84 84),Z1275,Z1275⟩,⟨Z1996,Z5837,Z1996,Z1996⟩,⟨Z2755,Z7073,Z2755,Z2755⟩⟩,⟨⟨Z565,Z3637,Z7839,Z565⟩,⟨(R u92 Z1442 92),(R Z5042 u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2175,Z6316,Z2175,Z2175⟩,⟨Z2854,Z7267,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u107 Z3042 107),Z7482,(R u65 Z30 65)⟩,⟨(R Z957 u23 23),Z3883,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1613 87),(R Z5181 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2339 45),Z6598,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3232,Z7626,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1143,(R Z4350 u112 112),Z1143,Z1143⟩,⟨Z1869,Z5484,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6806,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3489,Z7772,(R u70 Z392 70)⟩,⟨Z1307,(R Z4854 u112 112),Z1307,Z1307⟩,⟨Z2048,Z5976,Z2048,Z2048⟩,⟨Z2777,Z7140,Z2777,Z2777⟩⟩,⟨⟨(R u109 Z660 109),Z3707,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1494,(R Z5072 u78 78),Z1494,Z1494⟩,⟨(R u43 Z2213 43),Z6366,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2871,Z7400,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u124 (R u92 Z3098 92) 124),Z7531,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1002,(R Z4052 u78 78),Z1002,Z1002⟩,⟨(R u32 (R Z1647 u28 28) 32),(R Z5242 u112 112),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨(R u49 Z2496 49),Z6660,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3263,Z7656,(R (R u70 Z294 70) u78 78)⟩,⟨(R u87 Z1190 87),(R Z4676 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1887,(R Z5658 u112 112),Z1887,Z1887⟩,⟨(R Z2654 u60 60),Z6834,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z477,Z3524,Z7789,Z477⟩,⟨(R u92 Z1336 92),Z4900,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2064,Z6102,Z2064,Z2064⟩,⟨(R Z2811 u23 23),Z7197,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u16 Z779 16),Z3759,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1514,(R (R Z5097 u78 78) u112 112),Z1514,Z1514⟩,⟨(R u107 Z2236 107),Z6420,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2887,Z7419,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3158,Z7560,(R u65 Z127 65)⟩,⟨(R u87 Z1083 87),(R Z4138 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1772,Z5308,Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z6739,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z331,(R (R Z3314 u96 96) u112 112),Z7675,Z331⟩,⟨(R u32 Z1216 32),Z4749,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1969 u6 6),Z5789,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2712 113),Z6863,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3575,Z7809,(R Z510 u78 78)⟩,⟨Z1377,Z4922,Z1377,Z1377⟩,⟨Z2088,Z6198,Z2088,Z2088⟩,⟨(R u87 Z2833 87),Z7232,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z3800,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 Z1531 32),(R Z5130 u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6466,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2956,Z7437,Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2991,Z7468,(R u1 Z18 1)⟩,⟨Z907,Z3848,Z907,Z907⟩,⟨(R u32 Z1575 32),(R Z5164 u78 78),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2326 109),Z6574,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z182,Z3200,Z7602,Z182⟩,⟨(R u70 Z1129 70),(R Z4184 u78 78),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1850,(R Z5404 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6790,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z363,Z3388,Z7707,Z363⟩,⟨Z1281,(R Z4791 u84 84),Z1281,Z1281⟩,⟨Z2020,(R Z5853 u112 112),Z2020,Z2020⟩,⟨Z2762,Z7086,Z2762,Z2762⟩⟩,⟨⟨(R u92 Z594 92),Z3653,Z7844,(R u92 Z594 92)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R Z5057 u78 78) u84 84),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨Z2194,Z6330,Z2194,Z2194⟩,⟨Z2858,Z7274,Z2858,Z2858⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3080 124),Z7487,Z35⟩,⟨(R Z962 u23 23),Z3898,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1617,(R (R Z5186 u78 78) u112 112),Z1617,Z1617⟩,⟨(R (R Z2381 u78 78) u112 112),Z6608,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z3237,Z7632,(R u65 Z231 65)⟩,⟨(R u87 Z1178 87),(R Z4494 u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1875,(R Z5502 u112 112),Z1875,Z1875⟩,⟨(R u113 Z2613 113),Z6813,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z3496,Z7777,Z406⟩,⟨Z1315,Z4872,Z1315,Z1315⟩,⟨Z2052,Z5993,Z2052,Z2052⟩,⟨Z2781,Z7158,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z683 16),Z3713,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1498,(R (R Z5077 u78 78) u84 84),Z1498,Z1498⟩,⟨(R u43 Z2223 43),Z6378,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2875,Z7406,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u45 Z3115 45),Z7536,(R u65 Z71 65)⟩,⟨Z1042,Z4092,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5263 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),Z6676,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R u32 Z3268 32),Z7661,(R (R u70 Z298 70) u78 78)⟩,⟨(R u87 Z1194 87),(R Z4704 u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z1899 45),(R Z5693 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u124 Z2665 124),Z6848,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z484,Z3546,Z7793,Z484⟩,⟨Z1343,(R Z4908 u78 78),Z1343,Z1343⟩,⟨Z2068,Z6134,Z2068,Z2068⟩,⟨(R u87 Z2817 87),Z7207,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z3763,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1518,(R Z5115 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2240 107),Z6430,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2891,Z7423,Z2891,Z2891⟩⟩⟩,⟨⟨⟨Z141,Z3173,Z7570,Z141⟩,⟨Z1097,(R Z4146 u78 78),Z1097,Z1097⟩,⟨Z1779,(R Z5341 u84 84),Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6752,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z335,Z3321,Z7679,Z335⟩,⟨Z1220,(R Z4753 u78 78),Z1220,Z1220⟩,⟨(R u70 Z1976 70),Z5798,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2719 113),Z6870,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3595,Z7817,(R u43 Z531 43)⟩,⟨(R Z1385 u28 28),(R (R Z4947 u84 84) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2097 u112 112),Z6214,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2842,Z7237,Z2842,Z2842⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3816,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1535 32),(R Z5134 u78 78),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u45 Z2309 45),Z6472,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2968 u60 60),Z7442,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u43 Z3016 43),Z7473,(R u65 Z22 65)⟩,⟨(R Z930 u84 84),Z3868,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u32 Z1582 32),(R Z5168 u78 78),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 Z2331 45),Z6580,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3205,Z7611,(R Z191 u84 84)⟩,⟨(R u70 Z1133 70),(R Z4236 u112 112),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1858,(R Z5413 u84 84),Z1858,Z1858⟩,⟨Z2574,Z6795,Z2574,Z2574⟩⟩,⟨⟨(R u16 Z373 16),Z3418,Z7714,(R u16 Z373 16)⟩,⟨Z1292,(R Z4795 u84 84),Z1292,Z1292⟩,⟨Z2029,(R Z5864 u112 112),Z2029,Z2029⟩,⟨Z2769,Z7101,Z2769,Z2769⟩⟩,⟨⟨(R u92 Z611 92),Z3672,Z7850,(R u92 Z611 92)⟩,⟨Z1471,(R Z5062 u78 78),Z1471,Z1471⟩,⟨Z2200,Z6340,Z2200,Z2200⟩,⟨Z2862,Z7281,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 (R u92 Z3087 92) 124),Z7503,(R u1 Z43 1)⟩,⟨(R Z986 u84 84),(R Z3980 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5195 u84 84),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6620,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3244,Z7638,(R u65 Z239 65)⟩,⟨(R u87 Z1182 87),(R Z4534 u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1879,(R Z5603 u112 112),Z1879,Z1879⟩,⟨Z2626,Z6822,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z3503,Z7781,(R u65 Z440 65)⟩,⟨Z1325,Z4879,Z1325,Z1325⟩,⟨Z2056,Z6002,Z2056,Z2056⟩,⟨Z2785,Z7188,Z2785,Z2785⟩⟩,⟨⟨Z764,Z3719,Z764,Z764⟩,⟨Z1503,(R (R Z5082 u78 78) u84 84),Z1503,Z1503⟩,⟨(R u107 Z2227 107),Z6398,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2879,Z7410,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 Z3139 109),Z7541,(R u1 Z100 1)⟩,⟨Z1067,(R Z4103 u112 112),Z1067,Z1067⟩,⟨Z1745,Z5281,Z1745,Z1745⟩,⟨(R u113 Z2510 113),Z6688,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3278,Z7665,(R Z321 u23 23)⟩,⟨(R u87 Z1198 87),Z4720,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z1931 109),Z5707,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u84 84),Z6852,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z499,Z3555,Z7797,Z499⟩,⟨(R u92 Z1347 92),(R Z4913 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2074,Z6156,Z2074,Z2074⟩,⟨Z2821,Z7215,Z2821,Z2821⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z3769,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 Z1522 32),(R Z5120 u78 78),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u43 Z2246 43),Z6442,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2921 113),Z7428,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z161,Z3182,Z7574,Z161⟩,⟨Z1104,(R Z4160 u78 78),Z1104,Z1104⟩,⟨Z1784,(R Z5372 u84 84),Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z6760,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3326,Z7683,(R u87 Z342 87)⟩,⟨(R u87 Z1231 87),(R Z4759 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u70 Z1982 70),Z5816,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2731,Z6874,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z547 107),Z3615,Z7828,(R u107 Z547 107)⟩,⟨(R u92 Z1390 92),(R Z4997 u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2102,Z6296,Z2102,Z2102⟩,⟨Z2846,Z7244,Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3821,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1544,(R Z5140 u78 78),Z1544,Z1544⟩,⟨(R u109 Z2313 109),Z6480,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2975 124),Z7455,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 (R u107 Z3033 107) 124),Z7478,(R u65 Z26 65)⟩,⟨Z934,Z3878,Z934,Z934⟩,⟨(R u87 Z1609 87),(R Z5174 u78 78),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2335 45),Z6588,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z205 1),Z3209,Z7619,(R u1 Z205 1)⟩,⟨(R u70 Z1137 70),(R Z4286 u84 84),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1863,Z5441,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6801,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z385,Z3456,Z7728,Z385⟩,⟨Z1302,Z4809,Z1302,Z1302⟩,⟨Z2043,Z5903,Z2043,Z2043⟩,⟨Z2773,Z7114,Z2773,Z2773⟩⟩,⟨⟨(R u45 Z634 45),Z3684,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1488,(R Z5067 u78 78),Z1488,Z1488⟩,⟨Z2204,Z6348,Z2204,Z2204⟩,⟨Z2867,Z7288,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 (R u92 Z3094 92) 124),Z7511,(R u65 Z63 65)⟩,⟨Z995,(R Z4030 u112 112),Z995,Z995⟩,⟨(R u32 (R u16 Z1635 16) 32),(R (R Z5203 u84 84) u112 112),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨Z2456,Z6634,Z2456,Z2456⟩⟩,⟨⟨(R u70 Z285 70),Z3259,Z7652,(R u70 Z285 70)⟩,⟨(R u87 Z1186 87),Z4616,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1883,Z5641,Z1883,Z1883⟩,⟨(R Z2650 u60 60),Z6827,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z459,Z3517,Z7785,Z459⟩,⟨(R Z1330 u28 28),(R Z4894 u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2060,Z6012,Z2060,Z2060⟩,⟨Z2801,Z7193,Z2801,Z2801⟩⟩,⟨⟨(R Z774 u80 80),Z3735,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1507,(R (R Z5087 u78 78) u84 84),Z1507,Z1507⟩,⟨(R u107 Z2232 107),Z6406,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2883,Z7415,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z3147 109),Z7552,(R u65 Z117 65)⟩,⟨(R u87 Z1072 87),Z4120,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1768,(R Z5298 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2515 113),Z6706,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z325 u23 23),(R u124 Z3291 124),Z7669,(R Z325 u23 23)⟩,⟨(R u32 Z1212 32),Z4734,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1964,Z5741,Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z6857,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3564,Z7804,(R Z506 u78 78)⟩,⟨Z1353,(R Z4917 u78 78),Z1353,Z1353⟩,⟨Z2081,Z6178,Z2081,Z2081⟩,⟨(R u87 Z2828 87),Z7227,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u16 Z792 16),Z3793,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1527,(R Z5125 u78 78),Z1527,Z1527⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6458,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2942,Z7432,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z165,Z3189,Z7582,Z165⟩,⟨Z1113,(R Z4168 u78 78),Z1113,Z1113⟩,⟨(R u107 Z1818 107),(R Z5388 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6781,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3351,Z7697,(R u87 Z346 87)⟩,⟨Z1254,(R (R Z4763 u78 78) u112 112),Z1254,Z1254⟩,⟨(R u70 Z1987 70),(R Z5828 u112 112),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2749,Z6879,Z2749,Z2749⟩⟩,⟨⟨(R u107 Z556 107),Z3620,Z7835,(R u107 Z556 107)⟩,⟨(R u92 Z1394 92),(R Z5024 u112 112),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6304,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,Z7260,Z2850,Z2850⟩⟩,⟨⟨Z894,Z3826,Z894,Z894⟩,⟨Z1563,(R Z5144 u78 78),Z1563,Z1563⟩,⟨(R u109 Z2317 109),Z6490,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2983 124),Z7459,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z2988 124),Z7464,(R u1 Z7 1)⟩,⟨Z904,Z3842,Z904,Z904⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z5160 u78 78) u112 112),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2323 109),Z6530,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z176,Z3197,Z7599,Z176⟩,⟨Z1125,(R Z4174 u78 78),Z1125,Z1125⟩,⟨Z1833,(R Z5396 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6787,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,Z3382,Z7704,Z360⟩,⟨Z1276,Z4771,Z1276,Z1276⟩,⟨Z2006,(R Z5843 u112 112),Z2006,Z2006⟩,⟨Z2756,Z7076,Z2756,Z2756⟩⟩,⟨⟨(R u16 Z576 16),Z3639,Z7841,(R u16 Z576 16)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5047 u112 112),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨Z2176,Z6320,Z2176,Z2176⟩,⟨Z2855,Z7270,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z3044 107),Z7483,(R u65 Z31 65)⟩,⟨(R Z958 u23 23),Z3884,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1614,(R Z5182 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2360 109),Z6599,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3234,Z7627,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1175 87),(R Z4352 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1870,Z5490,Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6809,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3491,Z7774,(R u70 Z395 70)⟩,⟨Z1312,Z4868,Z1312,Z1312⟩,⟨Z2049,Z5978,Z2049,Z2049⟩,⟨Z2778,Z7141,Z2778,Z2778⟩⟩,⟨⟨(R u109 Z663 109),Z3708,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1495,(R (R Z5073 u78 78) u84 84),Z1495,Z1495⟩,⟨(R u43 Z2214 43),Z6368,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,Z7402,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u124 Z3099 124),Z7533,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1005,Z4076,Z1005,Z1005⟩,⟨Z1678,Z5247,Z1678,Z1678⟩,⟨(R u49 Z2499 49),Z6668,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3264,Z7657,(R (R u70 Z295 70) u78 78)⟩,⟨(R u87 Z1191 87),(R Z4694 u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1888,Z5662,Z1888,Z1888⟩,⟨(R u124 Z2659 124),Z6835,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z478,Z3525,Z7790,Z478⟩,⟨(R u92 Z1337 92),(R Z4904 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2065,Z6112,Z2065,Z2065⟩,⟨(R Z2812 u23 23),Z7198,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z3760,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1515,(R Z5098 u78 78),Z1515,Z1515⟩,⟨(R u107 Z2237 107),Z6422,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2888,Z7420,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3163,Z7566,(R u65 Z128 65)⟩,⟨Z1093,(R Z4140 u78 78),Z1093,Z1093⟩,⟨Z1774,Z5309,Z1774,Z1774⟩,⟨(R u113 Z2520 113),Z6742,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3317,Z7676,(R u87 Z332 87)⟩,⟨Z1217,Z4750,Z1217,Z1217⟩,⟨Z1970,(R Z5791 u112 112),Z1970,Z1970⟩,⟨(R u113 Z2713 113),Z6865,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3589,Z7810,(R Z511 u78 78)⟩,⟨(R Z1381 u28 28),(R Z4932 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2091,Z6204,Z2091,Z2091⟩,⟨Z2834,Z7233,Z2834,Z2834⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z3810,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1532 32),(R Z5131 u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u45 Z2299 45),Z6468,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2963,Z7438,Z2963,Z2963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2997,Z7469,(R u65 Z19 65)⟩,⟨Z908,Z3854,Z908,Z908⟩,⟨(R u32 Z1576 32),(R Z5165 u78 78),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2327 109),Z6576,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z185,Z3201,Z7603,Z185⟩,⟨Z1130,(R Z4186 u78 78),Z1130,Z1130⟩,⟨Z1852,(R (R Z5408 u84 84) u112 112),Z1852,Z1852⟩,⟨(R u113 Z2556 113),Z6791,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3390,Z7708,(R u16 Z370 16)⟩,⟨Z1283,(R Z4792 u84 84),Z1283,Z1283⟩,⟨Z2021,(R Z5855 u112 112),Z2021,Z2021⟩,⟨Z2763,Z7089,Z2763,Z2763⟩⟩,⟨⟨(R u92 Z599 92),Z3654,Z7845,(R u92 Z599 92)⟩,⟨Z1466,(R Z5058 u78 78),Z1466,Z1466⟩,⟨Z2196,Z6332,Z2196,Z2196⟩,⟨Z2859,Z7277,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 (R u92 Z3082 92) 124),Z7488,(R u1 Z37 1)⟩,⟨(R u87 Z979 87),Z3976,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1618 87),(R Z5188 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6612,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3238,Z7634,(R u65 Z232 65)⟩,⟨(R u87 Z1179 87),(R Z4496 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1876,Z5504,Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z6814,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3498,Z7778,(R u1 Z414 1)⟩,⟨Z1316,Z4874,Z1316,Z1316⟩,⟨Z2053,Z5994,Z2053,Z2053⟩,⟨Z2782,Z7159,Z2782,Z2782⟩⟩,⟨⟨(R Z696 u6 6),Z3715,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1499,(R (R Z5079 u78 78) u84 84),Z1499,Z1499⟩,⟨(R u43 Z2224 43),Z6384,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2876,Z7407,Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z88,(R u45 Z3121 45),Z7537,Z88⟩,⟨(R Z1063 u23 23),Z4100,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5267,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),Z6678,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3272,Z7662,(R (R u70 Z299 70) u78 78)⟩,⟨(R u87 Z1195 87),(R Z4706 u112 112),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z1918 109),(R Z5698 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,Z6849,Z2666,Z2666⟩⟩,⟨⟨Z488,Z3547,Z7794,Z488⟩,⟨(R u92 Z1344 92),(R Z4909 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2069,Z6136,Z2069,Z2069⟩,⟨Z2818,Z7208,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z784 16),Z3764,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1519,(R Z5116 u78 78),Z1519,Z1519⟩,⟨(R u107 Z2241 107),Z6434,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2892,Z7425,Z2892,Z2892⟩⟩⟩,⟨⟨⟨Z158,Z3175,Z7571,Z158⟩,⟨Z1099,(R Z4148 u78 78),Z1099,Z1099⟩,⟨Z1780,(R (R Z5347 u84 84) u112 112),Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6753,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3322,Z7680,(R u87 Z336 87)⟩,⟨(R u32 Z1221 32),(R Z4755 u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u70 Z1979 70),(R Z5807 u112 112),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2720 113),Z6871,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3601,Z7819,(R u43 Z532 43)⟩,⟨(R u92 Z1387 92),(R Z4950 u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2099 u112 112),Z6218,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2843,Z7239,Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3817,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1536,(R Z5136 u78 78),Z1536,Z1536⟩,⟨(R u45 Z2310 45),Z6474,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2970 u60 60),Z7443,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u43 Z3018 43),Z7474,(R u65 Z23 65)⟩,⟨(R Z931 u84 84),Z3874,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1584,(R Z5170 u78 78),Z1584,Z1584⟩,⟨(R u45 Z2332 45),Z6582,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3206,Z7613,(R Z192 u84 84)⟩,⟨Z1134,(R Z4262 u84 84),Z1134,Z1134⟩,⟨Z1859,(R Z5414 u84 84),Z1859,Z1859⟩,⟨Z2575,Z6797,Z2575,Z2575⟩⟩,⟨⟨(R u70 Z380 70),Z3434,Z7719,(R u70 Z380 70)⟩,⟨Z1293,(R Z4797 u84 84),Z1293,Z1293⟩,⟨Z2032,(R Z5865 u112 112),Z2032,Z2032⟩,⟨Z2770,Z7103,Z2770,Z2770⟩⟩,⟨⟨(R Z613 u80 80),Z3675,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1472,(R Z5064 u78 78),Z1472,Z1472⟩,⟨Z2201,Z6342,Z2201,Z2201⟩,⟨Z2864,Z7282,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3089 124),Z7506,(R u1 Z44 1)⟩,⟨Z990,Z3984,Z990,Z990⟩,⟨(R u32 Z1629 32),(R Z5196 u84 84),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6624,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u70 Z276 70),Z3246,Z7639,(R u70 Z276 70)⟩,⟨(R u87 Z1183 87),(R Z4536 u112 112),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1880,Z5606,Z1880,Z1880⟩,⟨Z2628,Z6823,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3505,Z7782,(R u65 Z446 65)⟩,⟨Z1326,(R Z4884 u112 112),Z1326,Z1326⟩,⟨Z2057,Z6006,Z2057,Z2057⟩,⟨Z2786,Z7189,Z2786,Z2786⟩⟩,⟨⟨Z767,Z3721,Z767,Z767⟩,⟨Z1504,(R (R (R Z5083 u78 78) u84 84) u112 112),Z1504,Z1504⟩,⟨(R u107 Z2228 107),Z6400,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2880,Z7411,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u109 Z3141 109),Z7542,(R u1 Z104 1)⟩,⟨(R Z1068 u23 23),(R Z4104 u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1754,(R Z5287 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z6690,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z322,(R u32 Z3279 32),Z7666,Z322⟩,⟨(R u87 Z1199 87),Z4730,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1939,Z5723,Z1939,Z1939⟩,⟨Z2681,Z6854,Z2681,Z2681⟩⟩,⟨⟨Z500,Z3557,Z7798,Z500⟩,⟨(R u92 Z1348 92),(R Z4914 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2076,Z6162,Z2076,Z2076⟩,⟨(R u87 Z2822 87),Z7218,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z3771,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u32 Z1523 32),(R Z5121 u78 78),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u43 Z2247 43),Z6446,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2928 113),Z7429,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z162,Z3185,Z7575,Z162⟩,⟨Z1106,(R Z4162 u78 78),Z1106,Z1106⟩,⟨(R u43 Z1789 43),(R Z5384 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z6762,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3327,Z7684,(R u87 Z343 87)⟩,⟨(R u87 Z1237 87),(R Z4760 u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u70 Z1984 70),(R Z5818 u112 112),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2734,Z6875,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z548 107),Z3617,Z7829,(R u107 Z548 107)⟩,⟨(R u92 Z1391 92),(R Z5007 u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6298,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z7246,Z2847,Z2847⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3823,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1550,(R Z5141 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2314 109),Z6482,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2976 124),Z7456,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 (R u107 Z3035 107) 124),Z7479,(R u65 Z27 65)⟩,⟨Z936,Z3880,Z936,Z936⟩,⟨Z1610,(R Z5176 u78 78),Z1610,Z1610⟩,⟨(R u45 Z2336 45),Z6592,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3210,Z7620,(R u1 Z206 1)⟩,⟨(R u70 Z1138 70),(R (R Z4294 u84 84) u112 112),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1864,(R Z5449 u112 112),Z1864,Z1864⟩,⟨(R u49 Z2590 49),Z6802,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z386,Z3458,Z7732,Z386⟩,⟨Z1304,Z4831,Z1304,Z1304⟩,⟨Z2044,Z5962,Z2044,Z2044⟩,⟨Z2774,Z7117,Z2774,Z2774⟩⟩,⟨⟨(R u45 Z638 45),Z3686,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1489,(R (R Z5068 u78 78) u112 112),Z1489,Z1489⟩,⟨Z2205,Z6350,Z2205,Z2205⟩,⟨Z2868,Z7292,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3095 124),Z7514,(R u65 Z64 65)⟩,⟨Z996,(R Z4032 u112 112),Z996,Z996⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5206 u84 84),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u49 Z2490 49),Z6638,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u70 Z286 70),Z3260,Z7653,(R u70 Z286 70)⟩,⟨(R u87 Z1187 87),Z4624,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1884,(R Z5643 u112 112),Z1884,Z1884⟩,⟨Z2651,Z6828,Z2651,Z2651⟩⟩,⟨⟨Z469,Z3519,Z7786,Z469⟩,⟨(R Z1333 u28 28),(R Z4896 u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2061,Z6016,Z2061,Z2061⟩,⟨Z2804,Z7194,Z2804,Z2804⟩⟩,⟨⟨(R Z775 u80 80),Z3739,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1509,(R Z5089 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2233 107),Z6414,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2884,Z7416,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 Z3150 109),Z7556,(R u65 Z118 65)⟩,⟨Z1076,(R Z4122 u78 78),Z1076,Z1076⟩,⟨Z1769,(R Z5303 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2516 113),Z6708,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z328,Z3292,Z7672,Z328⟩,⟨Z1213,(R Z4735 u84 84),Z1213,Z1213⟩,⟨(R Z1965 u6 6),(R Z5743 u112 112),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2694 49),Z6858,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3569,Z7805,(R Z507 u78 78)⟩,⟨Z1358,(R Z4919 u78 78),Z1358,Z1358⟩,⟨Z2082,Z6182,Z2082,Z2082⟩,⟨(R u87 Z2829 87),Z7229,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z3794,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨Z1528,(R Z5126 u78 78),Z1528,Z1528⟩,⟨(R u107 Z2272 107),Z6460,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2946,Z7433,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z166,Z3191,Z7584,Z166⟩,⟨(R Z1121 u6 6),(R (R Z4169 u78 78) u112 112),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u107 Z1819 107),(R Z5389 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6782,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z348,Z3352,Z7699,Z348⟩,⟨Z1255,(R Z4764 u78 78),Z1255,Z1255⟩,⟨(R u70 Z1988 70),(R Z5830 u112 112),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2750,Z6880,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z557 107),Z3632,Z7836,(R u107 Z557 107)⟩,⟨(R u92 Z1395 92),(R Z5031 u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6306,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2851,Z7261,Z2851,Z2851⟩⟩,⟨⟨Z895,Z3828,Z895,Z895⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5146 u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2319 109),Z6492,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2984 124),Z7460,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41199 ok41199)
