import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29249 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210235) (lf 3589) (lf 3589)) (node (lf 31590276779) (lf 45670446) (lf 31590276779) (lf 31590276779)) (node (lf 14114132489) (lf 14525089216562) (lf 14114132489) (lf 14114132489)) (node (lf 31333140680) (lf 9019454172193834) (lf 31333140680) (lf 31333140680))) (node (node (lf 4758337232222555140) (lf 213369) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 88208) (lf 66649200) (lf 88208) (lf 88208)) (node (lf 32132931271) (lf 6696318960945160) (lf 32132931271) (lf 32132931271)) (node (lf 17343765073) (lf 8176268870715454) (lf 17343765073) (lf 17343765073))) (node (node (lf 4463113) (lf 14044991363118) (lf 4463113) (lf 4463113)) (node (lf 64847543) (lf 12806281786422) (lf 64847543) (lf 64847543)) (node (lf 126675) (lf 8174200575511564) (lf 126675) (lf 126675)) (lf 8954181570909370)) (node (node (lf 49100427) (lf 27688737816) (lf 49100427) (lf 49100427)) (node (lf 16543263) (lf 14527763619852) (lf 16543263) (lf 16543263)) (node (lf 54887) (lf 9023986704902164) (lf 54887) (lf 54887)) (lf 33878641))) (node (node (node (lf 83595) (lf 202053) (lf 83595) (lf 83595)) (node (lf 14645746189) (lf 27696602166) (lf 14645746189) (lf 14645746189)) (node (lf 8177645701663940) (lf 16795921606716) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61707947) (lf 8388197054193706) (lf 61707947) (lf 61707947))) (node (node (lf 44898955) (lf 217471) (lf 44898955) (lf 44898955)) (node (lf 6556824359486610) (lf 12390743697438) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 15187877393) (lf 8174474916549640) (lf 15187877393) (lf 15187877393)) (node (lf 16808995413) (lf 9023582441102416) (lf 16808995413) (lf 16808995413))) (node (node (lf 47000211) (lf 27431583820) (lf 47000211) (lf 47000211)) (node (lf 5660817894048293914) (lf 27678261326) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56994505) (lf 7331287467587596) (lf 56994505) (lf 56994505)) (lf 34023004861)) (node (node (lf 20003) (lf 23126890526) (lf 20003) (lf 20003)) (node (lf 34275686047) (lf 14527765717012) (lf 34275686047) (lf 34275686047)) (node (lf 124611) (lf 8596691142857764) (lf 124611) (lf 124611)) (lf 220075))) (node (node (node (lf 39129733) (lf 207763) (lf 39129733) (lf 39129733)) (node (lf 31855037069) (lf 27432884296) (lf 31855037069) (lf 31855037069)) (node (lf 14651005453) (lf 17622168043588) (lf 14651005453) (lf 14651005453)) (node (lf 34019330733) (lf 9020142440708146) (lf 34019330733) (lf 34019330733))) (node (node (lf 27552717451) (lf 47269428) (lf 27552717451) (lf 27552717451)) (node (lf 10844766129644580) (lf 17475986579486) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 28105609360) (lf 8175849306094600) (lf 28105609360) (lf 28105609360)) (lf 17350255028404)) (node (node (lf 12389946041476) (lf 20438855696) (lf 12389946041476) (lf 12389946041476)) (node (lf 33737762475) (lf 15346490689544) (lf 33737762475) (lf 33737762475)) (node (lf 114379) (lf 8600948529221644) (lf 114379) (lf 114379)) (lf 17347436095)) (node (node (lf 15692245060258) (lf 47212584) (lf 15692245060258) (lf 15692245060258)) (node (lf 101059) (lf 15972892200996) (lf 101059) (lf 101059)) (node (lf 61196965) (lf 8176265381054500) (lf 61196965) (lf 61196965)) (lf 218399))) (node (node (node (lf 43848327) (lf 203117) (lf 43848327) (lf 43848327)) (node (lf 97967) (lf 54050894) (lf 97967) (lf 97967)) (node (lf 31864494733) (lf 17624990548084) (lf 31864494733) (lf 31864494733)) (node (lf 34288293551) (lf 8176268602279996) (lf 34288293551) (lf 34288293551))) (node (node (lf 45949575) (lf 83552) (lf 45949575) (lf 45949575)) (node (lf 25414683285) (lf 23116963884) (lf 25414683285) (lf 25414683285)) (node (lf 7755433910044820) (lf 9023572777425928) (lf 7755433910044820) (lf 7755433910044820)) (lf 13238136269760600)) (node (node (lf 48049799) (lf 34129116176) (lf 48049799) (lf 48049799)) (node (lf 32799277) (lf 16385201724424) (lf 32799277) (lf 32799277)) (node (lf 32815693) (lf 6626913899537428) (lf 32815693) (lf 32815693)) (lf 17347443321)) (node (node (lf 14103629349) (lf 27425544236) (lf 14103629349) (lf 14103629349)) (node (lf 8036082504795268) (lf 17622160179238) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64872167) (lf 9018903879504934) (lf 64872167) (lf 64872167)) (lf 199979)))) (node (node (node (node (lf 9739) (lf 205117) (lf 9739) (lf 9739)) (node (lf 8245948021818506) (lf 25011713076) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 31325523653) (lf 16795918985266) (lf 31325523653) (lf 31325523653)) (node (lf 29153899) (lf 8175716430542890) (lf 29153899) (lf 29153899))) (node (node (lf 27017941639) (lf 219513) (lf 27017941639) (lf 27017941639)) (node (lf 5514450355327091730) (lf 12803044298782) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 54367943) (lf 8385168833792008) (lf 54367943) (lf 54367943)) (node (lf 12956660216680528) (lf 9023580025183294) (lf 12956660216680528) (lf 12956660216680528))) (node (node (lf 38083209) (lf 14594749278262) (lf 38083209) (lf 38083209)) (node (lf 8668436843023510) (lf 17479744675898) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114327) (lf 6696731814679564) (lf 114327) (lf 114327)) (lf 17346910781)) (node (node (lf 41760407) (lf 39907352) (lf 41760407) (lf 41760407)) (node (lf 33324575) (lf 16383592160268) (lf 33324575) (lf 33324575)) (node (lf 118501) (lf 7329778860313636) (lf 118501) (lf 118501)) (lf 67501308))) (node (node (node (lf 6836920372497540) (lf 214345) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 62216875) (lf 47771702) (lf 62216875) (lf 62216875)) (node (lf 8177645701663880) (lf 14526166108222) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16806894181) (lf 8600952555753514) (lf 16806894181) (lf 16806894181))) (node (node (lf 104075) (lf 51191824) (lf 104075) (lf 104075)) (node (lf 8527424342803602) (lf 8949358694788126) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040392721) (lf 8175024672367624) (lf 13040392721) (lf 13040392721)) (node (lf 6705727369736931380) (lf 9023997979191400) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 76309) (lf 27700019278) (lf 76309) (lf 76309)) (node (lf 25685227163) (lf 33855430752) (lf 25685227163) (lf 25685227163)) (node (lf 47691) (lf 9020137340434444) (lf 47691) (lf 47691)) (lf 34560400061)) (node (node (lf 85667) (lf 25005945886) (lf 85667) (lf 85667)) (node (lf 34275679903) (lf 17620544847892) (lf 34275679903) (lf 34275679903)) (node (lf 28627557) (lf 8315765919867940) (lf 28627557) (lf 28627557)) (lf 206089))) (node (node (node (lf 43326085) (lf 217441) (lf 43326085) (lf 43326085)) (node (lf 14910510631) (lf 52486216) (lf 14910510631) (lf 14910510631)) (node (lf 5984586550283113484) (lf 16385220598864) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17349179197612) (lf 9021516830253106) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 27560059533) (lf 48842298) (lf 27560059533) (lf 27560059533)) (node (lf 47539861) (lf 24188577832) (lf 47539861) (lf 47539861)) (node (lf 108227) (lf 8598474091169800) (lf 108227) (lf 108227)) (lf 126583)) (node (node (lf 14592727393412) (lf 23391656976) (lf 14592727393412) (lf 14592727393412)) (node (lf 8809175004828826) (lf 14525078206472) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128723) (lf 9023435875342348) (lf 128723) (lf 128723)) (lf 6886012573489609790)) (node (node (lf 7394316839) (lf 53516328) (lf 7394316839) (lf 7394316839)) (node (lf 11428729413) (lf 16385209064484) (lf 11428729413) (lf 11428729413)) (node (lf 64342725) (lf 8599302482993188) (lf 64342725) (lf 64342725)) (lf 202021))) (node (node (node (lf 102023) (lf 205711) (lf 102023) (lf 102023)) (node (lf 32123999911) (lf 34145369166) (lf 32123999911) (lf 32123999911)) (node (lf 31867640461) (lf 6624300948789256) (lf 31867640461) (lf 31867640461)) (node (lf 17486886587598) (lf 8317830725410876) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 54353553) (lf 99952) (lf 54353553) (lf 54353553)) (node (lf 8597930391455892) (lf 14042152343598) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 45639) (lf 5851894561392652) (lf 45639) (lf 45639)) (lf 33356411)) (node (node (lf 40185481) (lf 14038125811728) (lf 40185481) (lf 40185481)) (node (lf 34006726317) (lf 14519710525452) (lf 34006726317) (lf 34006726317)) (node (lf 49759) (lf 9019451219403796) (lf 49759) (lf 49759)) (lf 17347441249)) (node (node (lf 87595) (lf 45146156) (lf 87595) (lf 87595)) (node (lf 20746823) (lf 14525355555882) (lf 20746823) (lf 20746823)) (node (lf 60657319) (lf 8316453383075878) (lf 60657319) (lf 60657319)) (lf 208171)))) (node (node (node (node (lf 71301) (lf 213313) (lf 71301) (lf 71301)) (node (lf 6051088909) (lf 47235124) (lf 6051088909) (lf 6051088909)) (node (lf 28104297097) (lf 14526165583932) (lf 28104297097) (lf 28104297097)) (node (lf 62773995) (lf 9020141366966314) (lf 62773995) (lf 62773995))) (node (node (lf 10464723799172) (lf 212349) (lf 10464723799172) (lf 10464723799172)) (node (lf 25146780339) (lf 17475986542622) (lf 25146780339) (lf 25146780339)) (node (lf 107089) (lf 6626087655197704) (lf 107089) (lf 107089)) (node (lf 65923827) (lf 8388200543854660) (lf 65923827) (lf 65923827))) (node (node (lf 107153) (lf 26894712904) (lf 107153) (lf 107153)) (node (lf 93336) (lf 14183080959048) (lf 93336) (lf 93336)) (node (lf 8670640303869078) (lf 8385581687526412) (lf 8670640303869078) (lf 8670640303869078)) (lf 6849983639570135100)) (node (node (lf 25443865) (lf 8877339877325848) (lf 25443865) (lf 25443865)) (node (lf 8470158879) (lf 17622153363468) (lf 8470158879) (lf 8470158879)) (node (lf 117411) (lf 9018628733160484) (lf 117411) (lf 117411)) (lf 197891))) (node (node (node (lf 18092549) (lf 210255) (lf 18092549) (lf 18092549)) (node (lf 49633957) (lf 27429214266) (lf 49633957) (lf 49633957)) (node (lf 54368971) (lf 16385215880254) (lf 54368971) (lf 54368971)) (node (lf 16805829165) (lf 9023577340828714) (lf 16805829165) (lf 16805829165))) (node (node (lf 10339228171) (lf 26212360216) (lf 10339228171) (lf 10339228171)) (node (lf 15719492147) (lf 13765131145246) (lf 15719492147) (lf 15719492147)) (node (lf 15187874321) (lf 7331286930716680) (lf 15187874321) (lf 15187874321)) (lf 34021435093)) (node (node (lf 9716666117399556) (lf 17483252431956) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 33738290867) (lf 17488603052128) (lf 33738290867) (lf 33738290867)) (node (lf 63003) (lf 8176262159829004) (lf 63003) (lf 63003)) (lf 34019326653)) (node (node (lf 7125357093) (lf 28495620126) (lf 7125357093) (lf 7125357093)) (node (lf 17480431525022) (lf 15347303339044) (lf 17480431525022) (lf 17480431525022)) (node (lf 28625477) (lf 7331290688813092) (lf 28625477) (lf 28625477)) (lf 203021))) (node (node (node (lf 51726981) (lf 197987) (lf 51726981) (lf 51726981)) (node (lf 20768062201382) (lf 27702369356) (lf 20768062201382) (lf 20768062201382)) (node (lf 28105348749) (lf 17623379935336) (lf 28105348749) (lf 28105348749)) (node (lf 122479) (lf 9023578414570546) (lf 122479) (lf 122479))) (node (node (lf 7189451020506244) (lf 53516323) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 32930883237) (lf 26868748328) (lf 32930883237) (lf 32930883237)) (node (lf 15727897109) (lf 8388192490790920) (lf 15727897109) (lf 15727897109)) (lf 66973427)) (node (node (lf 40185491) (lf 26881331216) (lf 40185491) (lf 40185491)) (node (lf 16021045) (lf 14311926571016) (lf 16021045) (lf 16021045)) (node (lf 128667) (lf 6625951826855956) (lf 128667) (lf 128667)) (lf 34560925375)) (node (node (lf 5299825683971458054) (lf 61480) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28642218693) (lf 15349988228134) (lf 28642218693) (lf 28642218693)) (node (lf 118375) (lf 9023164218658852) (lf 118375) (lf 118375)) (lf 197927))) (node (node (node (lf 5507387911) (lf 216433) (lf 5507387911) (lf 5507387911)) (node (lf 62742183) (lf 33878505556) (lf 62742183) (lf 62742183)) (node (lf 8318658068976780) (lf 8313150821636104) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 17486885526702) (lf 8389848737566780) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 54345351) (lf 66160252) (lf 54345351) (lf 54345351)) (node (lf 10915272581735462) (lf 17340694589486) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 60951) (lf 6696319497816076) (lf 60951) (lf 60951)) (lf 66451187)) (node (node (lf 14863981684872) (lf 39866392) (lf 14863981684872) (lf 14863981684872)) (node (lf 33872508076) (lf 14522663326732) (lf 33872508076) (lf 33872508076)) (node (lf 114383) (lf 9020275853130772) (lf 114383) (lf 114383)) (lf 33881697)) (node (node (lf 5372023466279846922) (lf 24204830766) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 60661447) (lf 15352405205034) (lf 60661447) (lf 60661447)) (node (lf 16270021161) (lf 8177090283216934) (lf 16270021161) (lf 16270021161)) (lf 205107)))) (node (node (node (node (lf 71303) (lf 220481) (lf 71303) (lf 71303)) (node (lf 14641550861) (lf 34138553396) (lf 14641550861) (lf 14641550861)) (node (lf 31329723081) (lf 15971287879740) (lf 31329723081) (lf 31329723081)) (node (lf 65920747) (lf 7331841249937450) (lf 65920747) (lf 65920747))) (node (node (lf 71179) (lf 210303) (lf 71179) (lf 71179)) (node (lf 32664021683) (lf 11978424736798) (lf 32664021683) (lf 32664021683)) (node (lf 13040393801) (lf 9018624975064072) (lf 13040393801) (lf 13040393801)) (node (lf 8813030826419378) (lf 8319482677219408) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 54862473) (lf 14183643782220) (lf 54862473) (lf 54862473)) (node (lf 8471737899) (lf 14183622024268) (lf 8471737899) (lf 8471737899)) (node (lf 31769177) (lf 8315762698642444) (lf 31769177) (lf 31769177)) (lf 34560407277)) (node (node (lf 49689) (lf 13764325838872) (lf 49689) (lf 49689)) (node (lf 25684700831) (lf 14523739169812) (lf 25684700831) (lf 25684700831)) (node (lf 118435) (lf 7330053738222628) (lf 118435) (lf 118435)) (lf 203659))) (node (node (node (lf 9710085) (lf 212309) (lf 9710085) (lf 9710085)) (node (lf 62225069) (lf 48816186) (lf 62225069) (lf 62225069)) (node (lf 105037) (lf 15971289976900) (lf 105037) (lf 105037)) (node (lf 34019333837) (lf 8175717504284722) (lf 34019333837) (lf 34019333837))) (node (node (lf 9434640309819914) (lf 45172268) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 8201194005) (lf 14589766969374) (lf 8201194005) (lf 8201194005)) (node (lf 28105872017) (lf 8597924335351816) (lf 28105872017) (lf 28105872017)) (lf 34021419701)) (node (node (lf 24333593221) (lf 33874049120) (lf 24333593221) (lf 24333593221)) (node (lf 25684698779) (lf 14518635730952) (lf 25684698779) (lf 25684698779)) (node (lf 113355) (lf 8388193027661836) (lf 113355) (lf 113355)) (lf 9024618898766012)) (node (node (lf 5263726380768838660) (lf 33864349726) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 66111) (lf 15349987703844) (lf 66111) (lf 66111)) (node (lf 26511909) (lf 8597928093448228) (lf 26511909) (lf 26511909)) (lf 205077))) (node (node (node (lf 10235399) (lf 202089) (lf 10235399) (lf 10235399)) (node (lf 62742187) (lf 53538892) (lf 62742187) (lf 62742187)) (node (lf 29717011141) (lf 17623916806252) (lf 29717011141) (lf 29717011141)) (node (lf 17074789935) (lf 8316593774820412) (lf 17074789935) (lf 17074789935))) (node (node (lf 41755275) (lf 54101582) (lf 41755275) (lf 41755275)) (node (lf 64322229) (lf 6345167264046124) (lf 64322229) (lf 64322229)) (node (lf 6128983214411523092) (lf 8389841758244872) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 64868023)) (node (node (lf 41758355) (lf 37797904) (lf 41758355) (lf 41758355)) (node (lf 16793237045) (lf 15971274248200) (lf 16793237045) (lf 16793237045)) (node (lf 25475661) (lf 9018489146722324) (lf 25475661) (lf 25475661)) (lf 9024756338244798)) (node (node (lf 15829952974498) (lf 24204306476) (lf 15829952974498) (lf 15829952974498)) (node (lf 28641168005) (lf 16246160021542) (lf 28641168005) (lf 28641168005)) (node (lf 62771943) (lf 9023576535522340) (lf 62771943) (lf 62771943)) (lf 207143))) (node (node (node (lf 9808650761) (lf 205173) (lf 9808650761) (lf 9808650761)) (node (lf 89260) (lf 66123872) (lf 89260) (lf 89260)) (node (lf 6020685853485732934) (lf 7328538151626760) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195757137) (lf 9023442317793340) (lf 15195757137) (lf 15195757137))) (node (node (lf 14179607584906) (lf 27431573544) (lf 14179607584906) (lf 14179607584906)) (node (lf 48064167) (lf 13768086032436) (lf 48064167) (lf 48064167)) (node (lf 111303) (lf 8385169370662924) (lf 111303) (lf 111303)) (lf 66975467)) (node (node (lf 41760403) (lf 24467500056) (lf 41760403) (lf 41760403)) (node (lf 16545327) (lf 15349712975884) (lf 16545327) (lf 16545327)) (node (lf 6345578553394901072) (lf 9023162071175188) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 17346912865)) (node (node (lf 31587130027) (lf 27426068526) (lf 31587130027) (lf 31587130027)) (node (lf 102985) (lf 16383600024618) (lf 102985) (lf 102985)) (node (lf 6489131342348980264) (lf 9023439365003302) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 213303))))) (node (node (node (node (node (lf 5637) (lf 212283) (lf 5637) (lf 5637)) (node (lf 6556273527833738) (lf 45674542) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5912387943877872708) (lf 15349991373874) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61197512) (lf 6697972791801898) (lf 61197512) (lf 61197512))) (node (node (lf 4758337233296296964) (lf 214393) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 91699) (lf 66123896) (lf 91699) (lf 91699)) (node (lf 54894279) (lf 7329637663262728) (lf 54894279) (lf 54894279)) (node (lf 12956660217206888) (lf 8177093504442430) (lf 12956660217206888) (lf 12956660217206888))) (node (node (lf 10876099081) (lf 14594747181102) (lf 10876099081) (lf 10876099081)) (node (lf 48058007) (lf 8949636793922614) (lf 48058007) (lf 48058007)) (node (lf 108183) (lf 9018625511934988) (lf 108183) (lf 108183)) (lf 129661)) (node (node (lf 12803069781130) (lf 28494047256) (lf 12803069781130) (lf 12803069781130)) (node (lf 33324599) (lf 15971275296780) (lf 33324599) (lf 33324599)) (node (lf 58983) (lf 5992772710976548) (lf 58983) (lf 58983)) (lf 33878625))) (node (node (node (lf 99979) (lf 204101) (lf 99979) (lf 99979)) (node (lf 45438629) (lf 28501911606) (lf 45438629) (lf 45438629)) (node (lf 7614145052117128) (lf 16797532219452) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8812479994762410) (lf 9021515756511274) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 53287563) (lf 219519) (lf 53287563) (lf 53287563)) (node (lf 8527424343074466) (lf 8878852511131678) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 13040392777) (lf 9018899852973064) (lf 13040392777) (lf 13040392777)) (node (lf 16808995381) (lf 9023994757965904) (lf 16808995381) (lf 16808995381))) (node (node (lf 47001235) (lf 27431592012) (lf 47001235) (lf 47001235)) (node (lf 5660817894048289818) (lf 8954175500646478) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56994457) (lf 8175712404011020) (lf 56994457) (lf 56994457)) (lf 34560404205)) (node (node (lf 22051) (lf 23395327006) (lf 22051) (lf 22051)) (node (lf 25683648159) (lf 15971277393940) (lf 25683648159) (lf 25683648159)) (node (lf 100003) (lf 9018903611069476) (lf 100003) (lf 100003)) (lf 198921))) (node (node (node (lf 43324037) (lf 211297) (lf 43324037) (lf 43324037)) (node (lf 8316454338906252) (lf 27701320776) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 12502469133) (lf 15971293122640) (lf 12502469133) (lf 12502469133)) (node (lf 31869737645) (lf 8316592432643122) (lf 31869737645) (lf 31869737645))) (node (node (lf 27560057483) (lf 51210292) (lf 27560057483) (lf 27560057483)) (node (lf 10844766129644564) (lf 17338547105822) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 28105085072) (lf 9020274242518024) (lf 28105085072) (lf 28105085072)) (lf 16868812368052)) (node (node (lf 14588969297028) (lf 21244165136) (lf 14588969297028) (lf 14588969297028)) (node (lf 6697975103968410) (lf 14522125405192) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 128735) (lf 9023160997433356) (lf 128735) (lf 128735)) (lf 6886012574028586078)) (node (node (lf 15691169481860) (lf 47737896) (lf 15691169481860) (lf 15691169481860)) (node (lf 102083) (lf 16246159497252) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 8177090014781476) (lf 64346853) (lf 64346853)) (lf 203041))) (node (node (node (lf 52236935) (lf 207213) (lf 52236935) (lf 52236935)) (node (lf 62750383) (lf 54059086) (lf 62750383) (lf 62750383)) (node (lf 31867640517) (lf 17624993693812) (lf 31867640517) (lf 31867640517)) (node (lf 34288291535) (lf 8317006091683900) (lf 34288291535) (lf 34288291535))) (node (node (lf 54338183) (lf 49219) (lf 54338183) (lf 54338183)) (node (lf 32932981413) (lf 8878992097569838) (lf 32932981413) (lf 32932981413)) (node (lf 8600134121530516) (lf 9023985094289416) (lf 8600134121530516) (lf 8600134121530516)) (lf 13238136269754456)) (node (node (lf 78361) (lf 6415532250651664) (lf 78361) (lf 78361)) (node (lf 11126790997698604) (lf 16795907975176) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 58043085) (lf 7330601346556948) (lf 58043085) (lf 58043085)) (lf 17347443313)) (node (node (lf 14103629321) (lf 27693980716) (lf 14103629321) (lf 14103629321)) (node (lf 8036632260609156) (lf 14523744937002) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62770887) (lf 8175028698899494) (lf 62770887) (lf 62770887)) (lf 203051)))) (node (node (node (node (lf 34323) (lf 207165) (lf 34323) (lf 34323)) (node (lf 8245948290253962) (lf 26890768436) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 27030030985) (lf 17620552712242) (lf 27030030985) (lf 27030030985)) (node (lf 28628523) (lf 8316453919946794) (lf 28628523) (lf 28628523))) (node (node (lf 20573393541) (lf 221561) (lf 20573393541) (lf 20573393541)) (node (lf 5516420955310679586) (lf 13765120643102) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 62758603) (lf 9018487536109576) (lf 62758603) (lf 62758603)) (node (lf 124531) (lf 9023992342046782) (lf 124531) (lf 124531))) (node (node (lf 74381) (lf 14045667956808) (lf 74381) (lf 74381)) (node (lf 48065177) (lf 7262026287585352) (lf 48065177) (lf 48065177)) (node (lf 126663) (lf 7330050516997132) (lf 126663) (lf 126663)) (lf 16807942717)) (node (node (lf 50151067) (lf 33862776856) (lf 50151067) (lf 50151067)) (node (lf 8471211551) (lf 16385202773004) (lf 8471211551) (lf 8471211551)) (node (lf 120549) (lf 8174203796737060) (lf 120549) (lf 120549)) (lf 67501308))) (node (node (node (lf 68101) (lf 216393) (lf 68101) (lf 68101)) (node (lf 25412589221) (lf 33870641206) (lf 25412589221) (lf 25412589221)) (node (lf 8177645701662856) (lf 15350799829054) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16806894157) (lf 9023165023965226) (lf 16806894157) (lf 16806894157))) (node (node (lf 44906123) (lf 21915258896) (lf 44906123) (lf 44906123)) (node (lf 92725) (lf 12803058463774) (lf 92725) (lf 92725)) (node (lf 15187876369) (lf 9019449608791048) (lf 15187876369) (lf 15187876369)) (node (lf 6705586425683814452) (lf 9023586199198828) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 9714463336047620) (lf 28496937044) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 33738816187) (lf 34124390496) (lf 33738816187) (lf 33738816187)) (node (lf 63069) (lf 8175849842965516) (lf 63069) (lf 63069)) (lf 34560391869)) (node (node (lf 87715) (lf 26885001246) (lf 87715) (lf 87715)) (node (lf 13150432353438) (lf 17622155460628) (lf 13150432353438) (lf 13150432353438)) (node (lf 27576901) (lf 8597240898675748) (lf 27576901) (lf 27576901)) (lf 208137))) (node (node (node (lf 51714693) (lf 218465) (lf 51714693) (lf 51714693)) (node (lf 14914706987) (lf 52490312) (lf 14914706987) (lf 14914706987)) (node (lf 5984586550283110412) (lf 17620560576592) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 16317982808236) (lf 9023166097707058) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 27560057477) (lf 51213370) (lf 27560057477) (lf 27560057477)) (node (lf 64318131) (lf 24190674984) (lf 64318131) (lf 64318131)) (node (lf 124627) (lf 9020686559381512) (lf 124627) (lf 124627)) (lf 33354359)) (node (node (lf 14592728181380) (lf 24196966416) (lf 14592728181380) (lf 14592728181380)) (node (lf 8809037429298330) (lf 14525346642952) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 108187) (lf 9023573314296844) (lf 108187) (lf 108187)) (lf 34560931567)) (node (node (lf 5298136284355380230) (lf 55617576) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5840188786643076100) (lf 17620549042212) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342693) (lf 9021514951204900) (lf 64342693) (lf 64342693)) (lf 204069))) (node (node (node (lf 43855495) (lf 209263) (lf 43855495) (lf 43855495)) (node (lf 62742187) (lf 55623764) (lf 62742187) (lf 62742187)) (node (lf 8318658068976836) (lf 6905775927597064) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17486886587566) (lf 8388199470112828) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 45956747) (lf 83576) (lf 45956747) (lf 45956747)) (node (lf 93751) (lf 14591908161582) (lf 93751) (lf 93751)) (node (lf 61017) (lf 5992632050796556) (lf 61017) (lf 61017)) (lf 32831035)) (node (node (lf 40184457) (lf 14038130006032) (lf 40184457) (lf 40184457)) (node (lf 34006723245) (lf 14521858017292) (lf 34006723245) (lf 34006723245)) (node (lf 48719) (lf 8316450967156756) (lf 48719) (lf 48719)) (lf 33881721)) (node (node (lf 7931189803) (lf 45150252) (lf 7931189803) (lf 7931189803)) (node (lf 54366919) (lf 15349989276714) (lf 54366919) (lf 54366919)) (node (lf 8671741968485542) (lf 8597928361883686) (lf 8671741968485542) (lf 8671741968485542)) (lf 216367)))) (node (node (node (node (lf 75397) (lf 215361) (lf 75397) (lf 75397)) (node (lf 14641550885) (lf 47243316) (lf 14641550885) (lf 14641550885)) (node (lf 31329718981) (lf 15350799304764) (lf 31329718981) (lf 31329718981)) (node (lf 65919723) (lf 8175853869497386) (lf 65919723) (lf 65919723))) (node (node (lf 13763258682500) (lf 213919) (lf 13763258682500) (lf 13763258682500)) (node (lf 24609384083) (lf 6556271619103774) (lf 24609384083) (lf 24609384083)) (node (lf 10892384841) (lf 6696456399899656) (lf 10892384841) (lf 10892384841)) (node (lf 64349875) (lf 9021519246172228) (lf 64349875) (lf 64349875))) (node (node (lf 38083209) (lf 26894721096) (lf 38083209) (lf 38083209)) (node (lf 92312) (lf 14183085153352) (lf 92312) (lf 92312)) (node (lf 25473621) (lf 8596687921632268) (lf 25473621) (lf 25473621)) (lf 6849983639568037948)) (node (node (lf 15889) (lf 14039194292248) (lf 15889) (lf 15889)) (node (lf 17062194735) (lf 14521860114452) (lf 17062194735) (lf 17062194735)) (node (lf 120551) (lf 6274522567693348) (lf 120551) (lf 120551)) (lf 199555))) (node (node (node (lf 5511685) (lf 216399) (lf 5511685) (lf 5511685)) (node (lf 45435533) (lf 27697650746) (lf 45435533) (lf 45435533)) (node (lf 61709003) (lf 16797532743742) (lf 61709003) (lf 61709003)) (node (lf 6561611630829422636) (lf 9023989657692202) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 9432437527680004) (lf 42810398) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 7126927893) (lf 13765133242398) (lf 7126927893) (lf 7126927893)) (node (lf 15192072721) (lf 8175711867140104) (lf 15192072721) (lf 15192072721)) (lf 34021435061)) (node (node (lf 9716666118187524) (lf 42786912) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 25416259227) (lf 33855434864) (lf 25416259227) (lf 25416259227)) (node (lf 6237280849675981850) (lf 9020687096252428) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 9024618900871388)) (node (node (lf 13569905189) (lf 41467934) (lf 13569905189) (lf 13569905189)) (node (lf 17480430476446) (lf 14523743364132) (lf 17480430476446) (lf 17480430476446)) (node (lf 28625445) (lf 8175715625236516) (lf 28625445) (lf 28625445)) (lf 206093))) (node (node (node (lf 6907426824589445) (lf 207203) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 45962919) (lf 28507678796) (lf 45962919) (lf 45962919)) (node (lf 31863445189) (lf 17623383081064) (lf 31863445189) (lf 31863445189)) (node (lf 17075330639) (lf 9023990731434034) (lf 17075330639) (lf 17075330639))) (node (node (lf 14041896524426) (lf 53560908) (lf 14041896524426) (lf 14041896524426)) (node (lf 32930883221) (lf 29409320) (lf 32930883221) (lf 32930883221)) (node (lf 15725791765) (lf 8599298724896776) (lf 15725791765) (lf 15725791765)) (lf 64874167)) (node (node (lf 41759383) (lf 27418204176) (lf 41759383) (lf 41759383)) (node (lf 16021037) (lf 14527762571272) (lf 16021037) (lf 16021037)) (node (lf 8811378329097370) (lf 7329639273875476) (lf 8811378329097370) (lf 8811378329097370)) (lf 34291441343)) (node (node (lf 5299825684776764422) (lf 66123816) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 30789702341) (lf 14527770435622) (lf 30789702341) (lf 30789702341)) (node (lf 29151847) (lf 8390120394250276) (lf 29151847) (lf 29151847)) (lf 200999))) (node (node (node (lf 9808646663) (lf 218023) (lf 9808646663) (lf 9808646663)) (node (lf 62750383) (lf 34146942036) (lf 62750383) (lf 62750383)) (node (lf 8318657665534092) (lf 9016838268655624) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 8953285932850350) (lf 9023167439884348) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 54353567) (lf 66668158) (lf 54353567) (lf 54353567)) (node (lf 10915272581735446) (lf 8954171205679150) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 6165082517612825622) (lf 7329638200133644) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66451179)) (node (node (lf 79387) (lf 23125317656) (lf 79387) (lf 79387)) (node (lf 33872505004) (lf 15347297047564) (lf 33872505004) (lf 33872505004)) (node (lf 130783) (lf 8317825356701716) (lf 130783) (lf 130783)) (lf 17346916977)) (node (node (lf 5372024290913567754) (lf 24473267246) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 54365831) (lf 15971283161130) (lf 54365831) (lf 54365831)) (node (lf 15194165801) (lf 8319477040074790) (lf 15194165801) (lf 15194165801)) (lf 212277)))) (node (node (node (node (lf 75399) (lf 222127) (lf 75399) (lf 75399)) (node (lf 8199096845) (lf 25012237366) (lf 8199096845) (lf 8199096845)) (node (lf 29180138121) (lf 16246165788732) (lf 29180138121) (lf 29180138121)) (node (lf 62772939) (lf 8176266186360874) (lf 62772939) (lf 62772939))) (node (node (lf 11278859) (lf 211867) (lf 11278859) (lf 11278859)) (node (lf 32662447763) (lf 8878440194268190) (lf 32662447763) (lf 32662447763)) (node (lf 15187877449) (lf 6626362533106696) (lf 15187877449) (lf 15187877449)) (node (lf 125557) (lf 9023170124238928) (lf 125557) (lf 125557))) (node (node (lf 75283) (lf 14595952257100) (lf 75283) (lf 75283)) (node (lf 8202774059) (lf 27409825868) (lf 8202774059) (lf 8202774059)) (node (lf 25473561) (lf 9019450145661964) (lf 25473561) (lf 25473561)) (lf 34560407229)) (node (node (lf 49681) (lf 20432601112) (lf 49681) (lf 49681)) (node (lf 34275686071) (lf 14525081352212) (lf 34275686071) (lf 34275686071)) (node (lf 124651) (lf 8174478674646052) (lf 124651) (lf 124651)) (lf 205711))) (node (node (node (lf 18098693) (lf 210263) (lf 18098693) (lf 18098693)) (node (lf 62216845) (lf 48820282) (lf 62216845) (lf 62216845)) (node (lf 14649955909) (lf 16246167885892) (lf 14649955909) (lf 14649955909)) (node (lf 34019333805) (lf 8316454993688626) (lf 34019333805) (lf 34019333805))) (node (node (lf 9434640309031940) (lf 51206188) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 15719492133) (lf 8881051534403614) (lf 15719492133) (lf 15719492133)) (node (lf 28105347729) (lf 9020136803563528) (lf 28105347729) (lf 28105347729)) (lf 32943483573)) (node (node (lf 28628560517) (lf 51179632) (lf 28628560517) (lf 28628560517)) (node (lf 25684694683) (lf 15343269451784) (lf 25684694683) (lf 25684694683)) (node (lf 128733) (lf 9021511729979404) (lf 128733) (lf 128733)) (lf 8918858818762940)) (node (node (lf 5263726381305709572) (lf 34132786206) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 66109) (lf 14527769911332) (lf 66109) (lf 66109)) (node (lf 62247653) (lf 9020140561659940) (lf 62247653) (lf 62247653)) (lf 206101))) (node (node (node (lf 18632199) (lf 207209) (lf 18632199) (lf 18632199)) (node (lf 50159271) (lf 33876408396) (lf 50159271) (lf 50159271)) (node (lf 31864494789) (lf 17623919951980) (lf 31864494789) (lf 31864494789)) (node (lf 6597710796861000750) (lf 8386962519522364) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 45949579) (lf 55658068) (lf 45949579) (lf 45949579)) (node (lf 47532693) (lf 8878854390179884) (lf 47532693) (lf 47532693)) (node (lf 32940337861) (lf 9023160460562440) (lf 32940337861) (lf 32940337861)) (lf 17487962426550)) (node (node (lf 48049811) (lf 37806096) (lf 48049811) (lf 48049811)) (node (lf 16793237037) (lf 15972884860936) (lf 16793237037) (lf 16793237037)) (node (lf 32817757) (lf 8174201649253396) (lf 32817757) (lf 32817757)) (lf 9024755801373886)) (node (node (lf 15828877395078) (lf 24472742956) (lf 15828877395078) (lf 15828877395078)) (node (lf 28642216581) (lf 16383598976038) (lf 28642216581) (lf 28642216581)) (node (lf 64869095) (lf 9023988852385828) (lf 64869095) (lf 64869095)) (lf 208167))) (node (node (node (lf 9808654857) (lf 207221) (lf 9808654857) (lf 9808654857)) (node (lf 45701264) (lf 66649184) (lf 45701264) (lf 45701264)) (node (lf 11758050666648646) (lf 9017388024473608) (lf 11758050666648646) (lf 11758050666648646)) (node (lf 15195755089) (lf 9023579756747836) (lf 15195755089) (lf 15195755089))) (node (node (lf 14179607584902) (lf 51175464) (lf 14179607584902) (lf 14179607584902)) (node (lf 48064151) (lf 24188600372) (lf 48064151) (lf 48064151)) (node (lf 126681) (lf 8596275604768780) (lf 126681) (lf 126681)) (lf 66975419)) (node (node (lf 41760395) (lf 25004373016) (lf 41760395) (lf 41760395)) (node (lf 16545311) (lf 14525347691532) (lf 16545311) (lf 16545311)) (node (lf 52837) (lf 8601224480872468) (lf 52837) (lf 52837)) (lf 33880689)) (node (node (lf 25144153739) (lf 27694505006) (lf 25144153739) (lf 25144153739)) (node (lf 14114132549) (lf 16795916888106) (lf 14114132549) (lf 14114132549)) (node (lf 31333140680) (lf 9023576803957798) (lf 31333140680) (lf 31333140680)) (lf 214327))))) (node (node (node (node (node (lf 34309) (lf 198973) (lf 34309) (lf 34309)) (node (lf 8245948290520738) (lf 33868544046) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 5912387943877872648) (lf 14526162962482) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61196488) (lf 6909079025907754) (lf 61196488) (lf 61196488))) (node (node (lf 20573393543) (lf 215971) (lf 20573393543) (lf 20573393543)) (node (lf 7933291059) (lf 66649208) (lf 7933291059) (lf 7933291059)) (node (lf 62759631) (lf 8174062599686152) (lf 62759631) (lf 62759631)) (node (lf 12956660217206864) (lf 9021518440865854) (lf 12956660217206864) (lf 12956660217206864))) (node (node (lf 21242381) (lf 26219700276) (lf 21242381) (lf 21242381)) (node (lf 64843431) (lf 17479207796790) (lf 64843431) (lf 64843431)) (node (lf 114375) (lf 6274519346467852) (lf 114375) (lf 114375)) (lf 17346914925)) (node (node (lf 81439) (lf 39895064) (lf 81439) (lf 81439)) (node (lf 16539167) (lf 16246153205772) (lf 16539167) (lf 16539167)) (node (lf 58987) (lf 6626091413294116) (lf 58987) (lf 58987)) (lf 33874529))) (node (node (node (lf 83603) (lf 206149) (lf 83603) (lf 83603)) (node (lf 49633963) (lf 47759414) (lf 49633963) (lf 49633963)) (node (lf 8177095005538440) (lf 17620555333692) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 121453) (lf 8319477576945706) (lf 121453) (lf 121453))) (node (node (lf 79499) (lf 221567) (lf 79499) (lf 79499)) (node (lf 8527149196461202) (lf 6556821374921758) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 15187876425) (lf 6626912288924680) (lf 15187876425) (lf 15187876425)) (node (lf 16271059509) (lf 9023448223373416) (lf 16271059509) (lf 16271059509))) (node (node (lf 47003283) (lf 27431596108) (lf 47003283) (lf 47003283)) (node (lf 25685227187) (lf 17483234328660) (lf 25685227187) (lf 25685227187)) (node (lf 56988313) (lf 8316449893414924) (lf 56988313) (lf 56988313)) (lf 34560404157)) (node (node (lf 26147) (lf 24200636446) (lf 26147) (lf 26147)) (node (lf 34275684015) (lf 16246155302932) (lf 34275684015) (lf 34275684015)) (node (lf 8530729332999330) (lf 6626916047021092) (lf 8530729332999330) (lf 8530729332999330)) (lf 200969))) (node (node (node (lf 51712645) (lf 213345) (lf 51712645) (lf 51712645)) (node (lf 89647) (lf 28506630216) (lf 89647) (lf 89647)) (node (lf 14649952781) (lf 16246171031632) (lf 14649952781) (lf 14649952781)) (node (lf 34019318445) (lf 9020279879662642) (lf 34019318445) (lf 34019318445))) (node (node (lf 23257750149) (lf 47793718) (lf 23257750149) (lf 23257750149)) (node (lf 49638067) (lf 23116929064) (lf 49638067) (lf 49638067)) (node (lf 43603) (lf 7331836686534664) (lf 43603) (lf 43603)) (lf 8883330578753716)) (node (node (lf 14592728181394) (lf 37769232) (lf 14592728181394) (lf 14592728181394)) (node (lf 8809175004832938) (lf 15346759126024) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114331) (lf 8390117173024780) (lf 114331) (lf 114331)) (lf 6886012574028577854)) (node (node (lf 15692243223684) (lf 48788520) (lf 15692243223684) (lf 15692243223684)) (node (lf 104131) (lf 16247770109988) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 8317827504185380) (lf 62245573) (lf 62245573)) (lf 198949))) (node (node (node (lf 77447) (lf 209261) (lf 77447) (lf 77447)) (node (lf 122543) (lf 54063182) (lf 122543) (lf 122543)) (node (lf 29715958413) (lf 5779876012365832) (lf 29715958413) (lf 29715958413)) (node (lf 34288291503) (lf 9020693538703420) (lf 34288291503) (lf 34288291503))) (node (node (lf 45956753) (lf 99936) (lf 45956753) (lf 45956753)) (node (lf 32932981397) (lf 12805205947438) (lf 32932981397) (lf 32932981397)) (node (lf 8599858840176788) (lf 8172963624921100) (lf 8599858840176788) (lf 8599858840176788)) (lf 13238136269230168)) (node (node (lf 6564361) (lf 6556269740055568) (lf 6564361) (lf 6564361)) (node (lf 25416264365) (lf 17620541702152) (lf 25416264365) (lf 25416264365)) (node (lf 66435797) (lf 8315763772384276) (lf 66435797) (lf 66435797)) (lf 33881725)) (node (node (lf 14103628297) (lf 28499290156) (lf 14103628297) (lf 14103628297)) (node (lf 8036632797480068) (lf 14525087119402) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62770855) (lf 9019453635322918) (lf 62770855) (lf 62770855)) (lf 204075)))) (node (node (node (node (lf 4650039322884967428) (lf 209815) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 88621) (lf 27427641396) (lf 88621) (lf 88621)) (node (lf 28104298121) (lf 17622163324978) (lf 28104298121) (lf 28104298121)) (node (lf 29152811) (lf 8386822664648746) (lf 29152811) (lf 29152811))) (node (node (lf 27017941637) (lf 199555) (lf 27017941637) (lf 27017941637)) (node (lf 5516420680164066322) (lf 21235781662) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 62758599) (lf 5992768952880136) (lf 62758599) (lf 62758599)) (node (lf 30729779) (lf 8177094309748804) (lf 30729779) (lf 30729779))) (node (node (lf 74377) (lf 14183106911304) (lf 74377) (lf 74377)) (node (lf 93364) (lf 14045642004552) (lf 93364) (lf 93364)) (node (lf 102039) (lf 8174475453420556) (lf 102039) (lf 102039)) (lf 6849983639570143324)) (node (node (lf 15281266963606) (lf 34131213336) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062196791) (lf 16795909023756) (lf 17062196791) (lf 17062196791)) (node (lf 124645) (lf 8314941286140964) (lf 124645) (lf 124645)) (lf 131838))) (node (node (node (lf 3412485) (lf 218441) (lf 3412485) (lf 3412485)) (node (lf 23264578189) (lf 34139077686) (lf 23264578189) (lf 23264578189)) (node (lf 104011) (lf 15972899016766) (lf 104011) (lf 104011)) (node (lf 16806894125) (lf 8601227433662506) (lf 16806894125) (lf 16806894125))) (node (node (lf 53302923) (lf 42807320) (lf 53302923) (lf 53302923)) (node (lf 8201201189) (lf 12803060560926) (lf 8201201189) (lf 8201201189)) (node (lf 15192072777) (lf 6697968228399112) (lf 15192072777) (lf 15192072777)) (node (lf 6705727163172169780) (lf 9023998516062316) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 9716662359303172) (lf 28505325652) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 25416263339) (lf 33855434848) (lf 25416263339) (lf 25416263339)) (node (lf 47643) (lf 8316587332369420) (lf 47643) (lf 47643)) (lf 34021431997)) (node (node (lf 91811) (lf 27421874206) (lf 91811) (lf 91811)) (node (lf 17480431529134) (lf 15346766466084) (lf 17480431529134) (lf 17480431529134)) (node (lf 27576869) (lf 9019453366887460) (lf 27576869) (lf 27576869)) (lf 198925))) (node (node (node (lf 43330181) (lf 220075) (lf 43330181) (lf 43330181)) (node (lf 14914706983) (lf 33875359816) (lf 14914706983) (lf 14914706983)) (node (lf 28105348805) (lf 17622171189328) (lf 28105348805) (lf 28105348805)) (node (lf 17349179185324) (lf 8601228507404338) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 11839114384516) (lf 52512328) (lf 11839114384516) (lf 11839114384516)) (node (lf 32932981427) (lf 17479744648232) (lf 32932981427) (lf 32932981427)) (node (lf 108179) (lf 8177086256685064) (lf 108179) (lf 108179)) (lf 31780407)) (node (node (lf 14430743) (lf 24465402896) (lf 14430743) (lf 14430743)) (node (lf 8809174868251802) (lf 15349980363784) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 128715) (lf 9023985631160332) (lf 128715) (lf 128715)) (lf 34560931519)) (node (node (lf 5299825684777029154) (lf 49192) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5840189336398889988) (lf 17622159654948) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60132005) (lf 8319476771639332) (lf 60132005) (lf 60132005)) (lf 207141))) (node (node (node (lf 52252295) (lf 211313) (lf 52252295) (lf 52252295)) (node (lf 50159271) (lf 55631956) (lf 50159271) (lf 50159271)) (node (lf 7754883078391948) (lf 7327988395808776) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 16455422287022) (lf 9021518172430396) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 54345355) (lf 99960) (lf 54345355) (lf 54345355)) (node (lf 8470160935) (lf 17340694577198) (lf 8470160935) (lf 8470160935)) (node (lf 45591) (lf 6274107029604364) (lf 45591) (lf 45591)) (lf 33355323)) (node (node (lf 56963733) (lf 14175564766224) (lf 56963733) (lf 56963733)) (node (lf 25416001708) (lf 15346491738124) (lf 25416001708) (lf 25416001708)) (node (lf 65119) (lf 8597925945964564) (lf 65119) (lf 65119)) (lf 17347437153)) (node (node (lf 5370334616419582986) (lf 33868019756) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 60658375) (lf 14526160865322) (lf 60658375) (lf 60658375)) (node (lf 119401) (lf 9020140830095398) (lf 119401) (lf 119401)) (lf 197939)))) (node (node (node (node (lf 83589) (lf 217409) (lf 83589) (lf 83589)) (node (lf 8199099917) (lf 47247412) (lf 8199099917) (lf 8199099917)) (node (lf 29178038921) (lf 14527776202812) (lf 29178038921) (lf 29178038921)) (node (lf 62248651) (lf 8316591358901290) (lf 62248651) (lf 62248651))) (node (node (lf 13764334260870) (lf 215421) (lf 13764334260870) (lf 13764334260870)) (node (lf 32662973107) (lf 7259959066123294) (lf 32662973107) (lf 32662973107)) (node (lf 13040393805) (lf 7329775102217224) (lf 13040393805) (lf 13040393805)) (node (lf 64874163) (lf 8319481066606660) (lf 64874163) (lf 64874163))) (node (node (lf 28089588361) (lf 26894725192) (lf 28089588361) (lf 28089588361)) (node (lf 95803) (lf 14595397822536) (lf 95803) (lf 95803)) (node (lf 31765077) (lf 9018900389843980) (lf 31765077) (lf 31765077)) (lf 6849983638762731580)) (node (node (lf 49695) (lf 20430475288) (lf 49695) (lf 49695)) (node (lf 17062194719) (lf 14522128550932) (lf 17062194719) (lf 17062194719)) (node (lf 124647) (lf 6626366291203108) (lf 124647) (lf 124647)) (lf 201607))) (node (node (node (lf 9705989) (lf 218447) (lf 9705989) (lf 9705989)) (node (lf 62216869) (lf 28502960186) (lf 62216869) (lf 62216869)) (node (lf 53843595) (lf 17622166470718) (lf 53843595) (lf 53843595)) (node (lf 6561189211801688108) (lf 6697973865543730) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 9434636550935556) (lf 51199006) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 15717393957) (lf 14040004859934) (lf 15717393957) (lf 15717393957)) (node (lf 28105874121) (lf 8316449356544008) (lf 28105874121) (lf 28105874121)) (lf 34021427925)) (node (node (lf 24333593235) (lf 51175520) (lf 24333593235) (lf 24333593235)) (node (lf 33738290859) (lf 34124394608) (lf 33738290859) (lf 33738290859)) (node (lf 114397) (lf 8177086793555980) (lf 114397) (lf 114397)) (lf 9024618900871356)) (node (node (lf 5262036981152760836) (lf 41476126) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 32317) (lf 14525085546532) (lf 32317) (lf 32317)) (node (lf 30722629) (lf 8316453114640420) (lf 30722629) (lf 30722629)) (lf 198933))) (node (node (node (lf 69127) (lf 209251) (lf 69127) (lf 69127)) (node (lf 50159275) (lf 53526604) (lf 50159275) (lf 50159275)) (node (lf 27567950477) (lf 16386969361516) (lf 27567950477) (lf 27567950477)) (node (lf 17075330607) (lf 7331431348993084) (lf 17075330607) (lf 17075330607))) (node (node (lf 14041895736452) (lf 53577292) (lf 14041895736452) (lf 14041895736452)) (node (lf 49638053) (lf 34124382248) (lf 49638053) (lf 49638053)) (node (lf 6128983214411523140) (lf 9021511193108488) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66973415)) (node (node (lf 40185479) (lf 27686640656) (lf 40185479) (lf 40185479)) (node (lf 32799291) (lf 14311929716744) (lf 32799291) (lf 32799291)) (node (lf 113245) (lf 8314801699702804) (lf 113245) (lf 113245)) (lf 9024756340350174)) (node (node (lf 31052357287) (lf 66649128) (lf 31052357287) (lf 31052357287)) (node (lf 27567426181) (lf 15971282112550) (lf 27567426181) (lf 27567426181)) (node (lf 27577895) (lf 8601226628356132) (lf 27577895) (lf 27577895)) (lf 202023))) (node (node (node (lf 9808646661) (lf 219505) (lf 9808646661) (lf 9808646661)) (node (lf 45963921) (lf 57440) (lf 45963921) (lf 45963921)) (node (lf 8318658068973708) (lf 5850794512885768) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 15195757161) (lf 8390123615475772) (lf 15195757161) (lf 15195757161))) (node (node (lf 11978433172614) (lf 66684542) (lf 11978433172614) (lf 11978433172614)) (node (lf 10915272581729302) (lf 6556824327711796) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 111315) (lf 8174063136557068) (lf 111315) (lf 111315)) (lf 66451131)) (node (node (lf 15482395) (lf 23393754136) (lf 15482395) (lf 15482395)) (node (lf 97855) (lf 14523737072652) (lf 97855) (lf 97855)) (node (lf 114335) (lf 8599300335509524) (lf 114335) (lf 114335)) (lf 17346916961)) (node (node (lf 5372024291182003210) (lf 25010140206) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 60657287) (lf 16246161070122) (lf 60657287) (lf 60657287)) (node (lf 16267907625) (lf 8389845784776742) (lf 16267907625) (lf 16267907625)) (lf 214325)))) (node (node (node (node (lf 99975) (lf 198981) (lf 99975) (lf 99975)) (node (lf 14645746213) (lf 26891292726) (lf 14645746213) (lf 14645746213)) (node (lf 31327621769) (lf 16247776401468) (lf 31327621769) (lf 31327621769)) (node (lf 62772907) (lf 8177090820087850) (lf 62772907) (lf 62772907))) (node (node (lf 72331) (lf 213375) (lf 72331) (lf 72331)) (node (lf 25146779283) (lf 8948808938970142) (lf 25146779283) (lf 25146779283)) (node (lf 10892382737) (lf 6907837511914504) (lf 10892382737) (lf 10892382737)) (node (lf 16808995443) (lf 8601232533936208) (lf 16808995443) (lf 16808995443))) (node (node (lf 13380115) (lf 14595960645708) (lf 13380115) (lf 13380115)) (node (lf 16524801579) (lf 17344721117260) (lf 16524801579) (lf 16524801579)) (node (lf 31765065) (lf 6697968765270028) (lf 31765065) (lf 31765065)) (lf 34023009005)) (node (node (lf 19804102078480) (lf 17475181273112) (lf 19804102078480) (lf 19804102078480)) (node (lf 25684696735) (lf 15349715073044) (lf 25684696735) (lf 25684696735)) (node (lf 120515) (lf 8315216164049956) (lf 120515) (lf 120515)) (lf 207763))) (node (node (node (lf 18106885) (lf 218455) (lf 18106885) (lf 18106885)) (node (lf 25412586125) (lf 33871689786) (lf 25412586125) (lf 25412586125)) (node (lf 14651005509) (lf 16795923703876) (lf 14651005509) (lf 14651005509)) (node (lf 31871310509) (lf 8386823738390578) (lf 31871310509) (lf 31871310509))) (node (node (lf 9434640309819908) (lf 45696558) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 15719492117) (lf 21237907486) (lf 15719492117) (lf 15719492117)) (node (lf 28105611464) (lf 6909211901459464) (lf 28105611464) (lf 28105611464)) (lf 17350255036628)) (node (node (lf 28635902613) (lf 33874049136) (lf 28635902613) (lf 28635902613)) (node (lf 33738815147) (lf 14519709476872) (lf 33738815147) (lf 33738815147)) (node (lf 113307) (lf 8319473550413836) (lf 113307) (lf 113307)) (lf 9024618093459644)) (node (node (lf 24338844293) (lf 45111336) (lf 24338844293) (lf 24338844293)) (node (lf 42983259196) (lf 15352403632164) (lf 42983259196) (lf 42983259196)) (node (lf 64344805) (lf 8175853064191012) (lf 64344805) (lf 64344805)) (lf 208149))) (node (node (node (lf 70279) (lf 209257) (lf 70279) (lf 70279)) (node (lf 89767) (lf 34144844876) (lf 89767) (lf 89767)) (node (lf 28105345677) (lf 17624185241710) (lf 28105345677) (lf 28105345677)) (node (lf 6597218146260130862) (lf 9020281221839932) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 54338187) (lf 55674452) (lf 54338187) (lf 54338187)) (node (lf 64318117) (lf 13767010193452) (lf 64318117) (lf 64318117)) (node (lf 32939281045) (lf 8601222870259720) (lf 32939281045) (lf 32939281045)) (lf 6777925770117435480)) (node (node (lf 41758343) (lf 37810192) (lf 41758343) (lf 41758343)) (node (lf 16017965) (lf 16246152157192) (lf 16017965) (lf 16017965)) (node (lf 24422989) (lf 8174476527162388) (lf 24422989) (lf 24422989)) (lf 8989227831901374)) (node (node (lf 15829951136902) (lf 25009615916) (lf 15829951136902) (lf 15829951136902)) (node (lf 8036632798268098) (lf 16385209588774) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61198023) (lf 6626366559638566) (lf 61198023) (lf 61198023)) (lf 216361))) (node (node (node (lf 4757210232804084740) (lf 203659) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 45701264) (lf 61552) (lf 45701264) (lf 45701264)) (node (lf 11759152057589322) (lf 5992631513925640) (lf 11759152057589322) (lf 11759152057589322)) (node (lf 17343765097) (lf 9023992073611324) (lf 17343765097) (lf 17343765097))) (node (node (lf 14179607581830) (lf 26217607212) (lf 14179607581830) (lf 14179607581830)) (node (lf 64843443) (lf 24190697524) (lf 64843443) (lf 64843443)) (node (lf 111255) (lf 9018488072980492) (lf 111255) (lf 111255)) (lf 65922747)) (node (node (lf 49102491) (lf 26883428376) (lf 49102491) (lf 49102491)) (node (lf 33324603) (lf 15349981412364) (lf 33324603) (lf 33324603)) (node (lf 54885) (lf 9023436949084180) (lf 54885) (lf 54885)) (lf 33880673)) (node (node (lf 31590275755) (lf 28499814446) (lf 31590275755) (lf 31590275755)) (node (lf 10890807817) (lf 17620550615082) (lf 10890807817) (lf 10890807817)) (node (lf 61197540) (lf 9023989120821286) (lf 61197540) (lf 61197540)) (lf 217399))))) (node (node (node (node (node (lf 5639) (lf 203069) (lf 5639) (lf 5639)) (node (lf 8245123388097674) (lf 34136980526) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 28104298181) (lf 16246163167282) (lf 28104298181) (lf 28104298181)) (node (lf 120427) (lf 7331291494119466) (lf 120427) (lf 120427))) (node (node (lf 27015844487) (lf 217465) (lf 27015844487) (lf 27015844487)) (node (lf 15449483827) (lf 34157427836) (lf 15449483827) (lf 15449483827)) (node (lf 32132404935) (lf 8314800089090056) (lf 32132404935) (lf 32132404935)) (node (lf 12956660217204816) (lf 9023167708319806) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 21242377) (lf 14044993460278) (lf 21242377) (lf 21242377)) (node (lf 25683644055) (lf 14181206105146) (lf 25683644055) (lf 25683644055)) (node (lf 126687) (lf 6626363069977612) (lf 126687) (lf 126687)) (lf 17346914877)) (node (node (lf 10069198377858070) (lf 39903256) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 33324591) (lf 16247763818508) (lf 33324591) (lf 33324591)) (node (lf 6381115388755739682) (lf 6696460157996068) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 67501308))) (node (node (node (lf 99987) (lf 209221) (lf 99987) (lf 99987)) (node (lf 45438605) (lf 47767606) (lf 45438605) (lf 45438605)) (node (lf 8177644761352328) (lf 17622165946428) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16805844525) (lf 8389846321647658) (lf 16805844525) (lf 16805844525))) (node (node (lf 87691) (lf 42803216) (lf 87691) (lf 87691)) (node (lf 8527424074368146) (lf 12528182651934) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 15192072781) (lf 7330599735944200) (lf 15192072781) (lf 15192072781)) (node (lf 16807930421) (lf 9023585662327912) (lf 16807930421) (lf 16807930421))) (node (node (lf 7400970914441363) (lf 17482178690124) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25685227179) (lf 31514720) (lf 25685227179) (lf 25685227179)) (node (lf 29180924056) (lf 8386818638116876) (lf 29180924056) (lf 29180924056)) (lf 34560400093)) (node (node (lf 84643) (lf 24469072926) (lf 84643) (lf 84643)) (node (lf 34275683999) (lf 16383594257428) (lf 34275683999) (lf 34275683999)) (node (lf 117349) (lf 7330603494040612) (lf 117349) (lf 117349)) (lf 201993))) (node (node (node (lf 39131781) (lf 215393) (lf 39131781) (lf 39131781)) (node (lf 8468059687) (lf 52478024) (lf 8468059687) (lf 8468059687)) (node (lf 5984585725245949964) (lf 16383609986128) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 17349179197644) (lf 8599304362041394) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 27552717445) (lf 51211318) (lf 27552717445) (lf 27552717445)) (node (lf 47539877) (lf 13768073439272) (lf 47539877) (lf 47539877)) (node (lf 109267) (lf 8316999112361992) (lf 109267) (lf 109267)) (lf 17350251358388)) (node (node (lf 7471476828873860) (lf 23123220496) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8809175004832922) (lf 14522662278152) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 108235) (lf 8601223407130636) (lf 108235) (lf 108235)) (lf 6886012574026480702)) (node (node (lf 8034429470852228) (lf 52465704) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 100933) (lf 16383598451748) (lf 100933) (lf 100933)) (node (lf 62245541) (lf 8388196248887332) (lf 62245541) (lf 62245541)) (lf 199973))) (node (node (node (lf 85639) (lf 201071) (lf 85639) (lf 85639)) (node (lf 45962919) (lf 33876932686) (lf 45962919) (lf 45962919)) (node (lf 31863442061) (lf 5990982246471688) (lf 31863442061) (lf 31863442061)) (node (lf 34288279215) (lf 8177093236006972) (lf 34288279215) (lf 34288279215))) (node (node (lf 54345361) (lf 83568) (lf 54345361) (lf 54345361)) (node (lf 32930876053) (lf 8949635720180782) (lf 32930876053) (lf 32930876053)) (node (lf 8600133718083732) (lf 9017388561344524) (lf 8600133718083732) (lf 8600133718083732)) (lf 128635)) (node (node (lf 40185493) (lf 7191375148781584) (lf 40185493) (lf 40185493)) (node (lf 34006726325) (lf 17622152314888) (lf 34006726325) (lf 34006726325)) (node (lf 66435789) (lf 8597238751192084) (lf 66435789) (lf 66435789)) (lf 17347441265)) (node (node (lf 20354934524936) (lf 45137964) (lf 20354934524936) (lf 20354934524936)) (node (lf 101959) (lf 15349720840234) (lf 101959) (lf 101959)) (node (lf 64868007) (lf 8175715893671974) (lf 64868007) (lf 64868007)) (lf 207147)))) (node (node (node (node (lf 69253) (lf 211265) (lf 69253) (lf 69253)) (node (lf 8199099941) (lf 27696077876) (lf 8199099941) (lf 8199099941)) (node (lf 31327621829) (lf 15349993995324) (lf 31327621829) (lf 31327621829)) (node (lf 28087851) (lf 8597928898754602) (lf 28087851) (lf 28087851))) (node (node (lf 27017945737) (lf 201607) (lf 27017945737) (lf 27017945737)) (node (lf 5516420955041973266) (lf 21237878814) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8389164252632262) (lf 6274243931687944) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64875251) (lf 8317831799152708) (lf 64875251) (lf 64875251))) (node (node (lf 54862473) (lf 14595423774792) (lf 54862473) (lf 54862473)) (node (lf 47802520) (lf 14045646198856) (lf 47802520) (lf 47802520)) (node (lf 126615) (lf 8315212942824460) (lf 126615) (lf 126615)) (lf 6849983639570143292)) (node (node (lf 15897) (lf 10878109891608) (lf 15897) (lf 15897)) (node (lf 17062196783) (lf 17620542750732) (lf 17062196783) (lf 17062196783)) (node (lf 117443) (lf 8385310030842916) (lf 117443) (lf 117443)) (lf 131836))) (node (node (node (lf 9703941) (lf 212301) (lf 9703941) (lf 9703941)) (node (lf 31855040165) (lf 26892341306) (lf 31855040165) (lf 31855040165)) (node (lf 20748875) (lf 16247776925758) (lf 20748875) (lf 20748875)) (node (lf 15195216429) (lf 9023439901874218) (lf 15195216429) (lf 15195216429))) (node (node (lf 72205) (lf 51195928) (lf 72205) (lf 72205)) (node (lf 8201201173) (lf 8949633572697118) (lf 8201201173) (lf 8201201173)) (node (lf 13040390673) (lf 6909074462504968) (lf 13040390673) (lf 13040390673)) (node (lf 6705727369733253172) (lf 9023998784497774) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 4974933052512019460) (lf 28505333844) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25416263323) (lf 34124394592) (lf 25416263323) (lf 25416263323)) (node (lf 63051) (lf 7331837223405580) (lf 63051) (lf 63051)) (lf 34021423805)) (node (node (lf 84517) (lf 27690310686) (lf 84517) (lf 84517)) (node (lf 17480431529118) (lf 14522669618212) (lf 17480431529118) (lf 17480431529118)) (node (lf 30726757) (lf 6697971986495524) (lf 30726757) (lf 30726757)) (lf 199949))) (node (node (node (lf 51718789) (lf 221537) (lf 51718789) (lf 51718789)) (node (lf 20768062201386) (lf 34143796296) (lf 20768062201386) (lf 20768062201386)) (node (lf 31864494795) (lf 16248990390376) (lf 31864494795) (lf 31864494795)) (node (lf 17349177612460) (lf 9023440975616050) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 14038137640068) (lf 52528712) (lf 14038137640068) (lf 14038137640068)) (node (lf 24340417173) (lf 14595394670632) (lf 24340417173) (lf 24340417173)) (node (lf 109141) (lf 8317823746088968) (lf 109141) (lf 109141)) (lf 33353271)) (node (node (lf 14433815) (lf 25002275856) (lf 14433815) (lf 14433815)) (node (lf 96829) (lf 14526151952392) (lf 96829) (lf 96829)) (node (lf 104091) (lf 6274108103346196) (lf 104091) (lf 104091)) (lf 34560929519)) (node (node (lf 5299825134215644166) (lf 57384) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5840189336935760900) (lf 14522670142502) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8601235784829092) (lf 8389845516341284) (lf 8601235784829092) (lf 8601235784829092)) (lf 208165))) (node (node (node (lf 70153) (lf 215409) (lf 70153) (lf 70153)) (node (lf 32128196263) (lf 55636052) (lf 32128196263) (lf 32128196263)) (node (lf 8317833031813260) (lf 8172413332232200) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 17486886575278) (lf 8319479992864828) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 45956743) (lf 66143868) (lf 45956743) (lf 45956743)) (node (lf 10911423350197270) (lf 17478134063150) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 60999) (lf 6625950753114124) (lf 60999) (lf 60999)) (lf 66976507)) (node (node (lf 56963721) (lf 21246262296) (lf 56963721) (lf 56963721)) (node (lf 33872508084) (lf 14522126453772) (lf 33872508084) (lf 33872508084)) (node (lf 48671) (lf 9020138414176276) (lf 48671) (lf 48671)) (lf 33881713)) (node (node (lf 5372024291182269986) (lf 34136456236) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 52792967) (lf 14527771484202) (lf 52792967) (lf 52792967)) (node (lf 16270021193) (lf 8175853332626470) (lf 16270021193) (lf 16270021193)) (lf 202035)))) (node (node (node (node (lf 99973) (lf 219457) (lf 99973) (lf 99973)) (node (lf 14645746219) (lf 33870116916) (lf 14645746219) (lf 14645746219)) (node (lf 31325522569) (lf 15352409923644) (lf 31325522569) (lf 31325522569)) (node (lf 62248619) (lf 9020278805920810) (lf 62248619) (lf 62248619))) (node (node (lf 13764334260868) (lf 219517) (lf 13764334260868) (lf 13764334260868)) (node (lf 25146254995) (lf 11978420542494) (lf 25146254995) (lf 25146254995)) (node (lf 15187877453) (lf 8385306272746504) (lf 15187877453) (lf 15187877453)) (node (lf 65922739) (lf 9023168513626180) (lf 65922739) (lf 65922739))) (node (node (lf 54862477) (lf 17481641819208) (lf 54862477) (lf 54862477)) (node (lf 8471737907) (lf 14183617829964) (lf 8471737907) (lf 8471737907)) (node (lf 25473609) (lf 8175025209238540) (lf 25473609) (lf 25473609)) (lf 34560407285)) (node (node (lf 12817) (lf 7472851201331224) (lf 12817) (lf 12817)) (node (lf 25684700847) (lf 14522665423892) (lf 25684700847) (lf 25684700847)) (node (lf 118467) (lf 6696735035905060) (lf 118467) (lf 118467)) (lf 201987))) (node (node (node (lf 18094597) (lf 211285) (lf 18094597) (lf 18094597)) (node (lf 49633933) (lf 48807994) (lf 49633933) (lf 49633933)) (node (lf 8247326714725514) (lf 14527778299972) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 6561611424266754092) (lf 7331292567861298) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 4830535838627795972) (lf 83496) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 15717393941) (lf 14040009054238) (lf 15717393941) (lf 15717393941)) (node (lf 28105874065) (lf 8386818101245960) (lf 28105874065) (lf 28105874065)) (lf 34021427893)) (node (node (lf 28628560531) (lf 51179616) (lf 28628560531) (lf 28628560531)) (node (lf 25684698795) (lf 17488603052152) (lf 25684698795) (lf 25684698795)) (node (lf 113363) (lf 8317824282959884) (lf 113363) (lf 113363)) (lf 9024618900863164)) (node (node (lf 5263725831013024772) (lf 41480222) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 33848893) (lf 15349719267364) (lf 33848893) (lf 33848893)) (node (lf 30722597) (lf 8386821859342372) (lf 30722597) (lf 30722597)) (lf 202005))) (node (node (node (lf 10228231) (lf 201065) (lf 10228231) (lf 10228231)) (node (lf 89771) (lf 53534796) (lf 89771) (lf 89771)) (node (lf 31863445133) (lf 16799283079276) (lf 31863445133) (lf 31863445133)) (node (lf 15195741743) (lf 8175856285416508) (lf 15195741743) (lf 15195741743))) (node (node (lf 14041896524420) (lf 54085198) (lf 14041896524420) (lf 14041896524420)) (node (lf 49638037) (lf 34124390440) (lf 49638037) (lf 49638037)) (node (lf 6128138514200037396) (lf 8319473013542920) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 66973367)) (node (node (lf 48050839) (lf 28491950096) (lf 48050839) (lf 48050839)) (node (lf 8202775085) (lf 15352396292104) (lf 8202775085) (lf 8202775085)) (node (lf 25475669) (lf 8596276678510612) (lf 25475669) (lf 25475669)) (lf 9024756340341950)) (node (node (lf 12530342511750) (lf 23398997036) (lf 12530342511750) (lf 12530342511750)) (node (lf 30791799493) (lf 15972892725286) (lf 30791799493) (lf 30791799493)) (node (lf 29150759) (lf 9023439096567844) (lf 29150759) (lf 29150759)) (lf 204071))) (node (node (node (lf 5509489161) (lf 199029) (lf 5509489161) (lf 5509489161)) (node (lf 45701264) (lf 61536) (lf 45701264) (lf 45701264)) (node (lf 106063) (lf 6624850704607240) (lf 106063) (lf 106063)) (node (lf 17343766125) (lf 8601229849581628) (lf 17343766125) (lf 17343766125))) (node (node (lf 14179603911814) (lf 26894700584) (lf 14179603911814) (lf 14179603911814)) (node (lf 50163379) (lf 13768083935284) (lf 50163379) (lf 50163379)) (node (lf 114393) (lf 8314800625960972) (lf 114393) (lf 114393)) (lf 66975475)) (node (node (lf 15480339) (lf 24199063576) (lf 15480339) (lf 15480339)) (node (lf 16545335) (lf 14525079255052) (lf 16545335) (lf 16545335)) (node (lf 33866321) (lf 9021512803721236) (lf 33866321) (lf 33866321)) (lf 33880697)) (node (node (lf 25144679083) (lf 26889195566) (lf 25144679083) (lf 25144679083)) (node (lf 8106588688450694) (lf 16247771682858) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 6489413298765219912) (lf 9023164487094310) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 210231)))) (node (node (node (node (lf 75403) (lf 200005) (lf 75403) (lf 75403)) (node (lf 14641547789) (lf 27428165686) (lf 14641547789) (lf 14641547789)) (node (lf 31329718921) (lf 16385215355964) (lf 31329718921) (lf 31329718921)) (node (lf 65918635) (lf 8317828309491754) (lf 65918635) (lf 65918635))) (node (node (lf 40704651) (lf 215423) (lf 40704651) (lf 40704651)) (node (lf 32664022707) (lf 7471477617092638) (lf 32664022707) (lf 32664022707)) (node (lf 15192072783) (lf 7330049980126216) (lf 15192072783) (lf 15192072783)) (node (lf 16808995429) (lf 9023445002147920) (lf 16808995429) (lf 16808995429))) (node (node (lf 40708755) (lf 27423195212) (lf 40708755) (lf 40708755)) (node (lf 8471209515) (lf 14596203128910) (lf 8471209515) (lf 8471209515)) (node (lf 31765017) (lf 6909074999375884) (lf 31765017) (lf 31765017)) (lf 34023008957)) (node (node (lf 18979) (lf 41439262) (lf 18979) (lf 18979)) (node (lf 34275686063) (lf 15349983509524) (lf 34275686063) (lf 34275686063)) (node (lf 120483) (lf 8385584908751908) (lf 120483) (lf 120483)) (lf 209815))) (node (node (node (lf 37032581) (lf 212315) (lf 37032581) (lf 37032581)) (node (lf 31859235493) (lf 34140126266) (lf 31859235493) (lf 31859235493)) (node (lf 10891856397) (lf 17620557430852) (lf 10891856397) (lf 10891856397)) (node (lf 34019330765) (lf 8597929972496434) (lf 34019330765) (lf 34019330765))) (node (node (lf 23257750155) (lf 51207214) (lf 23257750155) (lf 23257750155)) (node (lf 15717386773) (lf 21237915678) (lf 15717386773) (lf 15717386773)) (node (lf 28105611408) (lf 7331424369671176) (lf 28105611408) (lf 28105611408)) (lf 17350255036596)) (node (node (lf 28635900549) (lf 33874049144) (lf 28635900549) (lf 28635900549)) (node (lf 25145726619) (lf 14521856968712) (lf 25145726619) (lf 25145726619)) (node (lf 114387) (lf 8389842295115788) (lf 114387) (lf 114387)) (lf 130687)) (node (node (lf 12392634598532) (lf 45636648) (lf 12392634598532) (lf 12392634598532)) (node (lf 35395) (lf 15971281588260) (lf 35395) (lf 35395)) (node (lf 61196997) (lf 9020278000614436) (lf 61196997) (lf 61196997)) (lf 210207))) (node (node (node (lf 39654023) (lf 199021) (lf 39654023) (lf 39654023)) (node (lf 62742183) (lf 28508203086) (lf 62742183) (lf 62742183)) (node (lf 29717011085) (lf 17624188387438) (lf 29717011085) (lf 29717011085)) (node (lf 34288293583) (lf 7331843665856572) (lf 34288293583) (lf 34288293583))) (node (node (lf 41755271) (lf 49187) (lf 41755271) (lf 41755271)) (node (lf 64318101) (lf 13767012290604) (lf 64318101) (lf 64318101)) (node (lf 8600134121530564) (lf 9023435338471432) (lf 8600134121530564) (lf 8600134121530564)) (lf 13238136269760616)) (node (node (lf 48053911) (lf 33860679696) (lf 48053911) (lf 48053911)) (node (lf 32799285) (lf 16383591111688) (lf 32799285) (lf 32799285)) (node (lf 32815701) (lf 9018901463585812) (lf 32815701) (lf 32815701)) (lf 131713)) (node (node (lf 5513169417) (lf 26888671276) (lf 5513169417) (lf 5513169417)) (node (lf 7473132551373956) (lf 17620549566502) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61197991) (lf 8174478943081510) (lf 61197991) (lf 61197991)) (lf 197931))) (node (node (node (lf 4758336132710927364) (lf 211321) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 89232) (lf 66123888) (lf 89232) (lf 89232)) (node (lf 11759152057589318) (lf 6625950216243208) (lf 11759152057589318) (lf 11759152057589318)) (node (lf 15195230801) (lf 7331843934292030) (lf 15195230801) (lf 15195230801))) (node (node (lf 74257) (lf 12805194150958) (lf 74257) (lf 74257)) (node (lf 50163367) (lf 24190705716) (lf 50163367) (lf 50163367)) (node (lf 108231) (lf 6626088192068620) (lf 108231) (lf 108231)) (lf 65918651)) (node (node (lf 49100435) (lf 27420301336) (lf 49100435) (lf 49100435)) (node (lf 16543279) (lf 14526153000972) (lf 16543279) (lf 16543279)) (node (lf 58981) (lf 9023574388038676) (lf 58981) (lf 58981)) (lf 17345864289)) (node (node (lf 25144678027) (lf 45662254) (lf 25144678027) (lf 25144678027)) (node (lf 14112033289) (lf 17622161227818) (lf 14112033289) (lf 14112033289)) (node (lf 31333140680) (lf 8315766725174314) (lf 31333140680) (lf 31333140680)) (lf 220471))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1768515664c59617d82461524f2b327992a3f08f2a3e990be40e8f8a3c9990601a997e5a996ae15599926678c162d99d660f0999a7a399a615a857e2d7994e63c998a2df861a18985f617e82da7a5dd8e2888bba3005e8f64a8f266418f8a01a8b6675983c266685565a996ae2de861a18982ae7a3994e184856636c8da663c9e9a36189ba6625e8f0ab8b7a34985fa3618a462889e872ee8bf9664c5563c999060cf9e866698b867a39d662bd839a17585da653835a3499d6a35f85461b499917a3cb861558f2664196a65ab83c2666847265899922fe8c061568b2a2cc8bba2ed994e75a8d8617d9e8b2908a217a1cf267a59905327cf8a3c9990601a8c9e6669e8a6539e8e1559e857a7cb762fe5e9b1df8f26641806a42f903a305888a2d7879666987f22de8bfd7a5c5767a4c4726585e8f2ef8f26641833e7a35e8b327999a2ef8f8a3c9990601a833e7a29e8f0dd8b4e2fe5e8b327999a2ef8f26641856a6699d872de8bf9327c35242f8f8a3d681363c9990601a833e2d683767a084726678c9e33a99a22f284be13f83b207f85f205b994e21c888a7619989327cc161558c6a32788726629d866539e8717c8619761cf26641856615a98f2669809e7615e8315583523c999066589992156857665399a617c8d2675a50b343e90b179fcc223245e7b0c082fe0144f5f4478f5d79dd99e3858c6d79ccc1a6684f233c8801979bc2fe1a35e6b34999a5799cb8e3245e6309582c61875e5f30f8aa5796d0fa4305e573988e4204f5e5326789a66629e4f1e09e4b23387c91e7c77e2da89a61e75e473db90fa3d85e4323188a62a95e2316a9e213f6d11a3f65e3f17b861978ecea21d65e372a688e143dcd5a0988f3a43d4e7b3048ba63198b0e42f911a4284e6b39a8a7639e5e332ef8bf978bc7821f25e2b0368a21789d04643490f1788c34e024847a0df4c9f305834604d888a3275e1f03383b5786cb960d385ba0e04c9f32783e13cfcf3e4325e174468fa1784c34e0288b9a0e24b5f2d7877e01b888a1e78d4e31b5e0f2ec8bf9782cf323ea5e072c38f3e42a5e031e180d22468bc61fb5d9f767993d77fcc160f75dfb3099df730a8aa577cc03e0fd854d77bcd2635f50ef3928d7d3c9cf2643b5deb3e9911e3f048eb0d384a677a83862c48b1623a5deb00780220ed8b261035de71298409778c23a1444f373cd8fe1777dd9a4025ddb7668f59775c7820288b9a1f05dbf3a88f193ddc7820288b9a1f14f3b3ce8f75766d11a3ef48eb0ed803210348df23a8a722374f270d3846a1188466111999e65898da64f9dbe766998a2e6838a766998a2e6846a66784626588466636844664f9dbe305841a15585b663c8f26163994d774c176773d0c6772d0823d94f27019878204d834618d823a0f98fbe3c98f5a3da8176098887226787c9766c466636844664f813611a999e305834611899621068b62222806e7669dca65386360f98fbe3c98f5a05d5dcb01b877e16785a263c99a626981761e79dc73d89dc343e9041766c466636806e11a999e2228b621df8462658844664f9dbe04d8c160d1841a0d3838a2c68b966698e1631b90be4308f263cc8fbe41083e61e7862a18d89a66539d9a63c5dbf04d8c160d1841a0d3802601580a20de809a66298f21df8b6222281763d68f623c98f323ef90420f9879e18a8636269994e6699dbb349854d43bc34e76b998a43b8022015809a63c9dba0e0855616385ba16a994e66999620d2823a34689a60988f6a3c98fda147862a18d862e64f997e12a840576ec09a63c80926368056008877e0d38b162d38b8e2e5999e669888a269879e4108f323d89db264f9db704d843205d5db312b840d43bddae662834e0df838615585b616385ba16a8b162d38b8e63c994e6699962667823a269834a3468e1635690ee3c98fda147862a18d862e64f997e12a840976bc34e0288b9a0e15dab43e8f91769cb6601c8375768cc420568411767c65a6585d9b090854d327cc6a3ef911a42f4c9b3268b163274f7f44d8f7d07dcb8a39941f307c803207d5d9734985a23615993641996215c98f156fc0ae2ea839d562c77e01e879e1e5958a1fd89a663c558b66987f6664557f5628be656f55670568aa5547c1522a95517441910a4094c0b30295165598be2558551b44390574399055302cc0a5478bde5464c0b2f98bea55f4c073028b123015d93050844e06644d313496f9763c8262048a215becc3a33656f75bd96fa2885d8b30f840d215cdfe37e8b49212c85627c8849761c78226e8b921f24c3730d8c322a95d834229073449907141ad1264224f433d0906975fcdea0fb86d21a45d7b37d8eb1338cc3a1054cdf3388b26337468b3108aa51a1c68a2a8868575dcc163195d7351b86a64f34c7731d8c822d2557b0be83194cdc50a179458714286a2161531f33d8cf27374147051957a0c79335051c3320ca931d04fc13e0518aa575bc34612586320f75d6b0908549759c33e0db5d63023819d) (ReplayFast.packedGroup 6 0x3c9990601a84fe07f816579ccb767835e533c9990601a8fce4208f6605981fe35543f302c835a5a996ae0fc865a19b8c2e65f84ae103815a2a999623268e4e56c56ab7858f8956cc76e66a43f339e835a3c9990664f83f210795b265843f30fc805664f80b218a96aa1a49e523e2911a3ef84f2798cf26641833e12284c679c83dd794d9926669e3b2dd8c96768cb262fe43f339e835a56c83f1664cf266418b5a0cf99910fcc3f202c869276884c213e5da306d84f10fcd93e0fc81aa63643f33268f26641806a5aa99621078e7a0d696a65ab8e067688c962cd8b3a30a854a2a985921658aca63c99a60fc93c9768ce7a02c862a0d68f26641833e2c68b4e152855675dc3763e490fa40386c5664c3760db9e8235656ab39e835a56cc58a15290f32c68b363254f3306a8f2b22b88d22a94e7b02c852e1864d5b0f0992933ec472327ce5a1b94b033c999060cf83763e2911a3ef9dfe0f7999e306847266884ca56c43f35a996ae26789a66628b8a3274237122848e0eb992902cc2360fc80b23c999060cf85ee17c997e64a88ca1b6846e1128472636993e667848e30581362049d9a0f8452b1898d7e3618aca14a48cb17b855365f876a658452b2919e9627042370fc80b20d68f26641833e1518542349823609099a663c8b6e01c857e0dd8f964348f7279843f302c835a3c9990610683f264f841e14a43f310683f214ac6da65843f33c9990610d843a0fc98d902cc35a3c99906162996202c8436107843a636993e0fcd99e0508c2e14d40b33c9990616599a62db859263c80721629962155835a0cf83763e2911a3e88fbe02c83f214a855217585ee17c997e64a88ca64f844e05084ae10148cb12386320f783da2c0800e0e9452b3c999060cf8b6e15580720dd8f964348f720d682360928526098804e009803e5a996ae26789a666288ca14a993d232c44e14d9da22c58c3e1f288ca2a9452b269998a3c999060cf8b6e01c83763e490fa40390c23568b7e2e2999a6678e1675d86c614a8cfa18c99a266a997e1319e39356c9a6662899e01380263c999062db87ca79488726678e1618ecc1631b43f302c8f26641833e16599a62db855616498f201c83763e690824128f964348f723e490fa3d890c23e2911a3ef858a658835a5a996ae6368d5a64a83f20f0999a39e8552009804e08d8246098899e269998a18e8b7e1f19d8e2ed8b4918ecb1618e88721f24e7b3c9990616599a62db859263c80725a996ae17d85fa30187f276396a9356c35a17c855200d83ae12f84b612999a265f8ff264f43f316498f21628f26641833e16599a62db855601c83763e490fa3d88f8a44683f2356835a12b814e1054d5b63699623c999060cf993e04d816607f8d523ca863265f8d5713084fd354c48a13f43f3636859263c858a65880b23c999060cf85966698b6e15580720dd8f964348f723e490fa3d890c23e2911a3ef8fa2303863a21c8d5205981fe0fc993e0f8848a12499a2308848613b43f314083f213f4d532ce8b163c9990601c835a0cf800e0048136098993e26789a630e998a66887ca2eb80260e885d6154463b3038f266418b6e05d813664f8c2e79d4537113841114accea3cc40b3155859263c858a65885966698d5214a8f26641833e2db80720dd8f9243e8f9643490f2792999a18882c614d8d2e3458b422c68f723d8835a5a996ae3558d5a26789a666280b2667863a6368256005801205981fe14084fe12184b26688cea39e463b02587c61f28a4a232885204f82ef1f7805102cc59263c85966698f26641833e2db855601c83763e590d243c8d1616299623dc8b1a354852a18882c63558d5a269998a02c999263640b316498f216599a63c999060cf8b6e15580720dd8f9643490f2345858a6588f722c68b36354852a3e490fa792999a18882c63558d5a269998a2678b422ca900e3d88f8a4468fbe3e885060d686c609580120bb8176059887207f8c961f284fe114801e122993e0ee863a18c992a0f080b1355cf2664180723508265354cd162cd8b1a3c999060cf8b6e01c83763e590d243c8f9243e8f623548d563818e16269999e6628c8e32488722338452636993e7a4c13605d5e4b2ca8b1a2fe5d6f38399a95aad98a5a8c77e26987993fccc1a75b4c1f1628f266418b6e6698d263c999062d38b666678e5a35f4b0726e8d85268cb863c99906015807a01c806a66298f2636878226e9e4902ccf26641833e01c836a3e590d243c8b6e5aa96a22c183e22c08b0a307839a0e78d5235680b236689a21798a663fc912641f4b073c999062db833e00381360e798da2c18baa356999a2698b7666299930259e513cccc123194f2b3ef8fa20f783da2c0800e0e74c9f79087c9204c1363c9990665f833e20483e20f68c1618c9e9266748133e28f26641806a65f833e5a996ae3f18f323f78c9e64a8f2a0dd8afe2d38b662db8b5a2dc999e669999a66284723018bfa65888122098b2a2cc8bb618c8a22664994e)) (q (ReplayFast.packedGroup 6 0x426911132dd1364074c1f3b28dd23884c0f0a99579300c2f60c6436f01e836d2d7cac61e889c12c1c1022c0cfa24468f452bfcbd22f38a21268cc3a33548cb37d852b36b8ead0fcc352186860a2888bd214a439b2cd8b3e092854d0d9cb3e2c980c20ed42373f68f8902ccb7e7638c01002cb763254003130997e02c994e000863e2d7400300084ba64a400312b993e02c994e00099a63468f26641856a130997e122833e17685163f890d23eb8fca13299a23068bae2324003130997e3c9990600280022d38b6666782361148c2e3248e5a39195b265842370028002130997e12280b26538f26641993e18f84ba64a83661768fc643e82350d9c4c265f80b2653863e3c9990600280022d6999a2d9999e2bd848a0cf83de0fc84226588b0263642372bf8af60cf8faa3f7839a0d98515002c2363068b5d000c0022e889a266884be64a8baa00249a32e88ba6002dd866664003130997e12280b26538f2664189a266784ca668800242a901a3f48009000c9a266784c265f848a02c994e3c99906000911e3f0800b2d7833e18f842677f4003268999e130997e12290ce00099aa3a08cee32d40033e9800a6668b7a268999e130997e12280b26538f26641833e2fe8b2a2ef992a17683a600084ae64f8426303996216c90ed002d0ce268999e1228f26641833e33a8cb639f8e7a6588c1e002807a01c8b0e66298f23458b9216f8b0539ece4a3c449a32688b86307996211c8e5a3248b3616c8d7d33ec2160664c1f3c99906303841e2d74c0f02c994e3c9990615684c265f862e122833e0dd8f8a4468fbe0f78b5f12b993d2c0c4722e18e5a3248c2630b8c9a5a996ae234813e2c0881264a4b03130997e02c994e64f863e1228f26641833e1768216066808e63c85667788fe24348fae3f288cb0e9800e0fa41af12a8c2e10241a7069802206b48ab30b9de5204cb7678c45fb0d685f91f2cb9235f468312e8bbe78746730328a21198d0d240445fb09085a676e45533dc90d23e5452b03683b513ec14e76c43f33c999061078ff208dc4ca66840b302c88ca08d40b308d85f264a85ee65f80b214e853e17e85f6148862a0d68f26641833e5a996ae307865a198865e64f848e13e83f26678c1677f8fc63f490fa4068f924328552636846e19c852a02386e606a82922b2813d14acf26641833e5a996ae63c8072769857e0db99a60f0999a2de852919cc46e21c8c6e38186e5154cf26641833e65f992a1239dfe3f4901a4328fce4208f663f190fa4108f923ef911a30596a65ab806a04d88122c0836e7a383c2669999a15f8b5e63c998a14087820279d8e2df81fe1f0887205b43f33c999060cf96a65ab847215483f2636806a30383da3f18fce43e90823e48f660db83c26668b7614081fe05b88721b98c963989df50fccf2a0fc45533c9990663c8cfa01c99a615f8b0113ec23617b997e02c865a64f85223c99906106842666786e6394877266a43f302381aa79586e508dc0b23c999060fc999e08d843a1099d9d08dc236658858a18642373c9990608d98da01a83f26678e7a40399a62db80b218a833e79a8e1675d42370fc999e3c9990639e900e6698b6e02c862a0cf823611b996279a8e1675d8f26641807263c859218642370fc999e39e900e66980b20d68f2664196a65ab8236015807a01c998a63c87821649d6a2c68d2e13e996279a8e1656d8e762b38aca1f244fb164865e1b982922b28aa604f855108dce7a40399a60d68f2664196a65ab823613e855679a857e152996263c8d2e02382920a086e60b68aca2a9813e26f855322a81a913ecf266418e7a40399a62db80b20cf837613e993e196866e15444fb3e2911a3ef83f26678f2664180b218a833e77f848a08584f908dc3f26678f266418e7a40399a62db80b218a835a0cf865e19f8672658993e65f9e6a30582360dd83de7668f890fccf266418e7a40399a62db80b218a835a0cf86820fc8302197867e0be8672658993e65f9e6a107823641283763e2911a3ef8ff20f699a204d98da11d8216132819a00781e9412cf26641805601e806a66298da233847606a500f0d68596349854908dc48e08d80ce64a468339e80b218a835a3c999060cf8c2634b86621a08dea152996264f8556164859610798f266980722db83763e28f923e6911a43e90823ef8f62412900e11d98da30383da1229e75403cf2664199a62db8c923268b8a2dd8872662958a66643f339e80b20d68f2664196a65ab83f221c9e423ca998a6368b7201e8c0e664900d75bd08241259933c999061088436767500f18a835a3c999060cf81763d88f5a43e911a3e48fbe0dd855679a854a6588b2a196864a64f997e0f6848a12383b264a4c0f04c813664f845230b9db10fcce7a02c862a3c999060cf83f210684721148476658869264f98da01a81367949e620f98c0e30699a279c999a6648f9243e900e75b86c679ac35a3c99906155857679a854975bce063238b122e18cd66698ea275b5e77) (ReplayFast.packedGroup 6 0x7dec86a2365f771f488f57dcc08a1ef50a72198aa50b0c2c24295d8376089a9390ce422a95df72ab8d4a77d4f433d090e97dbc2b20145f6b3659f373748ad97bec5260935ef72e487c17a9dea626a4d8f218891d360cd8e2c68d8177fcb5a7595df72b49d8226c5df30ac824d778cc363365da73bf9df556fc236146513736b8ead449cb7e1f0511f3c88f69446c0a22e6838d442cdde3ab51073778ea943ec85e23c50e702787c1435ccaa1c98e91434c08202289c142ec0c628850a70ad80511ebc98e1eb50a32ad9f35426cece7bd50833679ef90dbcb720db48ab0d488a906bc35606b45370d58535010c04277c434b0d29de13a2c3c656f4af30d19dfd2b5c33e76943970d08395146c34a14645170d28515147c34a14745130d285110e7c3420e743a70d083a50f8c3460f843db0d183d90f9c3460f943df0d183dd0fac3460fa47971df87951e6c77e1e643770cf837523dcad623d49b326289b126ac98a26a4ad32b48af12b6cada3a2430f2b7830d3a3cada3a34e872b68e8523fcad623f48f32b588f123ecad623e43730cf83710dac33e0da49e742689e5416d09a416401b43e80193dbd0fa3db4f4f43e8f4d40fd11e40f4f8f4478f8d3eed0e63ee507f44291053fad10a3fa4a674498a65417d1264174fe74498fe5400d136400501b40690d541ed01a42e504f406904d3d4d0823d44f734348f712c3d11a2c34f234468f212c3d0a22c34f2f4298b0d299d07e29949e741e89e5006cf2e00643a30d083a1779cad277945f71658d2609185f615256af2908ac65ab5f670a983193a4cada3a45ee32b29ee13d9cae63d959a329299a1300caea300412f0d6812d1e7c0761e744fb0d584f9787c3527875d972e59d9576ec35a76e44d32f284d1762c3567625d7b2b99d79338c356338438f0d3838d0e2c34e0e247bb1e087b91f1c7821f14d332658d31093c99a09343830d383810e1c34e0e1437f0d3837d0eec3520ee44070d584050edc3520ed43b30d483b10ebc3520eb49cf26389cd270c98e27049cb26389c921bc78a21b47bf1e087bd1f0c7821f047ef1e187ed105c356105440b0d58409104c356104440f0d5840d247cae22474ebb2b98eb93aacae63aa4eb32b98eb1641cf26641454f0d6854d152c35a15245430d68541151c35a1515d6b0d69d690c6caea0c64eaf2b98ead3adcae63ad598b36899891a0c3521a048eb11188e97d8c2a20b85f5f1f68a217d6c7d625c88517d5c8622385f537a38dc17d3c9762115f4b2de8d7a2ca8bf97b8c98e35a9ee13d9cdaa3d95e5b2b887d6288504379690417d1cb822ff5f4306c9f3f06f80517a1c84a2118b7a7a15f3728c8eea7cd5f3b3668dc17cddeb63885f334408db97c4c9327c4551754587797cbc95a3435d8f0d39d8d7cacde63788b497c9ca7a2a88e75414d10a41459a30a9811e0b8513366891317c8c2e216b86d97c7cdc643f9f1b44d8ada44c8e891c6cdda2b6871a3678e897c5cd9a3715e572919e5514acaea1d3852926fc18e01449af26289ad1ebc9be5ab87ae32555bb2f88bea56e5f131f488097c3cd12441910a4375f0b1e48805795cd7279549c72638aca2715f070c0886a2a948cb2b988c97c0c2e20ab86197baca1a0b8592f7ba910d644d9b264483c264b506344d90617bfc07e0665ef72b68d967bd4fe30d58fe17bec7267b55ef732a8d0e3a48fc24365ef317a8fee40749db27689d617a56af26396ad2d7c98e2d75eef2fa8a3a03c87d224e88097bacd0e438d0e64385ee72b38e657b8c7ae26f4c0f1d08ae63035edf2ba8c0d55ecaea55e5e572638aca7955edb2b38e717b5c39217a4fd74398fd57b4c98e7955eb737091237ad91217b3cfa24085ecb7a98dc17b1caca39d5ec32188aa57afca9e2395ebb09b80517add1264405eb33758d461acc6b23885eaf2628d4226c4f832ba8f81232c73623241f324281f17aaca4664a4fff29e8a6a3ff5ea741c91017a8c11604280517a6cd4a3705e973658c1d401d1264014fef44d8fed330ccc240d5e8f3f090fd41dd13641d89e540dcda236a8b49271ca46271503340d90317a0d142419d0e64195e7735c8aca39b5e6b3518dc14cdcd9a4cd5e632ba874255e5e5709e89c5794ca3a77dcbde3715de728b895a2bc5db32ef8bfd767cde239b5d8f2e0838175dcaa239b59a715d9b593fdd10a3fd59a344d999d32dccb644c599f4078779664cdf237b8b49662c99637b8d31653cae637d87423ae592b2638ac627158f326389c55abc7a226f55b725b886223655b326389bd425d09a425412f090854104ac12a007812d562cbb243bcb762ff50cf3288d0d432ccc23328b4942ac5221a1506b37586aa388504b1429c69404c5221a34fff0af83193fcd0363ff4fe330b840d3f7d0863f0d13644c4fbf2b68d9e1c18e893ebc3aa1844fab1f588513e8d1264484f9314286413e0c7320af9579307cada3748eca3078e8a448912644e4f672ec8ea93a0d06a4484e7b4268f8133bd096))) (q (q (ReplayFast.packedGroup 6 0x54bcae63b28ef63be965554acae22b98aea62f937632c935d549ce062b88ae62ba8f1613f952654e822254b952a54c893e62655272b9952554ec32a4ff55273bd8eca57750133048c692b5cae62ba8ad657387125494ad72b98aea1bd86fa54e434b2a28a86404423760698b65d58ad608d8349878c0c20eb61df2b98aea19b8761876d55e2ba96074d983364a1555f0c9832a4ac55532ba9521552caea55487121c186fa55255532b98aea55796061bd9551557cae62ba86ee1c0955d875e09605961d30ca9399548d39a0ca933d544cae62ba95122b98aea1bd86fa54861cf02ba1b9872cbca0ed61c72b98aea1c3870a1bc955d0e8c0ae0e861c32b98ed6598cf063bb966186fcae63c661b32e98bf1566cae62baa1b21d9401714780167815513544871256661bb2eb839d86ce1b21d861b70538ce186cca8a2a185221a561af2fc907a3ed45e32f29e1d177c5e227885dd86ac06e1e5a1a77718169868c05e759619f30b845213e619b2e98b5a839a19701a9d65864c822775611b32c8e8d48ec7d224c88f548dd23a48d805158ccd26152562701f8212846561f589961e24c9631585c94e585561b24b8936586561724f895a585562724a8946589618f3088c8d7dacec27da5f8b2b39f89862c82e2df808a1f1618728b89322b4618308f814a014617f28ba17b2ad8ad180ecdda80e61774509146419909623c89d22b46173291811609d82e185bca2e256829585ac08a2df882e1f0616730b8b8e1178c95568cbe22f795a14ced33a59561634748bde467615f2fa9379856d0e242461572b28ace78b5bc71fc8bf56cecb8a2e48e696cad4922f8938d564d39e2f7938d563d5922f7958d654cb9616e8d85570da2e75a99c956ecace31f8e7155fd37a56e957e570591f65483ca0f0991d654dbc60ef9951687da1e6d884226905a1f10a841e6795a0f7039a1610d9b31677da1e6ca9a0e10999dd6cac4326ca5a1f6929b6a1089c1567bd9ee10a84366ce59ef687841e67b615312383dd853c4327345a5b853a15270a842a696615310b8442684614f72c9c0610c9a39852d26e2f79221851c086850cb8e0e15253494a142489894e48561432568946491525349a922224d9251709dc2618f862e7045c2772b8636709613f308a13b1068c9584dcb960e05b2b10f9b29819c0920df5b2730e84b210341f72b28d6a07d95b16c0c56a6c05a338198dc5682d42a51d850a51459db68299da109842268c59db6d484326765a0b6ff9b2610f9a0984cc03e0a4612f2e3838184ac08e0a44eb33ac8eb636a9991849cb221f061232ac8ad1847cab22538ad1078cab22518ad1076c1e20768051846c13a06761172f6a0d9844c09a02889c1843cb16336610b7caa0092d7ca422d7610730a886d840cb262fd60ff023809627060fb8329f4183dd0363ad60f306d81c20146073024a07183bcdd638860eb04e81ed330ceae3308eb1839cbf241e8f9d838cdda0a560df2a688d5836c9fa286884d835c97621260d30098549833cb36361605f365a05d832c2f20ac8319331ccc61e55df30bc9df1831cace830cc8a39c60bf2fc81023d490b582ec2f22a960b7242897d82cc85e23e60af0fb868582acdea1a35f6f0ae9f6d829cd9a3659459279c9e637153373758c5638947170a787164cd5eb73ba8ab67ad60a3366a055827cdf23ae609b7519c9215a9b95825ddaa3d860933188e257adcd467ad608f2ca8d85822cb960e360872f79099820ce923f78ad181fcbba2ed8a2126ccaae26c607b139891d81dcde281bcb96361533b4ce832256060472dea045817ced281b59a7817a0766699c8181dc56215a9b75817dbb68179cf90a5c2962b460732e384820e3606f2ab9fa981acd467d4cdd27d48ad9370cdc2819ccee2b460635e6984e1569819817c55a729605b0fb86913fccff2452605728a8d422af9fa97c6de8e1c65eb77ad9eb10a5df1a421428b0a580260a260537f088fd813cd42370604b32a8e91811cb7639a4b0f2c39039799cc2e79960433498d8580fc14210346b335386b180ec71e7e16037024838d80ccd96370602f3088b491accdd61ac4f2f3cb9d6e1e5602b148a02737d868d808c376331d04e3e74cbf3318cbe2d2601f63c95b23998276806cb8a1f060171fb8a21279c9e644460132ca8d7d803c86a239600b3488d7d801c13a066600337d8eb97ffc9727fec7d62475ff72f88dc97fcc4d65be5fef27d8a1e0b85feb02587bd7f9ca9e2385fe32e487c57f7c7d243e5fdb07180517f5c7c62e288e1077c1d607780517f4cbea7c55fcf7e78e757f2cc4a3994d3314f8d317cdcd9e7cd5fc72e69e2d7f0d0664245fbf24a90f97eec7d625f5fb73088c957ecc78e34d95b17ebc74e0c65fab7b289b17e9c0961f05fa328783197e7ca9a2395f9b36b874e3ae5f971d09f8d7e4c0360a05f8f37d8ead7e2df2a2a95f8732a8e8d7e0c08a01f88dd7dfc08e0665efb2978e850ffc3fe1a442b70ad9ef9245cc36245886d) (ReplayFast.packedGroup 6 0x7d85f1b470832a45958bf28a98bd581d55e5815eeb12f84b63ae5ee36a6856a68d5ecb14b9e4d7a9cdae1865e8b27a8a060b85e4f0a8824d77dca4a0479f01661e12e0e08b9639957836619d0e0f29b7d27cc9f27ba56db04797825b65ddf21488462df9e2d769c0ba01f812538acf1e38a5beb28a9e994b6c956253892e4b64a672628aba2995b1f46d91ba0145a1f463918a0144dbf36f89d63725a0f43f8fc260159132ae8a2a64459b33528a2a2f8992e7fd59132f7879262fdea637258ab28a8d4226a8dca1e3a115624c2aa04482e15eeca3a2ae879235297b9619c73a55e4c1f365871230758632b087925f5585f1be86ee516585b0cb83324ac585728ca05d4cdcac24cd584728b9da5245ca72245583f28c9df5498cc2e498561f585961d586c93e58650d736790d560bc73680a58073b598055a2caae5a256832e49681599cdd25995827021837d0dbc2be7eb433f0cf836d34acd2a2cd8b2a3368d2e3ae581f2909ee1601cdda1be8adb3658ad95fbdde625690924388d115f8c98e7a257d735097bb7b289a95ebc9321f488f15e8caa6245c15224540c703188161fb57930be8aea37a8ace2a9578b1aa93355e0cb2e2c78bf95dccd4275457175c599120f183ca6c757631e08b422c78a4627095b209e8d7d5d6cd96838573f2a88e715c5d9b26fa83be6e7570f85292695b6c7821e18a4a21356b76879a0d5a6c35e677843a67b467719d8aa548ccae62648786486cdae5a65217485892a2519219485d23224c9215493cf0a493569b0ab8a21498c452325524f2d28f0249b522f493922e1e4926114dc14214d568b2898ad15a0c9ba1f156673b28fbd38ac73e7e34c332ec8c322d24e1f3878a5638a4fdf2b48fde3a355bf28f9f1a7c5403300c8199552c0962e29e4d549d7e2107982d4cecaee4c24e8b30e84f92b5cc462d24a0f0d08e8922ac8aa5d697820f1968122ac8aa5a283c25ad48ab0ef83ca5eb477703081211dbc092850475f2c583850d2cb8206bc0920e14017005821687641473b58f0653d40170058a862b98a6a1dd85b205181ae1b88f1a399423756f977106bc76e1dd85aa5998ae61b382363c4986a5e6864e3c541471dd85aa5c581ae5e681461b38235051c77616a81ae5c5979a1db97722b98aea1d786160518f020d241af1dd97161db8a6a16b85b227b98f216280161558a0a2838a122b586e2381933a06b88aa5bd973e60198665e8806a08e8b6e34690f655489a60ef83c2615969a86298594cec76e5998ae62ba8f16549875e18581463c08ed64ce55272828a0e28489ee5bd84225f54ad71dd97161db96661b38ad619382363c54ad708d98691dbc77616a96661dc876e5e697223c5843e86798b51dbc7765998ae65c58ad65b9876e1b38f111dbc6ea1db87752b5c7765c586ea16a96665b6978a10c976254986ce1dbcad655284a61db55bf2828a0e28489ee56f96f55b9d7925b984265c35793108843e5fb573b5b6976210c97895c5ce525494f175ff84225c847771dd96665bc8f165db84225f380165c5981e12a84f15c5c7762b987723c6984d1ddcf165998ae61dd97163c697215c5cae610d8f1a5e64f1729a80162ba89ee3c585b616e98f25ce984676b982626996c34d8832a5354f1759986c22a280162a18ae62ba858e16e8f160c7832a75c930a1a3869618584aa1d94f1729a8a862b98aea3c59371599c0162ba96574d0832a4f3564717f963b2ef83b1147cd1a147552b01a9529579cb82578c0860e155df3e68f5203e55db04095cf3d48f99571cb2632555bf10f985d566c31e4d0553b2a28a86816553320e812554ae1d60dd42372b9a1c208d8efa3b2965d3c5cf1a39b476f2838a121cac58a184401700584ea876451b30583e1005c0161b29552106855616a85ae16285b21468aea54e9345146caea2b9876214685d62b59772619973e6018b6e01c8d1a08e95be0dd451b2ba8ae61d88ad65dc98665cf98062db8072346823a0dd8f8a3f6851a0e4952e5e8434b2ba936a4c3832253a40172b88ae6337801508dcae6870966e3b89659005e1be1db80163c5841a1558a8a2a18a0a2838a1229a89ee08d8e7239b845211d85961a48ad660796f65f5980604d8c1a18d83e677786c508dc76e3c58ae22b995321db80163c5986a2b5834a1ca870a54a40173c5841a1558a862b98aea29a87661d8959a87785d617f862a11184521138f1a39c95c65f0979a62d823660697220d08bae01a8c122d985be0dd98c63e28f9e3468fda00555c72b88ae654cd5325718cae32a9645571d6523c196651dbd55213f8f162a18a822b98aea29a876e1d9959a17f8446114844e3c697ba5e498aa5c598be39c83be5b0823262488e2340888258e476f60f986286f876e62f55372f283b154ccae657995da3b495e11cacae62ba95e654d872a5715017772901554bc0ce0eb55272b98f112b5e1c62b54f175498ae22b98cde3818f1654b98be54c8cb232a94c554ccae22b994d232b9501)) (q (ReplayFast.packedGroup 6 0x21d946e1bd82ae185939a50886a223d94aa8158ae6292898e607a0d6824e07e2fe48f718594224e688f6815d4d635298aa53a48f736b82ae2b98a4a26397e279687ce530885e1de901e41888f624b94e97fdc4ca89e5ed70ca948d7b1e15a3435eaf3588d317a1d4221ae93cd62acbe27a158632f88d0d5f5c35a0d58685583cd62387555f35c9ec5471c4c23ae51bf0719e79134cdae1cda00218484d21a650777d880511c8c29e1c89ed53feccae8a74ff72c98c913c8c95a24c960d35dc6b63894673034867126be2a226b4c1f02e805121dc0b68ab45eb292897621440b755780b689f913a41c831e0ca8c1e4c285ea09e9ead17ae27e44f8ff641f913a3e890724e68616512829e4209fd25238a4a04782e217a94aa2d794d62af98a917ad3fe374a09213a93cd02de2c68ba831e0ca8c1e1558ade0c296067fd9f1a51291be47194f636687020a78876535898a28a8abe350a0565f59f3a094807643f91023fb90763e8939a17a85e602d906a0e4823a51b93fe0959eca38a8f6a7fb8f2204c9ea121dc32a21d94aa0a78702366830a7c69ff63078a4609e8b5e4e6992a5238d767f490fe4458fee40c85ea0e493fe8b8946e1aa877921dc29e1c08d9a0c296060ca8ffa5358a2a35098628159f3a523825243f91020478fee21d939a7fb85ea51b8e2a0e493fd3fec29e1c08d9a0c296060ca8c1e09e939a8bb877a1aa86c251b93ce37da0ae3fe8fee43890fe7f4948e0479fee3c794ea3aa8c562f88ca234160af17a85e60e4850682b93fd8bbc32a307830a581939a09e8ac20a78702366901e40890263fb8fa241f85ea7f4839252393fe0479fee38a946e5e294e97f4ca3a7f462eb8b186163075feb538949a1e494b57b2c2fe7b25fd77f588d91d7c8ba7fa445b0248142116875e1035eaf0949eae53562e735090698b8ce2a1cf903616585b210086858b7cdae1d2a2718b6c86225b88e18b5cb5a0dd60af1cfa0ad813ca2a81362d32dc83758b3c70a1c093e58b2c0ce07a60af1b2a0ad81ac7b2434a0fe84480a57f7c9267f74e1f432a279307cc1e3875eaf2af9ead307cc1e8ab55a32fa8dbd307e2c63078d460ca95a289fa06a44f907e36f8bda5578a3a28a94d652a948e835c7a2047a0d5568c32a56894f581ac71281a55a3387832a56894f18aec93634355a356886197a1d51636f55a31af8d463c788ca5688d828ae55a33078f1e232a2c21af832a8b194ea5578a4656896ae1e8811e25d9e85568cf1e30195a21b79ce58b1c31e0ca93098b0c32a52a62bf2af90698aec6de73e62b72ad8dc328c8dc18accd4a36f629f3438f4223f49032b98dae0aba0022408a21307ce1e0ca8c1e51b94f21bd86aa3758ac27b3a05d1f2c9c21f298f1307cc1e387c32a5084c1f0caa2ae1af8ac23518c1e8a7944a1c094ea1af8d463158e1d8abc32a53c62ab7808a218a9c88a2014dcb2f78a3a41f8dca2779e518a8c78e212629f53d8f1e232629b1a887798a5c2aa8875f5f36c9f5d8a4cdae1cda0018a3cb8a1ee628b5459f157b3dece1de60932b086c282462877229ae21599b7d2fdcf662fd62832f88dbd386cdf6386869221bcc4221b627f1c49f690bbc7860bb4c777ca8c757eccf5e3d24dcb41f90523729fb2201627b36b874a3ae627736b8ea9582c7121c096092c1ca0e02b8b0589ccf1e3ab626f35a98f189acdae38a626735a8c8239d62632f7894a3434c7739c8e6e3588c75897c09287160132c4a011896cafe0ee620f2c4a20d36dcb2e2d08db681662572c78b2e2fd62532c88b322fe624f0748979892ca2a7ea48772b782ea3758875891c0ba07a62435e6975615998197f1c0a27f1623f6ce87b9768cb16768623b16da237026838988cc83a30161df026a1dd88bc242153622b2c88b3e32562273478d7e2c48db5035c3ae0ec80d62bf62230568415887c7de5f8489730b8411223c88e2948895886cfc22b662172f8958d449c81e4495eaf28a9ead884cb8e0e2620f2c98c8d882ce16752620702e812106bcb9611981ad87dc46a32641a311381a1870e1f6870620336b8eb587fc47632661fb27b8aa587dcb1a2cd8c8d58aca2a28e962987cc85e24a8cb285d8e9187bcc2e10261eb425a1e724aa121877cb8e0e341a305081a17f6c1ba7f643f70fd8691871cb960e2606b365a069870cb8635e614b3778e7162fcae21f597e12aecbea2ae879262f5d8328c8ab23529d817eec71e0a54a672139fba21248773e890722b08a2a35089aa21d8a65760c9461e49d822b44e1b2b98df6559869121dc87638660cf2c5a0cd1ebca421eb61432e58e75845d0d20b860e31bc8cae1de8d0e40ad0e240a59133529911817c6be3518e21387c77a7b38e1d342ccae7c38f423425f0f32ba0b1721df0e3715c2b15386116ffdbfe70a9c8618d9cb16ffe05e705862e6ff605f18f863271d605b1e18992288602b3178d096cad1520cd91c9564db2a2fa95917fdd16a7ebc32a472417f05f818a0145f63291826e) (ReplayFast.packedGroup 6 0x1fe87956b6dd9a2bc564f3018b7a17d85963498bfa81f8a423614d5f26996a27898d5d051c1465935acf0ab8a4a7d75ac311885aa0e05aaf04d9aa330583e56a7ceea8ad59ef3c19a3102dceee02d59df6a799de67b85761569acd6a7da9e6a89b7215b9b496a8c55e15e9b556a7da9e6a885626ab59ef6779ac215a9ad9677c57e15c856671f59d767799ee110842e675633333c90118cbc226140632b089807e764483f0b7883e04a43732db857e01c8371003c39e00383e17deca4a0bb805204488457a0de8284652330478a4a2b187a22d7897648c884609b82ee0609f7918ec42618e632708e825575add6a8c99ab21579b598c9c5721569ad175adb766b78566720566b65d87fe73245a71699d69593d64e3b78f0a597564f5938ee259a632300780360a498918c7c54204b82460b8430708f83058c6e20e7a763172ab8ab25295eb73669eb568cca3268c6313053841536ec7423a29d7933bca322f79de633b8db98c3d12e42596898c2d12a41fa04d8c1c0868c0cb820e26217053840557bc99a2638291390ce62390558f885958e2fa95ed845ca4609da1158bfcd261516237173a2358becb522ea880233f8bf18bdcb56283a2f31e5903e3e95ed32919ed1084c21204e8122014a2460bc9e4d30fcc3e10462ef815981589fd0623f0a27d07ac91e1f981e98bac5ba87160172bfa015447cc3e102425b44782598b8cd9e3b882958abcaca3778e65362c98e2658d898a8c70e812629f36b8eb989fc8fe23e89de7be622337d8ea9887cc1a12583dd0eec026007854a2ca83b9136c5fe136621b1ff87957c3c42e2bc44db13683ad310cc421035eb728c9eb5664d992387566f3be966d5e2c92e7c349b33bd9789245ca9e245453b28989b10bfc2fe14e49ab28989a934ccda634c562b28c9629769c2127695893292989187ccc42888601f2b2a01d85bceda85b578b2b0978959bcee259b61d31cfa001835cbe65fb60af1e28782239606b3748e25815c99a26585497f2cdae1d28e7a3875eb32ad9eb17eacbc6336582b60a841e5f75f2f6d19bae10c99f914ec53a7935f1f3228e757bdcd4a7ce50473dc904526acaae26a4d773758c5a35d5ec32b89ec17b5dcda3859d3d42bd03e42b5ecb218896a7fe5be3352968a33b95a1666d99a6e183be6f85d0f2f797ed667cdde89e58571f88a215a0c09e211560b3529855490cab287c501b17586193edcdda0c343ff79e83fe0144faf2f89f153dfc2a209a82e1341c72e3eb4adf04f81a9279d8f22738a4277549e32e29e2d262c242240c09a0a448771e492411c8c09e5a04717511879250f45534068fb514fcbde7cb429f2709ef663c41c3874829e0708bea28e87f2301832a3c694ea53d8d961c48dc674390fe4458fc240c8e921de8caa4ff84ea12a93ce715841e10a842e6e89a861db9d490c3cd967c7429f8b18876070830e0a7861a0ca942215494ea1fc8c063778bea1cd8dae3ae8ca21c5872252a853e13c86d20648c8a39d8d36568910e438986224889362388862530453f3288cce13a94c27a1893614f87791c8c73653a87f221c894a6449d0624094d51c5cca20ca870a4ff8cce1c594c10a7e2c60ca829e070430f0caa2c6070946e53a82ea1bd829e50886a21de901e4098f7e41f9e52278830d0a7c8762fa8a3a2b79e56535898a185944a0a78d9a7c589e643f87d23fb94c21c881d24ff4abb2b38192322a2d9298c09a0df47171f489368a745532b28ace53594aa3528ab9134c5520dd41c38b19ed60ca8716134811e2928a627c0825221d94f65088d961c481c25358a2a3529bea7ea90fe295a219070d39a37a8aca07093fe53d8d9653a8f1a32a8be23a4913e450907e438a2823418d367f241c36078aca48c838a508939a5b6861a47081c21cb9e7a75f93ce3c683626df4a63185960a21d9e5618594f64e694d65128a2a0a794ea2f89f1643f8f7e3f08ada298830d40ac26a7b2453f40a9861134c32a8b19ed61c5887614f830a21d84d2186453f0c284d25129e561b394d628aa1d2366853e4ff87223fb90fe5f8df162f894e914fc702366829e37a873e53a8be27c590fe3df8fee17985061a382e60c344d3292811e37a82ae185873636b853e0b8939a50894ea80094d61348ca20a499b20078022027892221187d67fd81f948cca4a09da069134cdae266823e0909e5a134453f0ab873636b8e7a8008a4a48c8ae637a898e6078aca5f8a21e85c9e5a1f69e7a30d84d214f8b49243c2ae36b873639ea0022b98dea2638aca29192322889e7a2f187ee2438aa539ec35a0d48611240ca46263873624089791c5e2c60ca946e0ba86f61c594f660191464528e7a40c999e512829e0c3599f185a29a50847178b19ed60ca871523dcbe28a247171c594d628a88f6512999e75c94ea8748d9a2f89f1643f8fee1c884ea4ff599f1c594d628a88f65128d9a51b86f653a877a409907e3718be2874471723d944a51b86f621d9e5650886a21c58fee66748f7)))) (q (q (q (ReplayFast.packedGroup 6 0x56a4cd38c2a2e521dc6aa2af8a2a3758eee3508e21066c19a6caa2be5b6915d161ca4a486419b4768d7606688762b287823348a4679589c256c825234d85868588dbd161c02e013804600e90fe4408fc23f9980647a91867cc85866874cd34728b470cc915d21dcb3a2d08b462cb8b1e493887649d419b476819a3c088773c19269066c19a494897a476a2561e08876489925e49187927468bea47d4877066925225e8d76476962a89591b23348dde41a8ca232b919e1e08bde746887647ca11e1e4908e481907e89e91ee48451f300b804e011803a48d92025a2a27a423920e41f91ef366984541ad25225e962a89591b21e0802e013804600e906a2f79d1a21d91ee48d968a42490e261891f147be11e7f09fdd21dc876496506b4949222487968a42490e261891ed334d25225e91b21e08b3a2cb8cd23c69d427498ca648b419b46e919e35d91da4728aae06691d23c18ace1e0878a2f7906a458c8e608b88d541acc4a5fb419b2b3878200b878a01189820664d774768b422d18b1e2ce8b2e46c8f1e35d91624938d7a895906a5c392725dc925941ad1e246c8f1e35d916224f962a2d08b462c78b3a2cb924e00b804e011803a2ad8ad24228fa241a8d426c75163489927649a927a49789323c1968a350a2624224d7746c878235d922649d926a49e89323c18dd62ada17e4228fa241aa05e34d920a5cf83324584d7746c87821e28b3a2d08b462cb8b1e493921649b922a49f893e85f8dd61aa8ab64228fa226c8e2635d924a31291fa2b1a0ae235819226052172d08b462c78b3a2cb924e89597622b191ca858921625e9d355d8e2be5d8915d8fbdbae6a4842271763eb1be9e957ccc9921e18a4648659d72918aca2704e233888fa27cc419b23688d632281995a6d69a67563e72a88e658f8c3364ab62bf0cc91c9898cfa28af5f1329189c15cfca46898566f2a48a86288566328b9f11597ca7a5cf5613598966e59755af1bd961156ad5ae3bf95a9171c46217163df2b295b18f6c4ba78763d736b8f19170c09a170837d8c3c4465785f532ada30e1ac4d4f35385393b0cec27d45e070d08bae78163d30738cdd8a6cace7b0605386187d281448fb23e93dd452c95a5a248fb23e870e274c1ca4eb48fb4f4a3b24f388fa0728f824eb93ba80e914a40c83324b986168a693b123ed3b68ec81ca4eb90d632a914241981ce4f1893e23f88fa2748a5e294a2e18f3d13280e4adb24f8ca62b663cb2f7830d821c70e82163c72a788d50e3c0220e3626309e89c93d0c7d22498cae8988f4243e63c30a9831a0728759822c2a661956ab5aaa1a1805e1128225e2b78aa01584dc4ae88560bb266a0b91a2c68a1a650bb42e8125169cd2616945c7171a135420c29a4205d6304e9d618efcda2151621b018a2198eec976238553717f95352f3c3b254d8bce3ad63b70b682ce28863b34f58f064f3504b1bb90498ebc64a1628545194c6521958f298eacf4e03e512722e91258e9c4be872625b288860a89663a308b85018e7ca4656c56a30f196a186bc4ba13b56a32ea87fe0188b628bd8a0e317a1ad411c0765a842d31e78076269904502fc0be0b481218e6c4be0ed451f08e851d33ec13a33e63970b586258e4c08a806638f016887e886638b3948c998e1c5ba84b504741182658e0c5c682250f7269807608e8d1a15b90f58b2c4ba8b2637f3c081c18decd2a15363430db8aa27e6523b7db8a212b6e3425a242973b48a3224c829648e906241990864508ad22958ad90a5ca323658a5e29482957d4cd423659f51084c0ba01f82117bee18632c90864188fc27be97ad8ddcace322a2b58dccaca2a952433b8870e4905fcf2b38c8a7f3636f2428cdd77bcb961a185a277b60932e0a09188dcb9688d55a73b38ed2569621b2d5a2198dac2fa37d87421a45c330808165003cbae30684920035b1370c9b120f1999970cc35e0f2999964fdc321ff993d8d9dcf670884926f6624b3658ed68925e972af8d427a540b738180b5892cd4a89256031c086f65805fab305813605d9dc777683e154fd57254f55870d683561a65547265854d546d51a7bb554355c954154fd53e551557705481ed55cd5765618d4e55c55773518d4a55d5ce3771817554fcd4254f521b2b9921942ec2aa42e4ff72c48ff5735ca2230d9fa96facd966fa531f735931e7338cea7345cd77359ce233f9ce9882e20a75443f70149e7a0fd635b0b5a3598d8c05e0e896aa759635f11898258d6c082086a2050fcc0d618183f18d5c65a15363532d9843e865634f4188fc243e89de3a14e833a0a1217e1cdd27e163470bea3458d2c52a2a8836d429d0a62d263471ce9d7d036c0da0ed45df0e4901e3fb85dd8d0e27e421633f1af87798ceccb61c6633773c9b761099c218adcdea1b48e71434d0d20a75e2706181960144fb70af83191c7c71e3ed5b738a78dae17886113cbc77e3cb44e73a884e63375b571338bbe7874ad726489962a38a922b54d5f2da8d5d6d2c87a) (ReplayFast.packedGroup 6 0x2c7c9925f696da1d782665fd821a01c819e5f98b5a106899a1e58cc675b83c23e6979e0dda2ca15585662c797c5264d6da1d782665fd821a01c819e5f98b5a1068996263899a0229fe22e4882278b97de21c89920dd8556159857236297c65f286d215349931d7808a06797e63e68f9e772907a26483525e783c26119155264c75e5fc8991099c75e08696da106807206797e62d6857e0dd8f9e41e8f9a772875e09997da0228b22573979e0f0984645589931d796da106899226680ba30780525b8813205b58471d7808a06797e626380ba04987f22088f3a5f7820a33f96e255297e9573c75e0228352030812620897de5fc8992266875e0228352030805204c96da106819e5f98b5a0dd8f9a772816e5734b231d7808a26388727dc9e2e27888222c897ea5f78882573cc1e5b84f3b2d683c22ea8bf1099d6da106807206797e62d6857e0dd8f9a75b8f963dc875e2698265067c75e5b6841a263a18a5f6807a2dc9846616972e06795ce5fd89a615f83763e69d6e3ce826741187f204a82c609955cf16c95cd616d8461d7898e86297da2dc807a5b6841a26682d6020828e04a85561fc883a0dd97de3e69d6e1e5887a21f97ea11d96e1067d7ca611875e263a18a5f68b7201e96da10685720dd8f963dc819e5f7883a04a82c68c982665f189a65fd8596573419f24896da106875e263a18a5f6807a2dc97ca15c83763e69d6e6118a8e29b819e5b888da21f92a61e5896252b419f2a38a6e01f847604e88d60675847086875d5fec98e26682d602082855fccc1e08296e15d8c7f204a475f5fc97de1d7968e01786825e783be02b97723e68f525d881fe08580fa04082ca1fc87fa5cb97da02787bd5d8d68e1d786825e783be01797615fcc75e5a3805e08886825e783be5d8d7723e29e165d8475f5a397e661197f21d798595fcd7e6611968e01783ca5dc8f9e41e8b5a5b698aa5f797fa5fc8ba62fc8cea5fa847661658ab611968e01783ca5dc8f9e41e8b5a5b682065b884765fa8cfe8be8bf25e78ba28f657fb5f9984607f968e0f2a0b65fe985b08096e1611d68e0178b5a0f297723e68f523e7907a3e29e1661197de08897635d884fd611c80204080ae5e7a3da1388ba25fc8cf62fc57fb5b6841a21c88ba33197d95dcd6da1069d660da8b6e2d685565fd95ce5f9576312284ca12e97f2873979d56acbb256a570f2df88451d7c98e1d756db5d8970e5b6937a5dc96e208585015dcc43e10d97ea39497c95d8d6da2a48a023c684f21409eea5e783be086968d023c5ae023570f3c796db5b681465fe56db2a48a023ab8eaa13184f148ac7fe48a565b265898e361562b16c9279584c2e21e055cf265898e49355ab26589922dda02d569cc22336475f1fc87fe20097da1d797dd023c08e57b527b39692791efca8e2638a6e7f587bd307c07e264899a04e8c1d32ec9ea87e45531548cb954dcba601783ca200a0e6759527f222986d49ecb863624cd72c48b163355277220987549cdbfa75483c6671526f2b889fe2448aa549aca8e247525f5848ee23b58eca596525b1d5a2761d8525319e97bd493cb7a361524b017836a57381052becafa0f943df30684920f743970e59dea2bc467b30684928739dea0f8467719e8675491c05a081810148dd85a4c283364a0522f1fd8cc5357c2fa809407701d8d5d48ac0628bd4cef3bf8ced489cf0262a4cc701e8cc535ec45635e50f72da90f5488cb626d2521f3ba9eb118ecb6618e52173b7a2a1484c45e79944df1379535147c56e147520f11ca389482c5ee8eb50472da9045369cdfa36949172a38915481c0868ba434b11983491dbc4821db486f056886d310c15a3104e1b29c8e19342c92e34252033c099b147eca4680751f73bf9d0d47aceee79a51db3c0986146eceee81751b328a9ef51accabe1ac4da73699ead341cdb234151ab343a15a5a2519f0a9a17283e518701fa00534ccdfa34c517f04d9ce1331cb72331833d457c0c28e9500f7529bae0f299bd178c09a16d837d138c4e21784ef72d99d65166c59a197824a76e4db7159856e6ed4d7b16a8411339caea2a98a060c644130e0837e2c580221044b472d9a1a12d0ca4a04682e12cec4d686d4b1f4038f8276e47838b192de0cc9365066cef61c39f85013cd36350973e4ab40471e08d363518d42461973e46e402f7eb802d00ec1c2581402f472916a066919600b919e2ba8b460a98a463e08db500bd1f6467915e47691b200b8b3a2d0804e0118b2e2c7803a46a8f1235e91ea4789b1e350917e1228cb23399d5d3a4ccb21c38e9146ac78a264979247d919e47a91aa4768d9646c924245fc9fa619917d47dd19e2ba8f8236d82a62d1519f46791f37988a1e3c79f95467c78a264979246a915e46c91da28ca1e6421906224aa0b2328906b41a994d457cf0647650fb7e5906b2879e61275c92a2ac89d62778ad27f090f93a1cab2217a1768d38e8642189d62b44fe7425a11d388cd9628c8dda3b49fb935dd5a6)) (q (ReplayFast.packedGroup 6 0x48f96a661b82162a38a6e236884622194821ff988608682222118c0519ec1360ef842219e48870868222288923e5a9986e5a38846263966e16a9266221948e867819e2a3898e1ff879262192561a095aa5e9891e623963e329849259291c65754887221888a08682225a995621ff8f0a5fb5563558832a4d555630888a960c681ce0728f0a62584e6623948632b93ed499d4da1e4949148fca225a382160888a8e29b88da086884655896365a7880261c923e16a8946249894a590926656a891d48fc21a5a7880261c82160888a8e29b88da55b895a586923e58b81d224781ce57495aa55a98761c28d026149dbe61f5637088821a0858a8e29b88da21f87fa1fd96b25a5956f58d832a58781ce55b569708582222a38a6e236821a256961a48f962e074891e07395d256a956a5ae870a340969676f96c95a3c2160888a8e29b88da08688465c096725bf87fa558d482523961e25381ce0ca956157ecace2384b070168b0557ac21683a55cf2b19ec155ccac67d553af2e08bf93bccace2364e8369d820266a4df33bc8e8118fd95a64d863e6524def37b8df2432a0f5382d97265d8e0a65a532f5c38c05487dcba4879c8149dc01e7e4521f18f9c2144ae09605b4e832538e824cd4e9b3019ce51f2c7ca6484e970ab9e2a1844dcf2df8b7a56c46f70db861d104c02604942eb37782ea50b82ea10493e21bd8dce2a887527d946f70ba85834879421104cdde37d86de0ba90f616086f644a84121228df23a58e9a8c4952e8d94e9737382ea5088e96487c32a4d2512b3bb8efa0ba95f9373c58218746f71bc86fe57a45832a8836e0ba942a02d93490bac2ea2a8836e18642eb0ba8df616086f64d4458316082ea37394ee3fac0b64d94dcf1af8efa0ca936e7b3921d1f2d2766f347737a882e1160caa2373836e16087811acd3ba1bc93ad160c2ea37d85821ac86f702d94751accdce1608aa20db932d160caa2373836e0ba86be3778df61b78dee29d86f6573850688b87ca36095721dc85f26f593624db933e1ac912a3fa907e16083c236f47cb29187c9573c6f62a88dce0db82ea1af95ce351936d573c6ea0ab8dae1848dde37d86de2a48ae65739c7e18f9c1e12988ea0fc82da67755cf1ba82ae36b86122a8836e3778df61b78dee2a48ae63608d7e2de8a460fc84a64db933e49f95477099c7149fcbe24da4dcf1ba82ea1af8dde37d86de37b8aa21518dce49f904a1879f664d3527f49f8dce4cbcdf64d4527f1ba8aa20c682a61874e972a89f65373cdf61c086f650d44133a98e9672e42eb37d8dde45586de37b947a0ba854651586ee1429c6a3a69c8253c8aee0cd9c6e08892bd0bacdde5418dde37d841245582ea3c194f10bacdde37d940a1b782e9191c3364af42eb3778df651e86f2373877a407900249f9cba1d385fe3a993726f69cf60ba8492191527f3778aa23a68fb64dc832607092bd104cdde4e9874a37d8dde2a884124af83263ed937149dc3ca6c2441351e91561b781ca4dc86f613a93da0d89b5e104837e84b809269651571a8947943dc6aa5044f9726695453dcc70644c9f35362cc564f04c1f5c983be5ca45ab16a927e6224b235ef97960ef96c92c7d74a62b89a661d428f851828d278ca8e2638a6e7f18f7620788e1264c06a01997251d7c98e27f89ea278a28e022885116ac87e49d428f16a9691099d0ae2fc419f067975e0a384622a58a92265899a099858e153854a1adc5ee1a44267067975e0a3846a5fa84625f284665b882665a38a922a3898e29b97c61ad85b616e972e5fd8e7638590f65f69fc63dd820223889764af46b7067975e0a384625f297c61ad846a5fa84665b89e125f6888a29b8a8e78488e650646b7067975e15785625cba2365fd428f067975e78697f60a3819e178975d0a3c19e5d78a962a4898e5cb9dae5f689a60a397e62e09d8e6b0858e5f297c61a590f651a86b64f2428f5cb819e5d79dae5f689a60998a0627a82e227f89ea0998bda213968e5f687fe26382ca4cb4267067975e021a2ea5fd82665cb828e578982676b8b8e16a858e5f697ea5f297c638590f50a3c19e5d782665cb80868ba97f62a48a8e2638a6e119846211a97ca5fa8e7638594e226997da7f18f7620888e1099c086263899a16d82d60a3419f067972e5fe875d095c98e2668285067c75e09997f608680ba06797e6265898e2c782560f081225e784ba8f6a1e22c48616361425701c97723e69d6e3e58f722c789925f6875e09997f608680ba06797e62d6812204982c61fc87960958c1e5b8888a5fa962a5f285724e0a32616597c5095c0725dc8f963dc835a5f1823a15982552c7c9925f6875e09997f60868a962a4802201f96e22c88b1e22297ea58a97ca15c938235585965f4869a5f1862e4e24b1f01c96da1d7821a0088b225dc8f9a7728f963dc807e5b88a6e264841a2a38b1e1fc8176004812a4e482c623984725f285720954b2306797e61d78a9628183c25e784ba8b2a1e217f8319) (ReplayFast.packedGroup 6 0x48d55b72b395b532dccb61de40db2888afe03657df8ce87795f6c7463ed57d344c81995f2df965e98daa5be57c72e288495efc40e00883855edc7525eac1e6832971300b81dd3adceb65c48eb95e9c74275e579f1d082fa1a648bf22888be2a957872ca9785432ccce00b90c9572c6ee1bf95c95e3c23223757872cd8cd95dccc8a7b9575f2f98d0d592c802592574f32b97ad5d0c94e343572f0e489da3eb572b36592155c4cdde3c7570f277a2a53fec7d23fe509b2f890995c0cbde5b8ca3a0c356db2f8967d5b5c91e5b2ca9a2a7868d408cdd20c34e2728c8f0a2ad8dd61aa877a408902640b8fa241f90963898dc633f8ad15b1c36e2a88f1e14a56bf83281dd5acca762a688d9435c32a4d84cb732d90d55a9c8ca051569f24fa27d26fc18226f56971b283ee8da526704792655a4d6925a59b6611099e95a5c43a10f9a455a4da7a6e68436737557703489fe2a9926e55d542f46486aa47751571af915543dd0f650b568f65d9b760f29ce5456c332456568729e869559fcd9a68c50d329182d6434567b263a0fe2b7564b02b8baa82f478b37a86951e1c7861e2891e00b564314b9e6d58fcc3e39c46af51b86ae4f3511f87b911e39c56372b28de23588e6d58ac98e8dc56032ca8db270a429300d801e0a449cf29189cd571d55a0c1488f252879222355b33b6a11d56aca322b449cf2b2911a805a3dd102caca273438f10284062c5838d55be01656c4f33009824a3cc555b008a131553cb9680d4a6b29a8a863994ccb3328daa8745333138a34135dcd764e8532b2a88a7a83053272b39f1d4a3c09a88b8b1a0e2527b2b1a00d499ca4a7d649ab1e389a9494c7068b8524b2f789623434c6f2d8875e4108c6d483d42a1a8947544ad60255386ee55650134d9a37e53a4f671038c4210283022a94d5f0cd928d307cc7e2394b232b2a26d2c0c7423574887168a1c51efccea404475f2d8806e1e5437305381ed0c8c08a1ef42572888a8e2638a6e816822208588860c882565b59fc626488e1095c21608696720888a8e263899a29b8b220dc87be57182561fc8852238841a11c86825bb96de0a180ae0ef96d20b285724924373085821a59c822207f802a02796d20b28b020dc970a30786821d783be5b74c1f59c9702214970633f88024cc475f017898e1a08b7e5b787ba02b87f20418f4a3e38b464ca8c5e4c943730dc875d2c0c216086967202796d20b28a6e00a82225c081fe2a388e21ea837249997050dce19e067805e1a095aa5b7971202b83be12480fa2c0a1cd095c2160869672017822207f8a8e29b87be57187f221488e21a0a19e5b7819e02b83be0408f4a3e382565b482ca0dc971a58a96ee10792e52c8c2160869672017822226682c60b8809e1ef87f221486825b780ae0ef81063d28f8e307898e266841a0da85560a443232218a2229b8222085821a2a3a05a59b920e238a19e2e2819e04d89920c8809e1ef88521a0912a1068c8a3c78bfa79c8f6605196ca2c8925262e512b2668c1f13ca25283c4323088821a0858a8e29b88e226482e20c8499311a9dad0c8ca6e08582222a388e2867819e04d887208681fe26483221a08852307927a5c9912a5d1527b264813649e956e44ac42244a925555bd56e5dd527b62182ca4c2930e25692f9495cb5a0f29d65307c99204d967e59e96b2108816e3d89daa8b5855615c857e5a4927a5b143232648a6e08582222a388e2867819e04d887208681fe307967e5a1842205b8f623d69daa76695625af83225ac8b5a0f09d650c8c4ca56a8bb2470915a56983220739165307ca6e08582222a388e2867819e08681fe49584ca30787be2148bb256995d70738781307c992867819e04d887200a87aa56a95d602b963626481365d097263079746108880205b9fb249156370b2930a4c392fa05a895a3d89b128ea55d75ca97a65ea956f0b2926720092f9495c99204d8872363926655b816e4958f5a5ed972a7668c1a0b283e2122923d55bc4225c982ca4c2930e24f9301495c0ae264813605b8f623d68f4e76695625e3974e0ef82ca03e520f2218a22088821608695c6007802200a805602782e2575920e2639fc6086822207f963e0678136495875e1a095aa49981664ce8f623d69daa3d39d9a55b82ca5af95625a1556f2639fc659e972655b97294ced30a253930d495c21a08892564ce82ca4b984ea58d563f086822212ba19e495933a0b296370888a961e0831a073930a4c3923e2538f0a62384e6625533b5d288825d052575a988825ae523f4c392ea32b9301483c2e22639fc62a3841a483819e12ba19e3a2a13624781fa6538f1a051923d483c43210892565dd967e5e1972648382ca4ce9795575ca220858886088821a571809e0b895d352a83324bf55c72639dde1ef556f02b83be0409d661fc8b4e1ee556b02b83be040556330684920f852675a99776623867a5e95257108842a5da523f62c843e5e551c72c495c52c1c3c61248b05221c21a0888a22))) (q (q (ReplayFast.packedGroup 6 0x73688823a68c4f520895a52b4bef0689a5273c92ce08c95327398b525899b76021a192732806e22291a279b87f21d79fd675b841a10c90b65789c222e588ea73e8e6a6f694b62ea8d8a3138bee34e8f2d79bc0ba04956274b3953273981a26949cf210f9c7e1fc9ef62089fd673252cf088962665d99b273d92ce7399e6e0f19bda13688ea12e80ce0eb9cba70885f2125921e1a193e97acc41a0e15e6f3a69dcf0cd92894b3d9760689a5273c8e9a4b3881e79b56270689a5265d9cf23a68cc608892cd331c1a26949cf21fc9dce7e19cc9068c21673c8e9a58981a6119841a65d81a27368cc6069841a1199b762d18f9e41e8f8a7669e162d9844e70899b273d800e2619bda1fc868221e9ce578bc5fe72e59a71828a2154cc83a71f481b02f812620688368964fab01f822a54c4cc76dd9eae65d487b33aa1b1068db7665d887a73281a25a383be2df9e326f641a302589222d999760178b463e68f9e3d48f3e41e81a23318b122df9ce62008cfe66a8bf20409bda2e980aa8e69cf5331c09665d9fa678b87f2290810202a80ae6f6868212e8faa57a41a307f895225981a27ac8c6921edb762d9997601787fa21e92223319d6e5a383be4318f9a6f6a3320dd8bbe73d84be58e85f276199a5803c166254817555adb7669499760168b8a1fca00655a82067369c322078b5a73960076dd84224989c2155ada525889b7601681663d89daa3d39256739868255a9bd97fcde0e73d5dd304d8c166b78c6a0199dd1773db7610f87f27739cda2079ce65a399b273d8cea8665dcf6dd843e2d9997601682062209dce05e9cf63d89daa759968e7f8cb7e7835fdf2e3846a5785fd71d79d6e43187be66c9cf57f0c4463a2460f612984e02e860e0f09bda8f684ba0eb86062bf460f306984a613833e3e29e16766800e0f89bda12284968f6952e72e860e2bf5ce301b9ce21e55fbb0829cd97a0c20205e5c335889e82739925670c8f997a0d6222dd92627089e820598f6276aa1a20ef88126f65e8307f897e24286827a05f93081887e86a5f876dd9976222843e7ab8cc57ddc7f61e55f5b2ec9f457accc1670856471fd9645773c17a773a33171fc232261564721f8b5686a562304d92d78679c214b3c986736820622092d625692cd4b4cb8a7e94e9b3a682164b44e9b3a69a5252a92d208c9cda21f9cca85a9ce64e69eb253a4e9b4b482223a6501340494ed3a6d4aa6949cda2209cf221f9cca2e28e9a4b4962253a926224b94c25919fb671f564765d805a07f984a6139f5a11a939a6dd968e0ef88266f680d60fc964642a5f73220887e73ca3927324e9b53a948e4e68be63a65f5b106862a12283ee70881360f69f1f77681657c2c20a4a95ef7220888a73688227325e677999a517accbe253b5eaf5a383be7a3c6826f65e8373d867a6f65c337729c3179bdcca22282024a951bb44891b979ac90a7fc5e670809975798c41a1405e2b78a93ea1bb93e5797de5e1bc870e51f5e5f4fa86fa5035e2b1bc86fe50d562f78a8ca632a93f5588d5ae4b481ca51b94ea4ff86f272e9e5e1d3a3ce53d52d353a92d256b961b07984fd4b6d61a588894a58b52d325f9cda4b692d1797d44a4ff939a0e4952e6f65e2b540940e32b94d177ac4226945ddf4579bd976fd5925255d3700e936556bd366560c03a53b52d34b4897e58b89427364ac32b0a069555d5561c495ad555d5821be95553b0cec24ae5d274b08caa4a44d8b3168d89746e1f27975d0f3e0878146fd1be7b05c7f3258c2a7fe4243090a129706db6e6938422706403b0c2803971cd6361519c8170ade825e245e7366829a179560f35a960d1cac2be1d38dae1ca45e71bf85e5709cd968129e8e3eb5c1f44c9805149c26a1499df16f5c41a13c507785c90756d2c41a13b5b2b3509a596c7c58a77c43cf2fa80f20f34dcf3738bf9594cf023bb96515a7cca65a75b133c790fa1e048f73c088f56c2d5167f45a5b5459f393fec9422f78ff9485d2161c39131687c8626159f893a1c92a3a14cd32af8cd1550c3be8d8553f54f9541386ca9e38659df2c4a08d455d15643d47bf2d487bd307cace30759b3088a0b5653cabe6534ec328a8ec166ac3c68be579f37d979d4a3c59e4a3525701792551d7c88a1d7595b11aa385488c06248844db03384d9449c09644949172a0891507cc4ca08881f10ffd7d60ff4cd33bb8cd1386ca8e386594f3bba2e53d0cf023d058ab0379b11623c05a70c45b316c9ed1172cb5e17296ad622c752330452f14b9df1621c26e0bf56bf1d196bd61fddf21dc586f291827a7b487721659df1615cae236c9855249c85e24947730a981b21dc585b7958619614c3f21844def3778aca2c8960e63c4cc337b8cc1611c8561a28b49561c4ea1d849272499f7530dccae8ae41df0be873a56181dd0e6c39a30d50a721590a5490ccb227592415fec0a221257f777e8c915fcc02e83c57ef2519f094b1c70e1c192c55faca6e2a388e532dc70e3b78cb55f9c1ca) (ReplayFast.packedGroup 6 0x739849a6f683c60999a52588805a867a36648aa1ce7328fa622d8f5e736820605a42672e9997621c88c22339cda732966a33d8b56099a219126c39e73981ae0d09fde11a81a221c876e76b9a52732966a5888b5686a81fe86b439f06b83422e3846a73d81a221c9d8e0e19dae0269cca6b7877e0e79c220d18c1a1269bda2eb995a1639cfa7208b6a2c3449b20481ad0d0c1ae73d81a26dd849a0d09ce619d9bda8679c221089a5223088ce1ef9cda7329d6e33d87f642d8f391efcb5a21c88c22339cda732807a7dd467773d83427398ba66dd8b5a12681ae06888720e79c221089a5223088ce7369cca33d807a1fd879675b90b62fc90425a343431269b760d081ae73d81a221c88126f6839e708a3661089a5223088ce7369cca19da32e65d46772dc807a0ef80ae1fea2f286e449b6dd81ae06888721269ce62d6839e70886766f683c21ef9a5242ba09686547bf21c88c22338a66736467706b860e65d9cf630681a221c9042694962242b8f5a76683e2122849678b952d183c1a221c92563e69dca75b90ae8869cca2339a51126db760d081ae73d81a221c839e7088c1a4de86826f6a3660ef99768cb9a525889dc642b439f86781ad0d0c1ae73d81a221c841a11d84526949c225888c1a42b8f623d69daa76683e28d9849672e8682739925665d821a35541af73d81a221c9cf2304839e106849a0d09c220d184321099a526dd834a06b98265789ce673e9dae2d38ba619d9cc90d0c41a73c8c1221c860e579982657888ea76b9ce62d38b966f69cca2e99cfa0d086771df85e21638c4e6b7460f73c9b7610f8e99126c39e1069cf673c8c12068887265d860e1269c220d1843269480920d29ce62d48ba676b9cca59a80623cb81ae0df9cfa1638d1a720449b65d9cf2068887223a9bda19d9ce62d483c676b849919dc1a20d29dae23784ae08884f5183db7673c839e1099c2210f9a52106821612b84ed126d9761839cc90e7dcf673c81a221c839e73987be42f90c27669dc2362849a65d86766f690c6708956204d9a52468c4668cb50c78c384462e58b9a73e9cca1e785e26b74677021984a61380c2086a3da12ea206049a1e20ab8a4a2bf449b3629cf606888721ef90c677290c277090b242f9e16612984e8869cca4689bda66a8a0e736848a8d9849a22688b21119cba19da215468c1a221c88ea76b9c221199a5204d805a05d4d8b73d81a221c87be4319dca4309daa42f9d9a7859b7649599763629c2242b9a524109bda0f0800d42bc06a7a4504312e80ba57a9eca7694d8b06888721ef90c276a9b7649599763629bda0f0a3523a6e32a6944d8b6dd925665d84a60d9a1e234e9a5201aa2d617ca35a75a4d3b113a03d0e7dcf273d81a221c839e0d28b826948d3a65da3068c39c2204d86826f695623f39dca05d8172019806e07f9ade732a236862882e2b19ed204a4d3b0d29a5273d81a221c805a3628b8230488ea1119bda0e19d8e76b83422eb809a7329ade1df8b6216e858e73e8c4f7208b0f1e78d1a2c3439f73c9cf606888726dd839e65d8c4e694806a34e8d8b708813605d8f5a766851a1a0a36534ec1a273c839e65d821a02e84ae0dc9eca049a2327e04c4f6dd88722d980ba7698faa1fc882e7369cca8cc807a41087950e7db762d9839e6949e8e01781a221c83be8688f9a7729e810e7cb6673d8c4e1a09bda8d980ae0ef8bae5aa839d313c44e1a09bda0ef9379299d22e732487b20b8c0520dc83a7d6460f59aa21a42b8879068c1a22999fde0688a663259a526dd8d8a183482b0cc9301183c82a1839cda3a693c225393d120ac60e73688361fc9b760688a663259a5201a96223a6984a613841a8038f6276a8c4e732a16a022882a7398b5a86583c26f6821a8f680be2bf4c4f2dc887e73848370688a663259a523a69f72313460f0689b762998c966948d8a29981a271f8822732883654c9ce63259a5258899b273da19e1839c21325c47608981a52c1de460984a670688d3a1db9a522e3846a7ed9cf665da1f685991c63259c2230993ae73991a21fc92ce8368a6607f8b066f68386007809a2d083b64b5c1ca1e052cf7f19e764464a670688d3a2e3846a7ed91a21fca1f647193ae739a166708876e6949cf665d8a6627d91064b38b064ad9bda12e9d254b3c1a234e876e79951a334e81a211a91c64eb9ce6775966a76f4d3b65d81a26dd8d3a73691a269496224b59ce64b387f255a9cca2dc9f914b5d97634e9cda4689a5208181a25889b765918cc67328b8a80152cf2dd9db24989bda708867a5629cf5468c1a211d82160694d3b65d9b7601781a22fb9a5234e956a7328b7270c8d8b10892d534ec2222614cc7017a1d64954bef08b847606948830ca9369068ccc673c81a26948bee73688823a68d3a52b95d2256811e5204d3b0689cf26948bee73688827c24cc773c81a26948bee73688823319ce633f94ad331cd3a3318bee73681a26949cf22208b8252b8cf27fc4d3b73c81a26948bee)) (q (ReplayFast.packedGroup 6 0x21d56174f3969651b4abf2af833607292bd2afcf061d4869e0cd81ca48d9ede7d9929e29e8aa216ca2724ab8d922af53234c8878206d8fea28c869e4d086ca4d486164d386ee54888f64da53230ca8fe906dc1b65418a1f06d841a28796161b88c0e5874a1f06d96225858a1e3c181c20cc9321588c1b61919615587c32a4dc561753c81b728781b649fd4ee38ac32a4db41b7106961638a81b547cc6f21de41b747c8a32585817a1a7861602d934e06d93461bf877a409907e7c5927e4cf41b702d961610686e2581916645a81b547cd6161068fea38acc0e1b84a1f10691f21b841b740a8e2a06d89f62879ea216b82e1585c41a6c486e14b3d2ce4d644f733384f557ae0ce6778cd9578d43665394452b0cec62b055df66598e622299bd448c3c264c4cc31d28cc12afcd422afa04e448a0ed576d45a7a59445562df3a185944d55acbde50e5533185934d4f0cb1684052db07093694b3c5ca4d5472b4cc872949dc7121c1934d47ac6164a64ac33158ac146ecdd236591ba47a52474c1a3ea4bd523b2bfa3d948bc7124d1522b63298e210998cd431d4065428cb253250c320095da49550af08884fd02ac38602a49a326890ad42ec60666950b730b845e2e397bd3cecf3a63443870e190b33c08f0a53b50af73399621ff9cbd410d6164b64f3b64d842263f4f2f02183893bed61e53a4ef76d99a461089c112fbdb5e701842268e460f2308bed030c086030860e6b3812511de2ea02884753a9c4be13f403300780313a6c4ea5004d8b0cd92b5355dc0e8539a4131acdde8314c4f0cd94e920fc05e5778b4502fc83e02fa07d2f0c0868714bab29ea3c5040c0ae04041230b592760484b572c38e712d4ca7678d4b0f29d9f9d299ca7a7f94a0f1fc8c050dcd93665a843263440cf0338371268c9a2730880265749a31fd87fa65948132049cd11f2c7ca26883c20f198fd268db6665983be6f340d727d80d520ddcd26d8843e690481b42e8129204dc0e1099b611efc3324c5401b08e80191e5cbb2268455377595723dd417b15481791ddcaea48e46777709045183c0861dd417b53b8efa541417302480a2239400705c800605e45533c19651146ca022a48ea9040c05a04044f71d2a20111de23616e995267586250e1d4fa3c194e9099cb8278c422b61098222699735003dd9a00341f3030807e08a881906bd4c624c94e9068c7f21f041772eb855287340ab06b817607c9fde11a8b8e65d839e73980aa0f183866f6801e8e940ab06b817607c846a0e79ce67f7997606888721db9a52588805a02a9bda02b826622d9cda081880205a9fb20404267068887206b817607c9fde65d839e739876e6949622732966a2d5820286a41f306b81766dd81f209999764579bda0f09e72739434310890ad099db760379ead07cdb7605d81ae0688872099997607c9c220d09a5201a842242b8f6276a9d660cf8b5a7329ce620b95890d0c4768cb42676dd81ae05d81a221c84f66f680ae0999cda07c9c220d09a5210890ae1838f627398f4e2dd8bb26f192450d0c0ae01788722339cca2dc87fa1e5904e3d5820e04042676dd8176068887222d88c27329a522dc81f2708842242ba09686841f3867817706b81a221c9cf20999ce62d48342694817607c99761469cda2378cfe2e69dae8c3a23a1069dd2708451b06b81f2146997507cc1f206b826673983c61389bd907cc17606881ae73c826673983422d4887207c997645780866f68baa1469cda2378cfe2e69dae8c3841a7088c1631a90c208680ba42c81261fc8bf1146c23213284fd07cc1a206b9cf20999ce60d09a522d4805a13d9bda07c9cda33f820659241f313d9bda06b81a273c82667398342694805a05d8872612984e13281f28db9fc27089db63d89e0a7708a0e886848e7329cba22688b20c58ea62a944f713881ad05dc26673981ae6dd81765a383c2777417706881ae73c82667398342694806a10f88728d48f9a77290ae05d817a708813212c8ce27ee84b207c9e6a8db8bc27e543430d09b76126c4660248cf902ac0de12f8bca0ed9dae02a9cca59aa21a018904e3d5810207f84f50d0c3427088c1621c842612699764579bda0f0834270884263058b5213280ba57a890a7368cfe31a90c276a8ef601ca35a6b7449b2d488724958f9a3e79d6e3cfa21a31a9cca33f88ba736426709981ae0e7cbb24eb426712681a206b82666f6839e6949cf221c9b7610f83be65d8676708848604d90ae3d69d9a146848a08684f519dc2666f6849a6dd83be65d81ae12c821a13f449b06881ae0999bda0e79a522ec9cf21269b762e09f461ef9c2219d997620d882e2374677068887202b805a19d8f6276d47bf11184b230e97bd19dc7f27708f4e1d79246732881e736449b06881ae0e79a522ec9cf221c843e01aa3523e69dca42b817a70884b25be890a55c9cda237820686299750e7c4ca08584fd0d0c4b230e8d39099c1ae2ec84be78741af068887273d81ae0d09fde65d839e) (ReplayFast.packedGroup 5 0x4859409191e08a51e458b011925e1b2871a5419806451909619191e24778abe16294e245294991c6c7be1b2c71a18586c91c6c8761b2871a18583321e08f824bd471b1c686ca185869e37486fa0cc862a2ad93123658a3285b8df2364471b1b280460cc86164c646cb011925e1c68cc21b28dd651346cb1b29276389945200e934d389cdd21a791323ef46cb3898ab6375943651486ca4ed8c5a47d833650e858a4a64dd73748dd5389cdd237583324bc4dd71a78fbe1c19131330c04654080461c6947e1b293de3168ab65428cc247d833652792c21628a1f0cc93191c6c046287871a21d94fa47491ce0ca936a1be869e7a583365368abe4ad471b011925e28780461c686fa2ad832a375869e4d3936e3678a327a5a16e37c92ce435471b1be869e0cd871a514918a463929a57683322af92f11c6c6fa2ad8336375862a0cc8d9e1c6a16e44e8fa226c8d92389949616292b9364c69e4c492fa57485ca4914a1f2879501330c32a4dd4a1f1a7985e542945a28c88f64ea49db2f895bd05ed46e1b293cd011c17a01194ed21dc3324c3472b4ce92fd05ec04605e81b70cd92b905ec04654181b64f5872a05e887638a86ca2ad869e1629496276909e40c947647c9405276dde653e487701181ca38a472b01185af0cc931113dc93e32b91a90a6ccc213d802d011c29a1858a1e01193ce011817a21d869e1b293fe512939a78a83921de901e4098fee41f89da5f8429b2878876011817a0a6930a0c7872a4d9429b4f3869e1b293fe4c2944a4e69e2a0a68d9a1de83927bc404721d8a1e1a780464f686ca3c1947a50286f20ca83320cd93724c592be185858a515949a6c293a5162c5ae668404721d8a1e3ba80461e0803a4d095324d186ca4d491964da40473ba8a3221d8a1e0cc8336364862a4c8804647a8eea1a78616463918a78a8abe7b395e1011c2a63758eea28c869e36686ee4288cd234d8046585914e01392ae291827a7b4992a0b88a7a16292a6022824e076877a4aaa1ea40b5617375869e36690a20118d3633496164fe8d9a334919653656170a98a4609e8abe5cfa17264a99a28495323287887628c8eea0cc833636492ea4c896c64bc53230cc930e465cd9a1bc8e25364c69e3648c0e46591924a78abe185946a50d9e2a6ca4d934b986ca4bd4abf291827a6c7877121dc8764c8937205e803921dcabe53c8a1e2af9616072875247092365ed82a67d982722d08a7a2a8939a52385b289c8bea5358d92))))) (q (q (ReplayFast.packedGroup 2 0x1b2ca7a7af464716293fe1c38caa3b18dd21a791323a345cb16280461a7925e172946e3dc8f8251245cb162930a53a80464978dd21a786fa53b8a3e7a598068f294d644e948e3e885ca2b094a9162c58a1b2961d162c0461b2950e1b294fe1c6858a1b286461b2869e011925e5418d96) (ReplayFast.packedGroup 1 0x162817a011925e56b417b16294ea17282a6162864605e85ca162869e1be94ee7da9e9644e94d63e885b22b08ac652a417b05e841a61986e1)) (ReplayFast.packedGroup 0 0x11c58a53c804616294f6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(1,18427031855117),(2,16317984118956),(3,7017952859361398823),(5,114357),(6,3662869445675231742980),(11,105667),(12,23123270279),(14,33616415),(16,8527011621721739),(17,66157237),(19,1811046918475095534096),(29,2238015589686994965),(35,28369562253),(42,67205180),(44,4439755827360402070),(45,32829983),(47,4205497726609199748),(48,2134605538298818797705),(49,15833180768905),(51,14179611004560),(53,8705823863299239),(54,4439367835574685334),(64,4758337235311401481),(72,12389542072964),(74,26883465353),(75,12806297577109),(79,8811378329066123),(81,130177),(92,8318657665518213),(93,1035021001272032513545),(95,3500891359399975558),(102,26267918590511),(103,55399466),(104,15695472822345),(105,27425579149),(107,27678253641),(109,37810273),(112,19495186975),(118,7296518385902724),(119,4510438269627737220),(120,12393708110518857),(122,2198916836731160961162),(124,7825389789190793),(125,9024618896928981),(132,3501068108042410633),(138,4402950633113561660),(141,4259257241962576941),(144,14592735259277),(147,12252775786643),(149,8670640300698769),(150,397288140450902393228292),(153,61165221),(162,28501422229),(163,4276848810611996680),(164,28501420679),(165,4476743351833150),(166,9024753371012770),(167,3970782161138690180),(173,12599998097555),(176,6838365632402564),(180,4121803489292309),(186,66975412),(187,7085755747341444),(191,12875144177811),(193,12803069782666),(195,2310319824512790590),(198,25543128214),(200,7438223057164425),(207,20075359784997),(208,18427031603725),(210,61164173),(217,31586864777),(218,10277415978813956),(219,34273574554),(220,2180108498599760910856),(221,10280715588487684),(223,24204364420),(224,30648916133),(225,129),(226,30648912516),(227,6556686113396389),(229,515273876609958972247558),(230,2208627126535142860979),(231,62771877),(232,10351222039006729),(233,10351222040579590),(235,24473325190),(236,30917876903),(237,30915776134),(238,12531150966405),(243,10422899003640849),(246,10488934797694474),(247,10492578540574247),(248,10492233332577802),(249,10492234943190538),(250,10492234943714826),(252,7825802243693735),(253,605380804738976608546262148),(255,1182384384255813952801924),(257,12805221734026),(258,17418832677012),(259,16103756617354),(260,13763663172230),(261,16105367754378),(278,23398795917),(285,34021434533),(294,84621),(308,9752950007155204),(310,97959),(311,62750375),(312,122535),(313,34556714175),(317,2309826003126754863),(318,61429931),(324,10770410850248210),(325,10774259678341171),(326,34426707155),(327,21043878585877),(329,12599999410835),(330,17626477194911),(331,12874877315219),(333,31455794829),(334,23380216818196),(335,6633810581368914505),(336,12806297577106),(337,16655125670067),(338,16654588274322),(339,16655125145234),(340,4258730649459182220),(352,47266868),(353,8986473002528409),(358,32932980379),(361,32931145365),(362,8318039591262733),(363,39907425),(368,25412323989),(369,64322213),(375,11298451443179049),(376,45173397),(377,10915477799329305),(378,4186567089708147336),(381,64317079),(382,32932193941),(387,62235277),(398,12815647305127461),(399,1755833668441002243592),(404,2189945772035003479693),(408,204605),(412,16934844343431),(413,27297354648085),(414,3908425483557385),(416,119463),(417,13081982624938),(418,1182763120097559780877466),(427,12804933319221),(428,12805221678636),(429,4510227164474201242),(434,16245362603660),(445,17547667518616),(453,7473130102884918),(455,2310319753507403311),(456,32935873173),(458,27420303896),(471,22279759104525),(475,62212749),(476,1995748864086720455825),(477,1163698193149439382459524),(480,81048),(481,62496963),(482,8914590545564826),(485,17486886296747),(486,11406619797654020),(487,22280833894933),(491,4403868042440053420),(494,15696548434117),(496,15695473642116),(497,15696547383940),(498,4185966545633048617),(507,15833181032070),(516,2180469421953995798573),(518,2272956331817722516100),(522,27688747598),(525,2180469421538457712685),(527,1006141595472317387270),(530,15970888681608),(533,8847113526539938),(539,27702433451),(541,39903329),(542,61180553),(544,41476193),(545,32930351748),(547,5984763572326273548),(549,16311525660298),(554,8178121091125289),(559,4511425017169654925),(562,34426681015),(567,16245767637132),(570,44912293),(572,11759150178276422),(573,2183724109344566825),(574,17477874295340),(575,22967090191942),(576,14592731589266),(579,1206540810373715869371524),(581,62757067),(583,16383207118022),(585,44849470025),(610,14592735267477),(612,62229157),(616,4186672297880359484),(618,23391093441109),(619,1607748180564536662731284),(620,26130208037435),(623,3699788614818142854),(624,15147331848340),(625,17418832654996),(626,16796599290004),(627,8916307591383705),(628,11841128651820),(629,4511792034520653),(630,1182883714410372420121),(632,8319551822711436),(633,8600133716494996),(636,26749511816),(643,119369),(647,34131213409),(664,24204364437),(665,16245767616140),(666,17626207213791),(686,17413864512145),(692,12393708111573072),(693,4295746193206367394),(694,4512342192990799),(695,2309849960703174187652),(700,10492441102145579),(702,10491891345806858),(703,8142874722520726),(704,17548748612767),(705,9470375512777732),(707,17280317884556),(711,4403831274281687125),(712,17416820206228),(718,62747819),(720,13833189533829),(721,10281332988987913),(724,17280318675596),(725,2365749202915385505932),(727,28642218644),(746,16245767637147),(752,32930613897),(755,9024748270476455),(763,1755833386554246068269),(765,9024756336937160),(768,25543126155),(769,119496),(770,26885018142),(771,34274623129),(775,8917410466334860),(780,4530145099213014178),(781,6633810030397002287),(783,17273598334602),(784,27291900075),(787,57361),(794,9024756732229805),(795,1145665436783329171469),(797,620166903853462719644654242),(805,31863151241),(806,33885100204),(807,16868131039404),(813,8742555905583),(814,17209454072986),(815,4602202692574348450),(817,1893062500639052809),(818,34286171823),(820,8606205913659),(821,34154072750),(823,34154060974),(824,16448965138058),(825,8811238468959898),(827,2183901962205182025),(830,45161092),(833,8140465103265430),(834,4511379444505135),(842,8988741414250158),(844,32812922551),(846,31452649101),(851,11971289486223892),(852,73775),(853,2180469421950774573101),(854,1921456566119264700936),(855,23123247660),(861,66650664),(862,25415997093),(864,33887201460),(866,37806177),(867,16383207119558),(873,17418698454711),(877,4620282292405036565),(878,9024747865200287),(879,25855734900840),(880,2310108442729429072),(882,1990149329749390351704137),(883,16042565939413),(891,1206540864874789277090964),(898,2365587071120497211400),(902,4600933646637562043),(903,2356471999337510821538),(904,2292092597885236783),(912,4565996803046603418),(922,17626207213756),(926,16930540701334),(928,4619014006835814417),(929,2310319823034555981),(930,62740651),(932,13449243307580975),(933,595841864648240012910748825),(934,23257735214),(937,62738064),(938,17626477227246),(939,17626477227198),(940,4620674419198098594),(941,34290130110),(942,17557085609150),(944,5075293753867280),(956,8915967357323404),(957,2143215012102157662253),(958,14183645110353),(965,4619543834538301989),(968,7260775513363002),(969,14315832778760),(970,4511953607518925965),(971,30648912521),(972,1182781566487657039338122),(973,204595),(974,1737062170551328463368),(975,208749),(976,4265084947042863),(979,203529),(980,207625),(983,201485),(985,2310066204542032763051),(987,203541),(989,28506688165),(991,14867740567176),(992,49114783),(995,201509),(996,2898338761752727808538),(997,28368791731),(1000,213885),(1002,16039726617222),(1003,6777925769438981673),(1005,25549422234),(1006,217897),(1007,26268053337143),(1008,211839),(1013,217903),(1014,199475),(1015,605636479689572390838334),(1016,16309915047562),(1017,15102906911207501),(1018,21239231072),(1019,211767),(1020,196407),(1021,33885114028),(1022,2310108094159674897),(1023,29712019103),(1024,211771),(1025,213819),(1027,2365442813545666369577),(1028,41493088),(1029,162573),(1030,92215),(1032,2310320030671220798),(1034,25146241683),(1036,222017),(1037,8989020060222626),(1039,201541),(1040,14183645110865),(1041,22280832846357),(1042,3429362618889694773),(1043,208709),(1044,215881),(1045,217929),(1046,219977),(1047,213837),(1048,211791),(1049,217935),(1050,34288006815),(1052,213845),(1053,1007656318752479142023302),(1054,208745),(1055,215929),(1056,10915890115400217),(1061,220001),(1062,2292093695781527081),(1065,300138674135202012910626620570),(1066,6697975105284778),(1067,107182),(1068,66161),(1069,31855302309),(1070,7825802248416935),(1072,496596367879752055524356),(1073,17482441617519),(1074,8988677133917858),(1075,12964290093174864),(1076,7755226541011593),(1077,28495626836),(1080,217969),(1081,15695473642133),(1083,31870799048),(1084,32677140652),(1085,17342319852084),(1086,34426680991),(1089,17626478013678),(1090,17626478013630),(1094,26488166565),(1095,2365748637763852916907),(1096,2364178425472197347848),(1097,31327619725),(1098,12806291779647),(1101,17626477198519),(1109,33871718461),(1110,42807393),(1111,62738057),(1112,8318657665534097),(1119,11440149525961220),(1121,23123270281),(1125,2256064901043482159),(1127,3843905729190507153),(1128,43326089),(1132,13238136261078581),(1134,4477021454381109),(1135,605503771077880293263745668),(1137,31870261420),(1142,12956179180855337),(1147,13237654154154551),(1149,4265088844609609),(1150,2365749697146938036377),(1152,2183725624265304617),(1153,64309897),(1154,32530856627),(1155,25011744829),(1156,33885083301),(1158,8986886527348377),(1159,2364612604068494342203),(1160,22279761463817),(1161,4265295664937001),(1162,2179784028320353753096),(1163,11978428677678),(1164,7508385767961233),(1165,77968),(1166,15284770000534),(1167,14179605995032),(1168,4512340040784431),(1170,6633810581368902161),(1171,16868813678772),(1172,2292127782259433527),(1173,20080191621641),(1174,4620498492369493150),(1175,66713729),(1176,31869474987),(1177,15970754441873),(1178,16383610035910),(1179,17209451450010),(1180,2365586928871181183017),(1182,8318176627595403),(1183,81016),(1187,25011505813),(1201,6415532269796880),(1204,16313948932749),(1205,45953169),(1206,10877172511344),(1223,4295746327954907708),(1225,8918858810620077),(1226,9024612846361243),(1227,8213724502527112),(1228,34273578655),(1229,6849983638351935547),(1230,20422367768),(1259,61197477),(1264,61723336),(1291,33871709757),(1348,29979344424),(1349,50633669692),(1350,13272833956532753),(1351,8811378329072779),(1352,80936),(1353,4024542159108594213),(1354,1803272466924050954),(1355,47799463),(1357,1035020967604187580937),(1358,7859196958432941),(1359,8881054496123422),(1360,1840990801943611913),(1361,2143251675183973431355),(1362,31865277069),(1363,16860476164749),(1364,114216),(1365,17479753064511),(1366,28501420683),(1367,8918857738975413),(1368,10492576661261834),(1369,4511425704489727115),(1370,7049397632553526),(1371,3970782160059717797),(1372,8318177033165452),(1373,4511425703014118544),(1374,25550470806),(1375,26888688172),(1376,33603615),(1377,8949980940549265),(1378,3471253884008905367640),(1379,13768086311476),(1380,52490857),(1382,23126890521),(1384,13238136269214249),(1385,16455824940206),(1386,12393711334111312),(1388,12393641540890701),(1389,8915898636247692),(1390,9024618896923324),(1392,1144955796130354849916940),(1393,7471892906194581),(1394,12805205950007),(1395,8810758510844570),(1396,53555276),(1397,54341777),(1399,2365441545259003714056),(1401,31317904009),(1402,8636623624956078),(1403,28367202948),(1406,8917891906114700),(1408,2134028233123330337938),(1409,81040),(1410,4476743353395732),(1411,1206541478491545654877858),(1412,14864652773512),(1414,54345360),(1418,8918855859934362),(1419,17482441613935),(1420,16860746704530),(1421,17626206939836),(1422,31320530087),(1423,1211263591891507801577098),(1424,8809175004834451),(1427,16867602834611),(1429,45169708),(1430,32943220404),(1431,17626205091995),(1432,11547633910583816),(1433,51304528439),(1435,17281662946454),(1438,2309849961116707412109),(1439,2310107478105301047),(1440,3898442266671648901),(1441,8811305308611754),(1442,24206461151824),(1444,4259573763872444461),(1446,8316453934667821),(1447,14539958841033295),(1448,1967268544432590345),(1449,34408853121),(1451,32805067465),(1452,17276559788172),(1453,3753621256284446765),(1455,6838367380127364),(1456,55655508),(1457,34291674783),(1458,13975604524722),(1461,2198916836458438424242),(1462,1182775345449262935593),(1464,2310319824512782910),(1465,8318859110013477),(1469,2272847610726866517004),(1470,16454879108267),(1472,2310319824515142206),(1475,1550035754888299650781709),(1476,7260028343755908),(1477,4295601049061874729),(1482,26267917541935),(1483,1778471352998503454105129),(1486,4259255867573033508),(1488,6633810031208874573),(1491,6020791612624900655),(1494,605636461217432907840571),(1495,6633810031202570793),(1496,20438913609),(1500,9024618900855469),(1504,2365369278208000687145),(1505,32677665966),(1506,22967492581935),(1507,8317625650452617),(1508,8916104796272287),(1511,17548612031647),(1512,4512023977606617242),(1513,17626474051231),(1514,13080231231108),(1515,11759152459977801),(1517,17546997218948),(1518,2310108438563426869),(1521,8354669894144648),(1522,4620672214666663583),(1524,2310320029586454575),(1525,25550747299),(1526,24607800986),(1527,4512335338174007),(1529,45956760),(1530,16246170290316),(1531,3027142944476187890246),(1532,7260028340347524),(1533,2328567203056293861530),(1534,8177094996856965),(1537,51304526395),(1543,34017225417),(1545,24204364425),(1546,3808369376994810405),(1547,8984959291058842),(1551,2310106995455191572),(1553,153671001157223430222937863046298),(1556,595841864647675893382732950),(1557,8142461599575702),(1558,34013015193),(1560,6633810581368905769),(1561,25144671894),(1563,2032985753218765894289),(1567,1995749427243638925457),(1569,14662395310739),(1570,4620673727434933407),(1571,18422728758281),(1572,27017947271),(1578,4186670233060135433),(1583,16933634019990),(1596,16797136956052),(1601,14311925762056),(1604,2310108094966043189),(1607,4185614698131509797),(1610,16796599294612),(1611,13273319566004304),(1615,1921998196476869644842),(1619,26130210138683),(1622,64346789),(1633,4620604874010220709),(1634,34289608370),(1636,2356327461936969899682),(1638,2143575159334322085929),(1639,17557486137007),(1640,13833995626641),(1644,62759628),(1654,4257672570829038637),(1655,32944007348),(1659,4265431905122384),(1666,12806297546803),(1667,50633437755),(1671,160640589042863799521590318281878),(1676,2310108441118816336),(1686,2310108301523187767),(1703,4406377435939408),(1704,10492441101620746),(1707,10492441101620749),(1712,59865765),(1718,13694218962229291),(1728,2365583970761425308180),(1737,32123213450),(1742,17626203261628),(1746,45686829),(1749,61167271),(1756,4602480794249288854),(1777,31333140553),(1781,89133),(1784,1182774781673063344681),(1786,13238137075837493),(1791,4258096022131628091),(1798,2198555244323287889965),(1799,4512343257544763),(1801,605636461780104487132713),(1802,1182883749597434641455),(1820,620166746334363751884552242),(1825,1182775522472788799568),(1845,595922200399177536163624086),(1859,49114776),(1862,2171499380147937171098),(1869,21240017504),(1880,27419549837),(1881,10280714513697284),(1882,4618312934497517621),(1883,207685),(1884,25009635389),(1885,9024618089248923),(1886,17626474052795),(1887,8914727983733402),(1888,2310106995454415413),(1889,64344806),(1890,17271987721866),(1891,31320004773),(1892,22989052548),(1893,32939009701),(1894,199467),(1895,9024618095294652),(1896,120553),(1897,52501129),(1898,203557),(1899,51730597),(1902,16861283575442),(1904,203589),(1906,207629),(1907,37798440),(1910,153357),(1912,2208537054542600690842),(1913,12393710260369481),(1914,2364574882970855560741),(1915,4548261677533844645),(1916,23932512403),(1917,13836814198929),(1918,8354875116201114),(1919,10281058111080964),(1920,62755015),(1921,7335878853892539431),(1922,203559),(1923,62771940),(1924,51734693),(1925,199463),(1926,64313509),(1927,60382375),(1928,49629837),(1929,3699789372880132742),(1930,25012296767),(1932,61196455),(1934,31870785708),(1935,50161843),(1936,4511953607518947994),(1938,124649),(1939,12252776573075),(1940,13238136269759049),(1941,34013014681),(1942,8670227180917398),(1943,34140150847),(1944,73773),(1948,62773993),(1949,9024618892720309),(1950,6838640511356036),(1951,17349448419500),(1953,24204329021),(1954,28360124552),(1958,6777925770110085685),(1959,62247654),(1961,66973364),(1962,16796194517652),(1964,30644963373),(1965,4406374602403381),(1966,1968078747563299769476),(1968,8811239547181722),(1969,12428894635872336),(1970,31998188233),(1972,16797136153241),(1973,2365441970768929155664),(1974,9024618898758332),(1975,25550470809),(1976,2365585027127288547852),(1977,9024618900871373),(1978,17557085576871),(1979,11548799724179985),(1982,1182883607762180018735),(1983,11839114384521),(1984,14867606349960),(1985,4511425704498656907),(1987,10492441507945515),(1988,15146924716692),(1989,13238136266076215),(1990,83614),(1991,10523153062433796),(1992,3897772729321204872),(1993,17418838702235),(1994,8918925657080994),(1995,2365440632115133700644),(1996,17552106155673),(1997,13449243309407287),(1998,13238136269221943),(1999,3500504125148566660),(2000,6836922119430788),(2002,33887212244),(2003,3898336713567707784),(2004,2310247732943550005),(2005,8318658069502604),(2007,4169151857939541654),(2008,28628559496),(2009,25543128217),(2010,26267918594622),(2011,6836922120737924),(2014,984109663875323186975876),(2015,11839786261130),(2018,612804715951486085588665498),(2019,17626476149947),(2022,17557083483807),(2024,33201667738),(2026,1966246616825076228),(2027,99871),(2031,11759152459979334),(2033,28507736741),(2034,2356471999337510821526),(2035,4566241923537394316),(2036,13238136257932841),(2038,7296518382494340),(2039,62212745),(2040,62771909),(2042,8881057728362565),(2043,33191962760),(2045,34291150511),(2046,16383207118025),(2047,16383071589009),(2048,17556546616507),(2050,17351061129396),(2052,33887211188),(2054,16313948932740),(2056,11441799867419140),(2058,6633810031202572845),(2059,4367909821669803170),(2060,13238137075853400),(2061,15692245060237),(2062,13449243306260015),(2064,16866929109171),(2065,17626204326588),(2066,6886012573490379823),(2068,2309719968301751881),(2069,28367743155),(2072,4619545076598636597),(2073,24204364429),(2075,16868808157349),(2076,31856872077),(2077,8918927666145445),(2078,7332601490144943),(2079,8213862748890262),(2080,605636407631978352910398),(2081,4476745499578927),(2082,25144671897),(2084,8213243466697366),(2085,150285),(2086,2365586085274642849845),(2087,17556546639550),(2088,4512205824618004),(2089,34139075191),(2090,8914728121099418),(2092,22967090191949),(2094,8811378326978195),(2097,9024618890623149),(2098,49888915),(2099,32945055924),(2100,16654588274309),(2101,2309826278006493737),(2102,15969947823752),(2103,8847524773337796),(2104,1182630912431857104431),(2108,6837815875281540),(2110,6838846670840452),(2111,15147331820165),(2113,16314218419850),(2114,4530250033173981346),(2115,16454885153966),(2116,15147331832453),(2117,15146913442949),(2118,6886012574018337839),(2119,12393710260367437),(2120,12393708110520397),(2123,31856875685),(2126,16317982808109),(2127,16455824414765),(2128,4566455164511287461),(2130,9024756740372668),(2132,5372024636390266407),(2133,17416687291012),(2135,11836017906220),(2137,31863166629),(2140,14657823253125),(2142,12393711870980176),(2144,6836921583340676),(2145,12393708111568457),(2147,17349448419532),(2151,121515),(2153,11440145759998980),(2159,131807),(2160,17350253717708),(2161,32930613892),(2162,32123735686),(2163,10351839440555529),(2164,17556546614959),(2166,114320),(2167,16310720350869),(2172,27295046827),(2175,33885100173),(2177,20438913668),(2178,2365587074143080468541),(2179,33885114060),(2180,31856872068),(2181,25010198699),(2183,10492579215333419),(2184,17626476174523),(2185,8954181034798260),(2186,31863167139),(2187,16655125145237),(2188,61186697),(2189,64309909),(2190,59853461),(2191,4620602260527876796),(2192,4619544387520626741),(2193,11978433172617),(2194,4476742682307092),(2195,14389803572881),(2196,119459),(2199,32930613901),(2201,4566454682265155757),(2202,17557338549935),(2205,17626477223095),(2206,17557083483823),(2208,13238136269234729),(2209,2364612251259747990581),(2210,2310107476889466935),(2212,34288006839),(2213,8670639898833543),(2214,8918854247750298),(2215,17557083487415),(2218,4439966383031816342),(2219,9024756742478037),(2220,13238136266074677),(2221,9024617015506605),(2224,53516319),(2227,24473271839),(2228,10278585284708868),(2230,8318657934729868),(2231,17557355065007),(2234,64309892),(2235,9021723539210290),(2239,16861284100275),(2240,31320001156),(2241,31320001161),(2243,30646553225),(2244,31455796395),(2245,28507685469),(2246,33885115084),(2247,3897666902407590536),(2248,14595554095751),(2249,9714466960714244),(2253,2365441265849369393197),(2255,22007445224501),(2256,34288004767),(2257,17411172293279),(2258,34426678943),(2261,8527630232802962),(2262,76425),(2263,25414421129),(2266,17548748608671),(2269,17626196965037),(2270,2355677533327646874770),(2271,19493347871),(2272,16861684124292),(2275,11406962991569417),(2277,47262345),(2279,16797136160921),(2280,54876301),(2281,62738054),(2284,45154860),(2285,8670639495393941),(2286,4259152724754768524),(2287,8989013605705907),(2288,4582214042942780049),(2292,17486870822545),(2293,67497655),(2294,117927),(2295,17418833472196),(2296,28491956820),(2297,9024618093459611),(2299,2365440632115133732909)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29249,get4 s29249 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29249 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa95e239095fa01498863c68dee13ca1f212147634868f190eade56291817e1ab84d22b2829e22a92d236c82ae26387c21d88c06322814613c83aa2828a222f5979a62984b23c5957d282c17e08689f11d8ce7259b95e22d446af0899f0105fc8aa7958aca4b482ae2cc8b2e1348a46263826e05f87c2051876239c8a8637a9f422bf960256186ad1f0cdb24868bc6441476309b8b322cb84d21d88c8a83c84f11abcc068e580aa1ab91e24e09bee6e883be66d46af1ab86ba191476305f8aca051826e22a8a4626382ae6158db22cc8b2e2c484d279587c2471926225e8efa8e784ea6268e3a28887621fa83f679e886f17b87891d8c2ae2638a4636c8a221fa8afe09b96021d890d2573417f09b88aa7958aca4b48db22c484d20ab8a462638bca13a8e9a05f819286f8afe2888a0a2f189ba49e95ad05fc4d22c48e9a22a9e562b292d236c8b322cb82ae291898e1f0a39e38ba1be21b8a2212187ea05f4e9b2b28e4632287c28e74bcb2cb8b2a2c482ae13c8e9a38c8bc93a6c4f222a8b2e2ca8b120ab8aca2828e2e2f2dfca3c64a0b39d8dde3c648ab7958aca2cc8b121348a4626388aa39289c68e7826e4398a0a1b4945213c4a0b3948ebe1a782ae6158db22cc8b2e2ca86da88ba1be3c68a223a5874e1fa80523908922282927e07095924d4936a838935d282c4ea3a694068df934522acc067958aca4b482ae36c8a462638a0a2f28bc628895be55589c63969552496823222a55578e5955556fd2d2434955722a9551496ca8255495fa08988a9282d5f228289c639684d22918aca0a795be36c910679592d20ab8b322cb87ea5788146390805262186da11b8a66093821a2f487ea0ab95ce5c58d5a40385ee33c95565e04e43060886a57e4a0b79582ae2cc8b2e134826e57c8a0a1fa8bd2014a3965738e4238f925a0c0815258a4e4309b82ae36c8b121348a462b2a39e39090e557cd5be36c91067958aca4b482ae291898e288821a05195db5e698a60f296cd56fcdb20ab84d22918aca26395be0a795da5548a21576cdb24418d760ab9e561faa39657395f1496c6da58084ea49655bf36c95da39682ae2cc8b2e1348a46263955228887ea56f826e26e805226f927956fc2ae2638a4636c910635d955228887ea1349e562919f0256f95f34e8803a4cf55e308c89f1576caca0ab8db22c484d229189c68e7826e4399552390cb322cb898e28887ea01489be21a95da11c8e4279e86d9576c86a08895f9573cb322cb81b241d55bf2cc8b2e29182d6049987e17b919d21bca4626382ae615886e36c8b322cb9f5e2888aa60a787ea0559eb956bcb2612195ae105a2923c655af2c984868ad960212a8415356d8aa6668d5a641559763999fa0f29a85134caca0aba115097d79a5d598b6606823a2d98566134825d563d88651455775b9973955bcf165e6555f446956d54ccac68e7545b51c894e518480b03d8809514c1d25fc47877f6802e25c87854c8e2fe767854531dcaca31d52d32919e12844a1c68e74ec774684151c9cec61c952cf0e19ce51c9c7264e652770e19c8204b9add276cece2764a3728d8a3e53b524f722863670b4e1338499b93b1d4f253a8ec653d472753d94f251293fe1c99309491de4a49349e716d89e5104c4127d8521740d9f8d420d4ba5408c565434ff32c6854900dc3b20eb8b2a00d85491c9d0821c98ff27cd51f324f89664aa51eb1f596d5478d58e56595fe2f995f10fdd7d60fd43ff0118df647a91e20ff51eb074802d104c03610443cf0e483cd478c04659051d3329a081069c41a06951ab3c69d41463c2a606c8f8285c81be014902a186517f185a3c109ad9a206c827209a9f3d452c6de3c780a944cdde62568be67b150ab8f49d1141acc06292a091410c98e5734eff29e9d753a2d06a3a2a36936ecdba885453f3bf853d37fcede37f4c9f0118c9d2b6ceda2b64efb4108ef9428c1fe48d40330718031133c04618740cf13380cd273de56273504b011955d3dcc04642a4f33011a3553c2c04679d4eeb011982d174c04617446e701186e51b6c0461b646df01186dd3a3c8ce4b44e2b011a35d389c03e3cc4dff1be97dd37ccf0a5d0468b37f86890a3c28e84b4dd710c917d0e6cf960e64d93282957531bc88a31b4cc31a890491b8c1e65c446d71c99c251b3d46e1a794f61be94ee0519c1d011c0461b586e279594d653b8a2a53a86ce51b869e33086161b8d2361b886d653a81ca53b90b274d4cc351286ee23d93991c6ca2628d93051b5c0463648782795832a4d88aae28986ce4d496061b8936a3c286d64d59de6421908e4248fc241f90e24db8c0a14f98067c58ca24dd999e4d346d701186d64da86ce4d4869e1c682ae4d386ee330936d364c6e201186d60728501330c8f64cf4ac38579a312afcaae1efcbde25699ed127c3d6127471b292811e7c846e301186d613c449f1bc8caa80e91423f5849d191c32a4d045cb0ca935116cc3324bd458b1309f6505eda2a10f9b45) (ReplayFast.packedGroup 6 0x439c02e46f477700b8775434c02e583507700b9075429c02e429503700b9889400c02e611477300b87713e6c02e6874f1700b96bd3bec02e61b49bf00b89bd3a6c02e4674e9700b9fd939ec02e7db421300b8211399c02e7de4e1f00b8e1d0b0c02e0b04c3300b8c3137bc02e7e24db700b9e79369c02e8424d5f00ba0f932fc02e32f4d2f00b9f29335c02e40d485700b88552d2c02e2d2405300b8051311c1ce510417b8fb9f2e1098179282ca0a7089a2a10d9b45274d49253a94fa54094c62aba0a67be483720d89d210e84426794c23089978d2f2cb0e6614ba356494fa2f99495286cea233542830a0828a027a3dd27eca1a27e9f4d2ccdb2612140cb00b8a1228180ca79e951e0144b2f3c79d792c8d4c624a94ad2bfdbb61089a992b0da866e884227154313339831255e4a6b1199dad296db3e10d9a21282ca0a1079de9282db7610a99f9274db8a10d9a6d24bdb426ea843267d490f5dd977a2a94907020968121bcab628c91b91a6d182470869a241886e24349131c397d1243c6be0d5835a473919245e832a459979e4798cb63e0918921bd1c22419192456832a82291651a6c69a477473b0ab86111a6df1a21b83560d6890647391e646482fa37a878a1a6869e1cc873a4628cb645e490746091d621b91e623ec6fa1fb486f7c6886e18643d70f586a670848ab0f198f921bcdae0d4835a1d382be184482f4ca83051fbced61a89c1d1facdb66c09ab11f9cb1284347af1eb8f063c095f51ebd4265088a321eb87e64e08be21fa94323658dc643f8fc25ca81ca4f847eb0a981ca303861a0db874e4cc8dae0bc8612073a3791f9c3324bb47af4d2a37e0708f0657d46b3070936a4d5936264493591abca76837469317ea22e34b8e75191c4366cd402f7eb916a00b91c9190c70e7da402f00b83360739151078ca2e07845df1fd9981121c4865a68305134c6a23529a59101ca325d6439b3659e990c1c4d24b9959a0e6830610193b61bf89d1101c39a0c18f8210144d3595839a1ba83067b7840707286b10e6d3ce0e686464f4830624f81ce4f1439b0cc84d24f6839a4f784064ec92e60ca934230393ba4f58a3217793b68d080c632893ca4f492024de45df1a8a3b2142877a407902e40090962b48a5a2958641140c5de1de44d30e693de10193b24b9830645d91728ec832a4d08c0e4ee9f524f2919e1d393b67ad93d5101d2e6191830645d91728ec861609a93d64ed93be36684064f69e564f28aae2b044078ec8ab62b0439b1918e7e23e830735793cd0a6d4fe1af9425093d4ea31794a9034e3360349bae10b9b45034c41e10e9c5d031cdae0ab869205f9e562b2898e291921a36b82ae03498be0a687361d3824e0e6830603189c10e6c14a093c29a0348a4637784d2263921a2b9962a09381520bb429f0a794aa24b94c10a7c93e25394a1093c2ae09b85ee093429b36b8ae6034a2960ab98be6079f3205f8dde1348aca263a29e0a68da679e9fca778429b377a29e36b8ae603482ae62f9f322b2898e0a6960e5ab97a21348dae2b980d28a59f320ab98be0a68a468608ded0a6cdde8a7817e7958aca2b98cda0e69e5636b8ae60ab8a46263985107ad45e1a89415034c29a034898e291921a14084d22638a4648687e62438dde05f8aca7cc891a241891249ba182052a27a07a89c62c8829e3588e462ae8b4a1018c45140de028d040d305f898e291921a03487ed0a6cdde2b28dae4419f322638a46486817e23281f60a686ae3088e6634d87ae1a78eae1ba852a14087ea4db92264cf47eb42c832a56040c70319f011abccda1f586ad1ebcaca39c963680b46af29181f62d2963635886da5dc91f9140d4ea36b82ae140869339e874e7c645037cc85021d38881140c8824678d8913bcf8222044131d38f19097caca89941df4708336453417f13482ae2918aca263817e7d78ae62a18a8a077825e1b484121148f1a8ad441321b8691097cb3213c958e14041df2638a460ab817e7d78a862c98aca86f825e0778e6e11c87ad077c25e2638a460ab817e7d7a1be07787f22cc8b2a7958aca2678e5a104a22e26e98824b4979a818807a2dc879a75b8f9a0dd841a471923214044132638a460ab9f5e6138aea5d592d25e68572160425f2638a460ab817e7d7a1be0778a862e88aca3818e7229a98b61fc85d60b1899e1b6841a11b844a11897225ff979a305806a2d98c6e62089ba09785f217b97c261a954254496ce0f0882e62941df2b9814505fcb2a795817e1ab81de10443f766d83be6fb41df13b81de05f84d20ab8a4626398860fd872e13f43f737a8db22cb83f61fa8a2254e84fd13bc17e14041df05f8b2e22a84ee58184d21b68dea62181dd22ac6ae795817e2ca86d2104c41215346af05f82ae36c86ae2638a46615a1da3a546af05f86ae1d196051f0ccf633c9b9a6f983be66b476350986a251c46af05f84fd0eacf82153417f22a9e562b292d22cc8b2e291898e134817e271829e1ab83aa3918762)) (q (ReplayFast.packedGroup 6 0x73d91762e39541066cf1a00f925e06694f607384ee33794d224f8222750419b0e384ee3c6803e49781fe0d3887206682ba0ac81ce26f8cde6a5821e73d86c21aa80063d69d9a111846a7189aae755421f1a786e61b7847e115800618a9d5671889126b68f59066c4ee497833a2ad819a41b908677984a206f81b20738cde173872655f948a750821e41d472725d923255e9d41128c4ee06690860cc8ab677992fa25d81ce33789ce4c0419b3f0819a073969e4fd433b13b925e4ff819a1c391423f5833a1c994221af89110ced3fe13b81fe0c282c607384a233794c20ce821608682223e19a966709d423d3805a02b893603f472701193fe1c3925e42aa3d273d86aa51b87321c94b070739301273c93e75045cf2b69486668826a0948d4e507438f13b803e53c950e0e38ac653881ce2b694cd0e3c1ca0e381920638cf90e3cf1a00f925e54384ee5028caa53ca3d26a5838e1b99cf6110842a7559212718438f543940a1c3846a8b693a6533893e426950500fcf1a00f8b06118911d00fcf1a2b38bca3c6803e0e38b8e3128ace0118e3a13b937a02a86a651f85ce39b8cee51795022ab946a27385b1540d1f651d4cef25d95027ac45cf34d85ce35c947651a8d962ab8cee51799a216c438f0118ace39c8e6a085838d4dec03e2b38f1a4de804638e8b0647880a92c1c0462c1537b3c6937a1188f1a2b38bc94ded11e4de80a9447cc8a06493da7848b0d38ecdea0be878a1688e6d2c1cc8a06493da39a838f2a68ace38e8d72239a3ba3dd403f0728ace3c681fe21c838e32281922ae84564ef8e6a13b8cde4f6a1f23788b0e379a3ba1c884163dd803e2678d72051854e58b9a9673d9ca26bf800608e80661578b050e3cace3c68c420e397920738cde13b814658b98b90e3d11e011838d560d57e5308936523557f256893e521557b24f94bd329d4f632994c1557cb8e7ac452f14b82b61d64def2c9886637b46af2b392167ac9e221aba141287ca1e53d55570cc92f9554c3324ff51bb2baa0ba0d3805226f91b9540ca9a29d809246ec0a223651b3014917f16d858e77c51371b086a651e4d9f68d99ce15b9a99274c42265147ef8b093591c4c69e1ae93d913bc4ee51c950231392b61c487ee0118f1a274913653f49d35408c4e53a92b61c487ee13b947253e8f1a0cc930e601913e41f8a323b8832a4da89d234d9589274c0463bf917d13bcc4e4ad94ea473832a4da84ee536910621d44ef31384ee53a832a4da95024ad87121fb8ee247383324c3a08a073940209a89d113bc4ee53a47131c3871250081ca4da47ef53a83324c394ea50994fa540832a4da8d9e3e087ee51c4d9f31394ea0ca936a53e94265408ee24ad91ce51381ca5008d9e44f907e46c94da3a691061d6441b10691b9467c41a46751831069181553c41a7864bcb1068bc92ccc41a2cc4e8b1068e89550c41a79f4307106a065097c25e0c1402f00b830554ec41a557516b45a830536ec41a36e4ff71068ff531acc6a0c14a631068a61273c41a273551f1069f7d544c41a59e54c710697f53f8c41a3f853df5dc83054f6e0c60c14adf1068add00cc41a00c511f106911d471c41a47153d7106954d0e3c41a0e34f671068f652aecaba0c14e271068e254f4c41a885518710691850a3c41a0a348971068895178c41a17845c310685c14f3c41a8e0400b1068009327c41a3274cfb1068cf94f2c41a8e8511b10691194f1dfce0c153bf8dd83054eec41a76353b7106a0354ece3460c14c3f1068c3d310c41a310537b1069e854d2c41a87750f310690f14d0c41a88a532b1069e394c9c41a66152e710695e549ec41a6c9525b1069825486c41a84b44fb10684f9485c41a76b4043010830547ec41a76251e775f830531ecc7a0c1447f11f8305120c4820c1446b11a83050dec37a0c1447311c8305118c4620c1447b11e83051b4c6d20c14467119830511bc46e0c141970658305117c45e0c144571158305111c4460c144531148305113c44e0c143fb0fe8305112c44a0c151e31069d71061c1860c1438310683810dfc41a0df44eb13a8305326c41a32641ab10681a9103c41a1034c873218305320cc820c14c931068c911b9c41a1b946db10686d90fbc3ee0c1418b0628305472d3260c14c8b3228305064c1920c151bb7df808e5568ac604f51371aa80a9362c74a44d44f33a495024da8f1e31392b607284f247394ea362942653e91ba5138c4e4ad826a5248d9a79594da2ab959267b893225194c62ae94ad46ecd8a1859425362d4ea377855646e8d8a46fdf9a1d382a63e081ca83281ce5e1854e6dc51bb1558ebe5138c4e4ad81ca303940257294721d8850a140939d3a4ce7e3c64d9f3678e9207394c5467c2267bf518f16d85ba2725183225963d2f2ddae84ba0662f2517b0638d5d003de1600351770e19cf131dcc3a2d2402f00b8c7545cc02e61f516b00b9e25076c02e076515b00b9215454c02e664426b00b8269441c02e4634eb300b8eb1) (ReplayFast.packedGroup 6 0x3dd8996266987633996ba2c7989e15285f21ff97b20f1959d0a3ca6211f8996266854e35e8ce642b8432067425b039898e266828e24082590a3c996263a06d096ca8e29b898e0588f76039822a2398a962a4899626683da3188f9615284461ad422b4868469039c04616d858e16e83da11a822a039819d08acb8e11a9eb20088a962a490b622584aa1a340e72e39eb20158a9626381623dd8a920d183d21a58482608822a5bb98025cd828e1df948a4e5813608e80e603d8259120c98e10a96fe5b4971a5ba89a616a43db29b8a9626381623dd8a922a388e639d8c62111819e1a584821d7883a0f698426048636518475f26398366038b1e16ac63651a448326381623dd94e27fa947a08a8636602416305892162639fc62e6834e2a38a6e2648a6a111a3ba27884fe12e84ca27f8a0216a416321085b621085ba058848227f89ea0d28466213822606945ab2f58ad5058c8da7f781610f6c98e20e8e1608a94a5058c84212080463188a9229b8e761fc898e1d794a6538883a5c2983661d98ae16a86aa01b8b6a1e6823240e84464ab9d9a13f819e058848a0f6483b20e888a61e8e16608483b5bb8e165c6475f12088420118c621fc8b1e1d791862a48a6e210804639d848208a8b1e1fc8c621d78e1652d85aa222883a61c93a653f8be2541475f61e971a01b875e2228dd6111819d318ca9229b8e76318822a2c791ba1109719318c98e52994e231886c260d51bb08a8b1e11091875b489a65bf50af5b4971a15b96e9339d74a62b856e6034843263899a2408842236ca6e2a589ea27f88462a48a8e7a2878233984c242b484302189fe27aa30621082320d3899a58186e213f448312088da25d9e61236ca8e29b88da11a88e5236c34e263899a45a9186235d89216da321120ca8e27f8a6e27a88d6236884621092e612051872a48a8e29b92361e0897606c81be46e50f71878fff74386d904ed2364619e8a04e951d3cacffe6cb84363ca4fff2fb842a3ca4ff325389664a94f2b2fb9a1210799e1296d7965e68aa5234dc1a296842a10799f1164c59288b43130c49dfa531a13a38c8f290c4ce4e2348c99053cc424f4814e47e8311238ccfe33d88e13bdc8021fe9a613b7d9ae659842e650481320491f2250c9425304ed7266823e790481347c92b110ec8123b5842e10e9b313b5dc3e1079b893a1da6e10a9c3d32cce3253149af2e3809a7ac46471919a1a1109c49191c42e10a9a790e0cef60e0842a19148e36a29cea10d9ba5191c41e67a43831919a190dfc37e0e080263fc45833b89241062c5820628619127ca262ab968a13d908a2f6907226b438f43690ea41890965d38a52779418b06292960cd9421062d4260e382be1a6847e32c94323b78f8250486fa3768d5e0728ffe0c693e22a781ce32a849e5078cde0629c2a72d941a08890f632288e132cc2ea46f92ee0cc94210e3c74e1cc874632c94165088ed650c941237693e213b8caa0e38e865078cde24f91a93a1d40e508438f3a1941e25c838d3a1ce8650689760e34cb31d394321cc941237687464f886ea5088ed6503941e32ca11a450914641990965eb8a52861540f0cd81ce4a54ed73af8ee242a94313b2ca2e5fb4def2c58ded244cdde46f473f3b28911101ced2101439b3b583990ffc73e0ff4ecf3b3970117ac11e17a4edb3b6969d369c69a369407b01ea2d131dc35631d522f0d68d262d24f9b2b88f99127cede1274e272668e25434d62e13b46d73b386d5408cdde4344fdb29d96850a1c2861744e130f099250c1de120c1921a2374e0f18886261cb8f71382ce0a3838e126714e0f3838e1666f470b1c2922e503470b1c2870e4dd4b0b4a8928a4ae92c24af8a3a2fa9021145c6261488621144cc8a23740137668fda14485160048b0a0f9557b36d8695550d67259d8aa5540c2fa1b64c772ec8c75534c6ba1a99411106c41a069483f02b883d50acf827b7861d0fcc3f20b686254fdccd6888537b0cd9399497c47e3968e521fa52136d19abe15f9c650eac046482a0ca0ea854945dc5f6349859a482831900dc5f200d511f760936d42ac2ea14a506f11f804641ba2ed19ed0aa447856a7009a36655867a6f2511f7199a9a6fe867a67150ab728856a757506f5e5856a6304fd7606979a15a98c533bcdae18447eb1fa9b5a33b9ca53e1e24e2614f677459b7e15f9ae138ee08a5f949cf2739b926d3856e6a949cf2739c8e1599ae9353db966bb85667244cfb6e59d4615f9aed33bc57e6b449cf15a857e6b147af0c9935d1c9d4fa3af803a13c448f12396a11a2c68a6cd843e686468b109843267a43270ca94ee53a83268df92b1173c32a51b426f09b8051128c046186447f011942211f804650a447f01183361eb92950e3c3364a542bb0ae833b0729bd50aec33a0de834e06f82b90cec46a0649e1208888dd0aec1b246c42b388e82e1087c68a3d9419b53c86aa51b403f13b803e07381ca58b403f066838e13b8f1a00f925e13a86e631686c2))) (q (q (ReplayFast.packedGroup 6 0x15acd563a1844210b9a150a4d56a51340b30118626186860217b85fe0a480b26f5872e1b640b313b8146011862618682ae053847e11c846e112846213a8fd61fa82d60b682560c989fe02c81ce33790d219e9bb102cc14e11fa09a3f59522302856a237a07e02c429317b86020ab814e0118ae60ba90aa1cd874a3aa86da1b7847211880c627382da5568292095891a07e49cf053847e27387ea2bb94ea2c78d022734c3f67e8202645483f0ef883d29fc14e11f86b66478a7e15983c26bc4a7f64785666ad83ca63a42cf0b3960515ac14e11f86b649c856a64746f729ea3e5177c5de65f9cfe1ff9d05177c5de65e880274045df1fe85dd167c59e26246cf15e857e6da461f1058ce282745930c99365161d93a10c98d5133da6e69a8cea69c43033a7a2a9053c14e3c742cf7b786dd053c2ce0538e3611f9ff60c044bf51b86f24ff414f05384fd0b3c14e12f83d1053cf1a2f5814e0118912186414f1e0814e1b483264d4936611f869e4db87260cd92860b384ea16495224d18d4a1bc922512fc33605386d21b3415b05692f1126c0465f6861d0b3c47e0c985864d3414f1b69e6205389ea2818a0227f8a7e095414f0538e3601182ce12c892d0b3c14e38d8e5686f821d053de6239280463af814e0c99bd60728ce61e0936613c8f1a2719ea677da1d24d893563288aae44c414f01190f6133814e39482ce01185c255d82d618684be3e0849a54844cf0859e6112fc04612f83f1104c1c24d5435f1b6864a2fb414f3928e5205386f60d78c3d053c21611f836233986da11f83621338e520d78e4a11f836210486da395864e0539521339c1ca54844cf19284ce7b7952130fc47e1b68bee192864e104d9da15a841112fc4be38d804624b4bef5819ede48d4b1f2c78bee72685666bd4bef15f856a6b24b1f6ea9aaa15b9b51133cffe133492f3c6a27a18649071a88f91161c5d60c0c556186415b0cc944904fc30204f8aa6056817909dc3263c1936509bc27609b441324b8b1e108843e71642cf0b380463c68f1e0ba85861b4841278f8bed161c0463c686da104a29218644131049e0d13dca0208742cf01184120b38f1a0ba861a13f9e0e89e42cf01186263c7a1be3c68ce61048ebe16182ce0b680460ba869a2f68bfa7838c06186a07e38780c68d0899a24184f5161c0463c682ea3c78ce630f84123af869a2f689c62fe8c061868bba6688e1e1618a8e13d9e0e7ff4cef0c98b09339cc3e6628f19318d46e53d94ee5238dda5b84c3f3928f1d2c2cb0a4db4c0b4d9894e4d6490706e87d625c869a24181c601444f70c993664d187ae4da84f64d84bef3aea29e8ef4b0b11f93764d9960a4d845930118f1a3c780c62c283262449361104c0461868b7a2f58b7e3c78e568e780463c682ea10482ae8a78c0629285922fb8cee4579f012fbc0462c69df60ea9605164c0463c682ea8a7a3d62c682922fb852e16486d27fd9bd52fbdeea872441312884121cd8f19104cbd612884120ab8bee3af86de3958e363018f1a1d284fe0478a4a11f80460b8a322094955a5718c0a24883264d9936260f936d302d32e49b81f92fbcbd62df8b7a291a3de3c74bd701186252d7cc0a2d781c253e4b5f30281c25258be64e8437f17c837d1a2caa6296857e5d445ab1a285a92c7da261099a8d1bdc6f61b986da37a81a63c69ee51bdc6da581950230380461bd4b0b8f894d52bfe2360b8415705595652b5cd6a358817e2d2428706d94ed087c64e1968666087404b4f68c8a2c3402b0d6802a012828520ecf2a2fb475f20e875d29bcafe7194a6b28a8fad013c33601349e302197f9265c6ba06249933488da6240c17e36148db37a8c3d22ace2e38048976a199fa0f09a0510ddb9610d9a75222c3c66c1478b82a84aa1e248432109bbe0ef9941210c3ca0f0991920ec83a6f783be660483b0f28e111d7c75e6de48174de92891d7db0e0f19901013d2be01392c11abc0921ab473b3658aae3b48dc11addba26c883c6645468b36784327569c9e15b9af916adc026af856e719452f186873a189449b14b849a1a2843222a9b050f4c3d24b0455b6ec9c621089a9514bdb1a6e683c6643449b67a99d20f19229123c22e0694483120848e5cc85725d9448f157855a5c94483600976a15997350f6c6aa4a7404f0ca92364a184820f6929a599913e41f87060a9914e2ad8dd2381825a39f848e4ab827a29182e24ae8b0a0468a327ce8b5e4948d3601392a624898f2205892a29c8a7a4aa9f6681e852e076448f4a687063b0448318583db0f681890f4d2b20f483324a043d34ac847e0f492be0f6c86e4ae43d34ac83d20ca92860a998660f49b4a1b443d30f4929d0e6da0e0e643d311f88fa4ae428f0c99285096cee24ac40e7126898e0588f76039822a096847e11885c66b08e2a29893ba2c5828e0f483da10c84fa06743db11f8a962a48a8e265899a27f8a022818a6e27a96fe42b95425c18f32192854a17c819e5bd848e5b743d32638162) (ReplayFast.packedGroup 6 0x1648a3211f869e13a88fa4da93464cf93761bc88f6031934d04ec0a649f847e0c9859228c808e05386de4dc886e3519376232934e7ce911640c84ea4d186fe8cf412349f847e0c98592053878204886de4dc886e4dd88ca12841230c980a611f927e1648a324d886d24d48d4a1a781224d386ee69641230118326029847e49f859228c93621b493520e693760ba8d4a2ab814e362a27632881221eb813a1fb95ea4f7413b24a89d637041230c99362029859249f847e1b48a324d4839a4dd814e36b82ae0238aba4d6936a1ac894e29289726259e59029c0a6050813e05381221288142053813e029813a011934a1e083261b982521b688ca5488b0a4db817e7a784ee2f88ac104ec13a1b641231708179029c6da0118202192942a1b9812206a8046053814204f817a446840a0238326029847e1e087ee4d993624479df64d541231b986da080865e3968e6237a8046054921a048415302386e60298e5a0118916054a10607381d248686da080864a050813e053847e3d9921215683261259345080c6e61b68dea05380460808e624c9925d080c14204f814e11f85aa06ac14e050813e1718179050c2160234123053847e0508aa61a298c1029c08e085804602386da1b980a6083814e04f812205e8c7231f81aa080420f2b38dea1a695b602795ee43941ab02986e6053813e048817a55b86da37a808e011869a06a8ed60279451080c6e6053813e05e8e5a55b86da011869a08090fa23293f6335906e5698bc68ed8781080c13e0538cde434855906ac0a609486e6053813e048817a39686da02384a26f588ca38381ca54c8ced029c1221b9814e04f817a396836231c8c7e55b8ace1b68dea02080461a6847e497865e192868a456886222788a621a84ee33e80a656084a218982fe39941231b98ace05380462f2408f053847e1a7808e08081aa11c812258186de4a792ba8d2929a4ac86ee28c9a5a34d8d4a8ab92ad06ac08e06a420302383d106ac1221b6408f0239e62118408f023808204f814e30f81aa05e82021b9808e053847e396835e7b84203020813e053820227441ab020808e0538c3e04f847258181aa1b78e06083820a0808e8265199be04d8c1608d90be7668d520f84237020847205399be2d9813e6518c1618e8c6621c95de66c898620799c233a99b5083c472020814e30f813e6399a2a6a4820e69d82362d18f9e3cf863a21c961a25f423763995960ef868268141f70cd946d06ad60604ecf82128412305383d243e828d023c08e1b6846d023c12248d814e011813a06a96062fb8aea0a990fa3e0a08a0be86560f481f6023841a1b48d828898a462b18ce107dc656192808204f814e11f80467a282e219488be2918d4e360820e1b49946645842666f41ab04e9236020804606986d23608a4658182a675882e104ec46e05386e6069813a37a9ee622b97925814123053804611e93d681c86da1b981a637a9ee5020c08211b80820899e61020c122020814e11f804607d80863cb92068849e122c69a9a36786260b782360ea89ca1bd81a908dc082048814e673804607d9e1269992066a689a611f8d9e3cb8b1a48282de7d989ca5b041f70208122159814e673847e67e857e6a68d26482859a5c797220118bd67d9861a17c95225938895048c0468e54083020821a5814083086804607d808204841f708d81f608691762ba815e38a80461a6814e11f8ce677c92360b782a6186a34a3e083d21b7820a3978e3e3539f1283380ba48e82ce1808d1e36c831a300a2862d28a9e0149e5e307811a3e142cf2ba861228887460c58d9108dc1f608691762ba8e2a011869a053847e022823633992360b7861a8d28f823c583d2797820a8a18d4e180882220642370b589ba0a241f7053823611c82ce1bd8e2a086847e011a39618687ea07d96050b3ce2a086814e11f80468e5861a18987ea17b82cd0d8c13e0538a6d08dc21a79841f717b8fb504fc13e11241ab011832654f4143053847e6318a5a15f975504fc13e1b68c9e07d413f1b681f612b86da19a86660118c4204f93ce2e580221038b3635f8d863978cba54e413f31086da19a8666193865a011869a1b98e5e32e823604f814234e919e2c58b262cda0ce596900283f8aea28481aa764916226e961108dc66a193814e2b984f63ab413f1b686e63978c4219a8666196804608d962a833840e556814604f42371b6864e2ba870a08d413f053847e8908ce604f421f5f9878107dc1f61158046298804607d8456496865a19388ea1899fee14b41f707d814e5a984a107dc44a053847e1968fd61fa866a19980461b981f60a2898e2b2821e126878107dc6e61288d3205388ca196847e1fa825219a864e011869a0ab82da7b783621008d062d281f633b4363053864e11f84a27b795220d89b7e232870930ecc3a4564567053847e68d99fa15999cd339c14e11f98165e585665d44ce33648a212c7c05e4304aef6f58469273dd0a1da9cd9246e0960dd467b30b8c91)) (q (ReplayFast.packedGroup 6 0x7339c3a1079b85067c07e6f5804606781aa01f83820598ebe04a81ca2d7419f04a81de4b580460598f1a04a81de01f897606a838202a85ea04781ca28587de21287aa0ff819e131883a185912a07c8be254841f313c870251341df6f5807d06ac0d279c80d27a7807e0599bd62ed819f3c684c23ad417b005823e38985d1059c12a01f80460e1821628240d301f80d20599b4a0799605059c0460858485034c046034848602a807e2b38f1a3778e760599606089822e1e0843a1c995822928f7e7c689be16f9891059c33a79840c343280c1034c04601f8ace852814603440ab059818a02a807d059cf1a059861902ac0461ae80a905dc04602a416701f9bd63779ff504ade6201fc0463228486065819248d9606077807d041de562b58619040c19248d40fb2c48b2a24040e307d929d033d7161f08d59030ccd63ad407f13f80465ed858a3c6965d017d39a53b948e2fa8c61016c4c28324037715842a6a1401b01199fe10c9bb9003c0460039cea132807d003c00e0408815003c00e01780c200693ae01181020039e6265a86826f480ae0339a4a2ca807e12284ae1309c1672c8c1a04d83e23f19e0a0e985d61769c76163a0d28c0401b011805e65a800e0309a4a016810273783c66f484ba23aa3da13680367058b1272c9c761a19bfe0d18c1a04da23a12592ca0fa91fe6b580e20068fc5030c102019de62119405f00391a2011800e040983660e80c20119a4a003805e0409e621119c1604d9cd26f495623f39dca011a35a6b580660828165017c0466928046003810260d983a7988446705813601780c312ea3da030952d017c0460038102798844670580ba02181262089cc61fc9bd255892068d68fc673b86766b5400f0119b6a017800e03e996a02e812a041848504ac04660d983a3ea9cde0f0819d03ec0460f283be03e40cf0118bae2e980f902fcbde053400f003807f04084fd003c0466da848a003996a12e9bd28738fa63e3805e12b84864f281a9003c0460179b6a040a35a7989ad601c84fe12e84ae6f49c16003a2323e29dfe737405f0119b6a3288102734805e65a80ba02fa35a01f9e626b59cde4c780722d68ba677f8f9e41e8bf21fc87f6049808a73140bf0119b6a040983660ea35a01f9cde0f09bd20d484ba8f6952e0d98bd217f85f242e82120b7848604a80ce47aa31101fc0466daa35a6b580720409e6260d983a21e9cc62dc8106121807e76980be1fc9d8673b86ce8089045041c10212b84fd03edcde1a09bd1017c0466da817a01780467348ca2737931e2d69535017c04605e9cd26da86826f483be0178106705405f0ef805e00380fa3e282c60da855618941070119cd2040844e69282064a240fb124a1ce3ec8f5230680ae04180fa24e896205d41ab01192560cf9cde4499cc5067c1f26f4417b0409e6105bc7f21c84037163803505ac58e0df41532de922d053d4ea050c32a0cc84f24c34103011814e6da814212b8222734821a65a81fe0409cde6f583ca2c780ae6f484e24c7939d040c0460539b6a050821a65a8216692805a07f9b566f483be0548c061fc81023d18f4a7858f8e0da9d661558af640683a1054dda213e414f01181420859a4a0889cd2086996a23a84466f484fa02b8b162c9814e4859cc5053c046054805a07f87fa03f8f4a40fa38e4eb9cdd050c0460859a4a0889cd2121814213a81ca4859cc6237887e1fb41430118222734821a65a81421fc88023019cdd050c0460859a4a7058136121821a65a805a0889cd207f81420539cc6212887e0998b826f4815202b80fe3d28f5e6f5816d053c046086996a08584862e6815202882220d39cd20539fc605a87827d88e960a78b2253a416b06f81b239e90761ca415301182ca88e9ad5053c04608882160509a4a7058136121821a65a805a07f88721e8816a3d88f4e05382ba1e0414f011996a0b188d603f80ae7849bd218583ad050c0461219cd20509cc6154958252441430119a4a734878e21f88de520413f0118e8904ec61606241230118c2a30b8c2624381225499df9048c04660a40b30119b96736841e71140834858849011c0460518081029c8664584047128814e01190aa020827649f408f255895253a40830298462011862604f825204880a611c808e020814e11f82a6668813a13a8c061288f821b79e5e02c91768a185fe29f93a24ea88fa4e2413f02381222f581ca0b18aea029847207f808204f814e0118142717819e6519abe0fc84626f0883e6d1414302381222f584a202981fe020814e11b846205098f666899ce6ac8c0604d8cc66bc414302381223e086de02984720af80b2397846211b8aea07f808205380460b6814266f98b26a49bae04d8cc6752a07e3739245050c08e029847204882be3e086de02c81b2072814e01190aa02384ee04880461a6814e06f81ce088826e4348cde4919d4233f9d4d02cc14e1bd831a08880b104ec122053804642a84a1048c78202380a649f8326048813a1b49352) (ReplayFast.packedGroup 6 0x2529e564708dde4128c4a35c8a3a48d8d1272190ea2778d9a4168806512878e1d3840a09f8d5d0f8d5d22ac91f50f4c14e0a440bf0f5829202f803d0a4c38637780e218a852a0f88f0a0f4818a0f586a2195829213643e30f58dde14a80e256484190c2d1ce37783e21668c8a40d830a500441b0f4803e28e838619586a6126841a74b87167c5911242585c252a94ae8c59de5170c79207894d50f4cdde0f48bf50a4c50a0a440e303887427b783860f585c21ac944a00f94ea3669e5244390e243f8fee2f780e211c85060be8df64c285e64ff81e61a281ae43346b33e080e1170c0e21708c0e0f5803e07290fa07381420cc92ea0e39301170c5aa038c0e20f5803e51b81ca4fa81ce51994720e3cf062f7838e30d45ab0be87427d99235140ce061aa819a2569471134cc0e16b44131a58c062e882050f5d4ee00f83360e192ba072940607394ca53e869632b89325d791324368a52418974d0c2cdba0f5403f00f949107acc56003403f00f92a20cd948d00fd4963c0841200f81ca4fb403f0c2948e28c85aa0628f0200f949e46681b206f81ce1ac943a1bf83324be8c0e51781ea1349a5a5228d3609b89c50c2c30a52681ce14045ab16a81ce56045ab52383324be9e56185948a50e8aae366959267b403f00f9495164c6aa05e403f52383364a8948e0ca86d239f83864d5949206c8f1a164945e00f949a1aa868d164d19a44181ce5228ada521403f2ba8a3239f862a6019146425a11e5208ace00f802a16485aa1708a920728ec51b4d55652346b3521949252386b24218eda527909243881ae52586cf8d08ca21aed1da1a546b352381ae0e186ba1ac94991aecf82517968a522949628c83360cc92a24be81ca03193ee52795921c746b30c29496140d48e4d5955652385021ac943a527886e04e46b3140949e374948e28c8ab606b9251140d48e4668eee1ac948a29186ba50e833630392a251781ca1aa9eb61bb93ee062827a45c869614185011aed19a1d38e9a0cd92a11acc6b2303945d1acd48e28c8eee653912e42581ae85e43032a583011a5d5224e8939e1ae91464259142438913e41f939a28c83324b883364a286b24df86964ea8d7645b8caa56c853e4e4938e09a92324e09bea4e546bb1a593aa1ac937e5ca939d1acc6b24e646974e686964df86b30ca933e0729dcd1a5d5224e8939e4e686964b886b24e18d9a0cd928a303938a46593a6186939e4e6916e795826a4e58abe4e346b31a592e24e683368d2928a3c7869f18589111a5c3324e6469307f9e611a3cf1e05d468b1d49fa23ae42a30ab82a215246830ca94ed0b9c94e2569481093c24e478800d06bd58206b9491017d39a017875253d838638e868248d405f48d82a638e946e0e192b24709f6683297aa079805e53094f60b9944a15082724e68b4252394ee1a1d51a7f44543062854211f42e748d8a7a84594d62a8a29e18594ea328818a4e6881248094ed017ca7a84594d60b98386017944a185818a53b8a2a0e6405f1be8dda39f862a3ef913a401890606282722d0805d1a0d46e1be8dda39f94ea3a486821d1944a37f8fbe06686a244f818a41f9e565358a6a53b468313281e63299d1119dc34e0d5802919ad7a61d08c3a11843230c89e41011c04626846670118b55197c04627343730118371196c046234465701192cd120c046120465301187c915ac04615a464f0119545012c046012464b01187890e0c0460e0463f0118edd18ec04638245ef0118a0917ac04623845db0118f3910ec04610e45d30118fd9171c04655e45c3011882d16ac0464f6459b0119ed9164c046460458b011863d15fc0464f1456701191c9156c0462cc4553011869114bc04620d43d701183d5097c04609744fb011932100bc04600b44f70119275136c04671c44a30118efd126c04631a44970119f25124c0465b24487011969111fc046330447b011921d11cc0462c0446f0119ded118c0468da4457011931d112c04675a44270119ed5107c0465f5441b011a23d100c04638643ff0119b390fcc0465ad43e301195b90f4c04681143c3011976d0ebc0465bc43ab0119a450e8c04660c437f0119b650dac04639b43670119cad0d8c04668f435f011995d0d1c046702433f0119cc10cec04639d43170118e690c4c04639c42ff011996d0bac04669342df0119c790b6c0466db42cf01184850b2c0465f3428f0119c6d09dc04672a423701198ed084c04671a420f0119949082c0461a342070119ccd080c04665c41f701198d107cc04664841ab0118695067c0461a1418f0119c11060c04664d417b0119cd9059c046739410f0119bd9034c04673e407f0119cb900cdc4610a9a7500ac0d231f80aa01f812a0598e4638c81aa06788c2233818e060817a00c96ae212811e043802a014403301f80aa0348c7e0598e4638c819e05e812a23081aa3af833a00c8b5e077403307c89be00c95824b694f905ec016266817a0c441f347391d647081c22569355077c046)))) (q (q (q (ReplayFast.packedGroup 6 0x102c4060e5c6361639a2d0c2de621198292686846a69e839a13f412713f9e621198292686846a69e83aa013848a0c29e1269880620eaa1c66a08e160e28b4e2c69a1a7c38fc63f29dc219886c615e85626729a2e57085f21759a0202b839603c879a2678989021cfc67709e621198292686846a69e808602ea20604987f20f684062f09e126a09a6241182d667244073f286620ea8556096c25a1b143db0ea862a18d9a2e4a388866729a82163857a062439b0ea848a2bc830b18c84c2695425b38585ba6a042131ff803d082c46a23741631f5803d04ad0228b7404f04a92b201392b20ca928648d812a082818a3c6829a4b0812e36592b228c816237a825a3e0a08a4a692924b18cb681287124518fe64a9420b04b812a05892364ac829a4b08a32082929a0ca928682292921b58695082c16237a92b20828309058c12a4b092b24a786fa05892a62ac82110c2c32a4a1416304b812a058818a4b0929e37686fa09692b228c839a60192ae44f907e80c8d365ab803e3b38299058d29e04a92b205892ae28992c237686fa096812e0c386962f88299084c12e1018ff20a64163795923504ad60604a85aa4a7412b0a683864ac80be18a830a48d8a4a04b83da031a3424ab8ca210288123fc82120588b3a04a440b0a6968a42490e21ae43db48d830a0a692b20f6929a0a683864ac812e1869e564ab86962ab96d90f6c0be29282a6377862a2b988123fc9eca1f58ace2ce802a0588a227b08da23a78476128430b18a92be0f691490c0cc5a0c0429b4ad814313b91ce0a6838653a830a53e840a51c814200e8332442936a4c38dae02fa0ca513826a150440b53a830a104936a7b788750c2d4ea13b830a1d088810c2d4ea10287620cc930e0ca8309102d4ea47384ee104936a02f826a21d429b53a88760c9936a13b80be473826a0a683090aec2ba04b430b13c81750aec41a51c84124da840a0e191ce13b842653682ba5138d9a33494fe05383090aecdae1d381ca0ae836e2a882f614a861e126c02a3c7442753a923221d441b53a84124da84ee3038875104c32a53a440b53a84ee02f8881100c04615a86461fd8802161998d0ade23a009838a16382b679386210f8c53217143d71099d450f4c98e0588f750d9df3a04b4313047803d0c0c6c2003429379884450a3c84a00f428729c8a9a0c4421336b82be796412f04b94ca53b83360ca92ba073936d00bc0c605f8f1a00b412f1a0812d06dc932814412f0a4812e4db88ee4318ca253b80be47583360cca3424ae931209a861904bd36e0a394fa06d830253b829250191d642c828625d94b2160950a0d994761bc83324c499a209a869e094812e4839a0a13d82120b7cea20b741b70c094ee23b829250183d2542858252c897606d43d30a48f1e0f497ca11843d354194761aa91490a3d4ee4db88ee0a491d653e838624f83ce0a395063c7817a75086aa1f9866a51d43cf0e18cde46a428f53b893e0c083ce06d85ae47599a209a869e04b920e682828d0f3c4d253b43671d082fa377893e2ba88ee21c840258a94de5a29086418a0b10c0d4ee0a4940600f80be24c8a2e54281461c383025eb8a5e2948fdd0c0d0624199086450a186295a119082c2fa1cc8522082429353b832a4db833607292b909fc862038dffa00f40bf02f80e218a803e0e183d63c7827e1aa819a455942e53f82928d294550a4cbde256833659f92be2aa8aae0cc94e23be931509fc68e02fc386038862a00f83d609f94ea2f783ce0d9944a8d08ca202f930a1a792b2258924a43a905a0a484be4ff8ffa530890a3019d050a4c1e65309eee1a540bf0a4827e00f83d602f83ce0d9944a8d082be0b18a4e2b983020c643670d983e24ff436753a8bde28e83860d943cf0f5803e09f94ea2f78a3a0e1874e1d4944a4ff83677c5910e3ee90e230d94c207392b20f3869509fc0be0f5829209f874e1d4814200f83860f4908e41f83650f4c95a0cd968a4ab93fa073838e52f436700f8bde28e83867c593e60e394420cd81ce4a6427f02f83d60e180e200f827e1a9836625683d25a2908e424907e43886ce2f78a3a7c5840a0cd9299102c1ca4f9838e31143d30e183322568bde46d93060f4944659f83368c592ae45e8c8a7d9822229943d31a7a3e10d9c1420a4427f0f5829200f827e2f7814109fc2920e180e200f827e0d986f2050895a102968a42490e20f493e6433a3410f4c29205081e600f895a0f4440b02f93fa07983d30728982104427f03886ee0d940bf00f80e20e183d602f83d2102895a2b28dde09f86f2106853e3448ca2312a3424128619106c95a43783323728a4648d81ca4ba427f00f83860f580be0f4827e10283662b286ea1d3841a256877a0cc90264bc8a46372441b54591ed102c27e02f803e0f58a3a0e180e218a83e212f840a1d3a28a512440b038862a02f827e0f884be0d9cc060d943e3072805d09fc3d202f83d60e18dde038803e1a986a20629e5635c904a1598c4a0f894aa) (ReplayFast.packedGroup 6 0x9a811e0a042c70508c5e0b193fa34294bd0b1c142317968a422909241790e2223889280a803e21790d204791ae04f826a0a0d4d200642670e18aca2b38aaa1c68ad2422905e0cc95d231788922178b0508dc7820e1968a42490e2422905e2b38aaa0ca87ee317888e2248d1200f885e2f692664d740bf02f94f1083dfd204b40bf0cc832a0cd93164dc804e08394b608d940a02f8c0e073950e16094cd02fc23650294fe08394b62538ab20cd804e0ca93720cc9316477947a09980be5b1826a073811e292945606291568c794ce142817611f8cae0b742675438e2204b42370cd804e0ca81ca4dc420f0ca93720cd804e072832a4dc8336013820e07394cd083d40a53f820e00f838e04b420f53f893e5028336013832a4dc83324c58386477811e668923225d825212794e1080c75211884d62cb41f707f9605070ca4a00f418316381a905acb4a21583e1053c386050812e3c681c205d935a4d993764d78ab228c876a36591d103fc1420e181c230240af28c8a2a535406320a94c1017c9960064047212840200f40233ae8f19006c05e0eb801a018a19e00880462dd932a2fe802a3fd4063006823e0b3401b00680624ca8022006806230193ba0059e622bb8b8e039834e27e906a05d801e3c6874a188406300883ae011403b2e3834e1788aee7ac91522d08621006c02200e801a011822212b9b4900ec01a6f584aa2e0834e05d801f7928f1a76880c1006c00e05a801e008801a02b81f601881822e09e6207f9bd605d803a15a92221fe904e3d580fe0b18f1e3c69e0e667862100ec3866f59e622e0800e0d3814e3178c067928f1a04b9da225d80c200e87524d64183003816a006801e06083c61a541f70d884320d141f31a58126050418306384320ea416b79882220088266011401f07d823e0dc85da0608b8e04d828207c89ae7ac8236007a3a60bf8c1a6f5848a12d816a060820e16283ea3f28f36147995a0804283798823e060837217681f60b2820e0b6828226b82350a0c20234680220d78b6a2e3877e01b823a15b82822698872098a13e3de82fe3069e050b6c23e176995a0dc42cb08f85da0dc858e4864283008835e08081fe04d806e869879d08fc4ae6f54023798805e008814248582220b3800e14b8cfe33c848608f8bb215684b206e96f908fc2ea10f82d9008d2162e283c284e9e6286780220e9814208f87b200f93c204b8bde0e0423f79881422e283c284e8022263868e0e583a686792160b29dfa84f93428068a4205d8e4663c823e1e182ee0a0829e0fc880e8ed82f78f586190bbca422639e561e082f60bb87768f586210f0c68e86780222e287b67ac80290eecf0e05d40230e98b8a0ee8f761f187ba00888b60f08c2e10384a61a58c06194440b03d86950f0c03e0fc802a17688023fd8bfe0e043bb0ee83af0889e610b2c3ae0b284220f043bb10283ba05da19e126440b2e283ba1ea9eb1101ca922a18aa232c43db13087550eec3a62e2a13e47192627f1865a0fc83ba33d9e9e0e043bb05381750e9cb8a2338e8e5528a4232691c64d0839634b817686f95110e6c84e00f439739381750decace23683390c2cdde0ce429316e89e5096d562776988d04ccbea04b405f0859606085804e0cd805e13f41272f8812d02ece463c74047212804600f40870219e6248580ba08b82261db884a00f804604981321fe9d2a10b9c3611684aa1da9d0104cc0864859e6202e822608b884a00f80461db9d3210b9c3a11684aa1da85dd049c0864859e6202e822608b884a00f80461db863e11684aa1da998102ec08679892160a4408704c9e12119846a69e8446686829213f839a02e808663740bb0c2846604c9e120a484fe1329a7e1119a1a11a9a7a305825a6809a621df8b620e68fd27818d162eb8fc6782848a02e812602b80260e9854e1439a2d0c2c46604c9e120a484fe1329a7e1119a1a11a9a7a305825a6809a621df8b620e68fd27818d162eb8fc678284c2122819e02198de04980ae00983a617585490a4c2220869a6a21298de3bd803d04cc46611a9a7a04c9a0209681fe08884e269a9a7e33c829904cc4461199a1a0ea839615580ba13a81fe1118466686846a69e8c1610183de8549a7e695822269a81320a49a8634082990a4d5d613941330508d026a184e63a88616073876502ec18a0de84461199a1a11a9a7a0d3830a63782920ee84066a8813202e91b289143bb11984460f69a190a4c4660628446686846a69e83aa1028399096de6211983aa0a49a1a11a9a7a1049a5618c84263f286620969a2e0ee841a1b1837a3818e16504846e6a043bb68b83aa15583ba6a0857a67285f288e8b1a57043bb155888617c83b9096da7a68683aa6958632141825a0679412158855e6a0a236672425b0ea863615584263f28662096442788784e269f441b79884660ea8292686846a69e88866a08e161049a5618c86c64029d9a8878ea669f441312d84fd0c2c12679884660ea8292686846a69e830a)) (q (ReplayFast.packedGroup 6 0x51b820e50d85ca0428116149831306c8051048c122288420f51b83360d292f608380be51b834651a83120e1812e0ca8d9a35093528289a9e0a98252140835d083d46e16c836251b83860ca93520a98322518835e078908e41f820e1a5435f07082fe0b8432351b832a4d483120d1946a2ab823617583862b38212064832234d81ca0a6812e4fa8d9a370835e24f9f56519436351b834651a8a26175838609483324bd83620ca93520c88d3614e907244083650c8c21201184960c843630d1946a51b8aae51b838604b86960a6945a5b64347175946e0d1833261692f50d7c2ea013838e519434751b80be2ad831245583860cc832a4bd93520a98a4609e82e204b82fe1a58bea0738f2259f43130d1946e0e1829a0c4812e28c868e05d8f1a1de9a5a40b8d36425804684794610d2c33251b4347172946d0c8df6607287590c4c5d678a946e0cd81c90a6cc4e0a641ff04f817a27041df07f81dd0c2c1fe25f41ef07f81ed0c1c1fe5d8415f07f84fd013c15e013414f053804d0bfc3120134193064804d0bbc4ea01342eb25b804d088c2220134217085804d08cc2320134227089804d072c1ca01341bf06f804d071c1c601341cf073804d06cc1b2013410b042804d045c11601341bb06e804d086c21a01342e710c9fa90b7c99280240fb03ea0110b6cace19942d334888a90b2cb3e37b42c70028679012c00a01242bb00285110a0c00a15f426b08495f9099c00a479425f0028c91095c00a4ec424f00293bd08fc2121664237002913508bc00a326422b0028565087c00a3fd42130028c8907cc00a32041df1fc8981074c7f21f1403f214803d06dc84600f41af1ec803d06ac96a00f41a7207803d05ec7a200f416b1ea803d057c97600f414f25c803d052c82600f41431e9803d044c11200f411b046803d04fca4200f41231f7803d03fc7da00f40b319d8f99029c6c2006409b0fb81a9024c6b60fd83ca44840830028dea097802d019c612185854d011c00a2b38c8a0c2403b7f180a22e6a1560a49e1100dcae636a8a2100ce1be58a401f36d9dfa05a400b011823e0028032007802a1238439007c04608f800a00d8082024801e00f803a0198031024dc3a74c842e081408300c801e029822e260403300d801e00f800a08f804615a80320068646798803b1a58be60504037007800a08f80462f6803a03f834a00a848d007de62002823e011801e00d856a10e82260204037007800a08b823e08c801a07c8645007c00a08f80a6011803600e822e6f588324b582ce2e09eb202680260d3801e55387720ce8dde053403b15a834a10e4037011802a25d834a15a400b08f800a00a80e67f78036005803a79880922bb921605e409300e800a798897608f802a31f89e27ac403b7988c06050803e00d855608f800a00a9fde00688721a589ae4858be6021842a0e19c366509aba715840a0b48e46714403708f800a08a8029002c01e00280e64d091c62e38d2e0249fde08f80a601180b2028803600f90ee25e813d00dc00a02c9e6205080a22e380e600793424718d2e0249fde00690f208f838600d836a4caa0da00e8f1900dc6963919d86049803502cd55e0024093024a0720058add002c046057860e08f8c9602c8e32471801e052800a0488a962a28ade025932a212415f01180a608f815e05091c61a5812e7a78be20e0415f069897e0fc40b308f80460e185ee18380b1052de62050869600f90ee2f9814a0e040a70299bd504fc01a057813e10a993d057c20669a842a70e414b183876e07740ff011856a00c8c061918019029c1d279840771da875d011c0fe00f8046013896225794e9011c04603f80760504047248814a39081ae011927a029821612185ea0ae40a7248814a39080460de80fe007815e2e588de0298baa4ed853634e85a2192404706b8922052802a48586ae308804506bc0fe301414b052801e31f840637a80fe00f814225691e205d415f3dd8d72446414b05281b600680fe05781ae8a689ea2818a0227f825506dc0fe248822606b8ae20c895b5052c0fe05281b600a8fe207481ad06dc76e2a789224858ef103fc0fe6f5415f005899503fc0fe798815e48581b67f78c2106dc9220c1801648580e6212817b27e906a087415f03f84ae00a400b84e800a5f1411f0cd94a9007cace00780ff79881420a781ce03f812d01dc03e0b9894a52a403308c9e61007c3ae047815e0e18ace0078e4e05e84368598031007c11e0578aca2b38e0615a852e7f1801e496a30e4b985561a59e6235b81426f584b211584427479d3274e8be62f885b601d9ae5007caca2b3811e057852e7f1801a3c98442747801e212821274c401f0e1811e006844274f815e14b856a0d58b826f584aa007411f0479e6104fda5e6369a6a2128211047c2160e1811e06d813e0889a7504fcace393824e04f8f1906dd012047c1422b2811e08d90d5047c1420e18aca2b38aaa09981ca07382c652991a64fc94a232b8ada06d94ba00f813e) (ReplayFast.packedGroup 6 0x32827a0b840ab02680160f480aa22c889a2a982fa1e040ab06480aa026844606040ab11a8a65026c0aa037804e02640df03a8dea37d8f0e0a680de2e6834e21580aa03f817a37e8a9a30c891e7d2838602f846a0f5896625040eb37a8df63c383860a685ba1a5812e2f8816611a80b1037c0aa37a8df622d81a60a683860ee8f0e16e80b31a580be04b8be288240ab02a8b9a2838dea37d81461a5829a2f9858e3c3869621c855666d9c9603c80ea03d81926a180063d88f6e8c9a23a6bc40ab2e680a20748a7602a83064819ed102ac232026c19211a8b51021cf623d69daa7668afa0dd406311e805705f8056493402b0d68356107802e11e802a015c63218b9c0100ac35a0d5841e00b924e11e4023008815e00940230848022011826a0a182ba784802a12c8b5224b40470028345009c00a0bb802500ce1f22a08a8e19c81fa11c8e7a02640271a6802203782120c882c62e4886608d9e1202a80266778106189402787c922e0184023009800a11180561a5834a34d89220a6802204b80323af8e2e8a0910e4389862328892e057403308f8de20d28026084800a00c89ba0114023015834a00980222b38212002804e064816e239804a0bba1f2018c4923c687361864057062834a00980222b3800a12080560ba838611282ee38b8f1a189861a86f80c603e815683396fa8a48415015c34a00889220a6818a1a58d360e1844a3c6812e186a28244390e26188ca2667815d011c44e2c340370708a4607440272b3821200a80260b18172002838a78484663074027009802a2b382128979e1223988620778221009c02a2b3802604f817a07fa2368f740270098036010c0463c640370a68386013802a248800a381887234d803601580a21a59246057812e8a08be2122910e02190e26188d1230482e631b9c3500de1c600a402700a821208fa0760c540232b382120d28022009824e15481fe099834a0098d2600cc2120a1800a36183fe1138c1d009c02200981c2428804d009c34a38b802206a800a00d80aa01088a2009803286f88be8158f968f58d260fb866e3c68d861f98eb9010c34a17d82122b380422398a822a3803602a834a00881aa013800a0188a163c6809a8bf812287c409b2a78a822a383ee19b9cd680040633498a228f585460fb815d010c34a0088d2605e82f100dc0220d28ace084804200d88e605e9d9500dc042018834a2e580223498ace1a6889a219886a2d280fe3c69d9600da11227082c216940632b382122a383d223940430d28e2e008800a228802600c9d95009c196061869a2a58a8a092963245aa3d604240230d28ace08480222a7824a76e867e02a81728714023040834a2b3821200280222a48dea3798dde0b485528bf9dba091818a00982da06483860a681de61580b20548b9604b8bde1959af215c9ba1009c02237a834a76e80268bf8de61a68b920748ad6189402308f802222680320d28b92810402308f81020d28d262488ace1a680222638d6a270904286f85fa169962a02090a62168061008c23e040834a3498ace084800a010828a17e85a6090809a16782a28f588e602a8a8e2a0886219b9cd60084043062829a08f834a349800a86f812e83399de7658bde05480aa010812a0bd82dd04ad7460e885725df41030d28d262488ace1a689ea27b810238b83623618a460d9824a32e82ca8a6885a2d2806304b8d360e1869a0a68f1a2f78dbe43f9062018836a332812a8bf436b0a687d223c923e32b95510d9c34a04b810234d83862489dba58c829a3c68bde8a48dbe328992d0d8c34a0408e2e27d89ee27a8d260028b122c58b9602a80420b7824a19f9db90b7cace002a29a3c681de0bb8ec6336866e3ad41033498ace084800a09384fa04083fe2e582da11380a9040c23e084800a36182de26d81020b6434b08480463c683150bccb92361426776580a9026c266026872e169411b04682f10d1c44e11980290cecc0e00b432b01686e10bcc11201442d73e0802d0b1ca722a68339095c25600b42532e382c611742370c88a9a08f420f6f18bba2ec8d8d07cc4c6286419f1aa802d05fc19e00b4123002844e12c830a6678f1a012411705a8051042c2c2048402f51b833200b40df00281920ae402f51b92f60cd802d02dc2120c5402f0839436185802e455868d00bd46e037820e50d832a4d4802e51f806736b82ae0db874e4cc82f218480660738d2900bc20e50d812e504802e51a8d4a0ab80b6006946e0e1810a1ce9bea518892244081920ae907226a402f083943604b941202d801a51b9192291832a4d4811651f886e02f8aca05f92d200b8f1a37381f20ff8d6a2e7411703196c5042cd962aca24a5ee82520d740df17381ca4d4401b08d801902dc232045810a50486960bf80de0e1946e0b5812e2fa80b651989325989be2415946a4439eaa34d95a102dc862073935202d80be0c8c00a0648269045d46e51882fe28b8ab225183862b49086418832a4d481ce2499465042d192))) (q (q (ReplayFast.packedGroup 6 0xa641af001908106acada0a641a78358299068c7be0a6419f00191a5066d72e0a6419737c8299064c00657441873d08299060e0860a6417b426829905cc0068c6416f3eb829905ad2260a641573728299054c006883414b8a08299051c0068704143001a1fd04fd2020a6412b5e28299049c9b20a64123001a18d047d3360a641172f88299044ccaa0a6410b3158299041c006323410300194a503fc0064bf40f7252829903ac94e0a640e700194a1037cbde0a640872568299020cee60a6406b32b8299018cd0e0a64047001829a08b830100cc00652a401b0d7829604b4007020801a02f80061a380861aa806a057401b006800600280460ae8002057401b0068032065800605780620ca81f5020d0a2001402f020802d019c62a01940cf080802d032c62a15040c338e802d02ed3f600b40a7145802d028c62a066409f124802d022e26a00b406b822802d016e22200b404b619802d00ac8ca00b40231cc802d006c032006809a3218b0e00a802208a8f1d008c01a00a80223c7402b00c809a01280be0a6801a321838600186960168b822e5812600a405b0b384ae057402335b802100ae20a059401b006815e001401b00c809a001801a19d8212008828201286ca5fa801635982ca3c680c21d481f5006c386001801a07d8f1e01a401b13083860018f0e00a809e07781f6428801a075805a5ea82a6022409f0098005022c1c204682e20ee8272455408707d800501ad0361d4802900ecd4604b40331a48005009c1e607d401b38e81f5001c22200e801a0a6803203d800600c80ea037821202f829a21c9bd61a580ca1148be66e19c3a69a820601a834204d86be1aa8085001c01a0a6803203a80de21c88de00e9bd61a58be60278e06009808a155862a03d9a6a081800640586c5027c0de00c801a00e80ea0a686962f99bd6032887202f80f674c9a6a0819b8631480061af806a246403b2838031006c01a00c80ea00e88de2df820d00ec01a00c8b76083401b218832202f80ea00688de08680a60328c8600e401b08681c62b8809e2e288c600e834e00d80e6087801900ec1ce0e188620c881c60a68032037803a1a5a3a63568652024895a3c68ea202e8782470819a32f875e34c80b100ec8620c881c60378d8e1f883863c78039027c0ea07381c600c957203381d202780a203f8d8e27c878103fc386218832207186968e980fb3c78091033c3860a680de2c48b9a1a5803a78786523c680ce3a88075007cf7200b401b2e2803609480a2446801e00640f725689365304033086803103cc3860a6812e3c78be205940cb00d820900cc0ca09f80f21a580de0e180320a3803605080f608d8176576809202f80fa4349bb267083ca75340fb0d4851a3ac810217f80d503dc0fe03c8f1a00c828e00d80ca1a5829a03a8a660338f1e03a80de009808a3ba952d00cc0ca09f80f203a80de03e8036050810a0b380f63c680f2032827e03780ea03e8036050816a04282ce03d814a3c780de03a80360b383560c8a15621a809600c40f70e18696037823605d80be03d90d21aa81060fe802d042c38609f86960848c7a02f80fe05d810643480f778c80f5041c1028948cd5040e22206740ff0848f1d03ec38609f86960ae88de5ac846a7a78bb62ef8f1e3aa90d203ddbb26fd83be67040cb03c869603a80de0e180f6032828e00d84e202486521da84e61d740cb1f997862ec8c7656980ca23740f7218816207181ce06e832202f8f1e05d86aa1af87827c6802e06280ee40a811503cc0de6f540eb03a8191037c12e03783860bb829a002869602f8f1e2f886c205940df03782ed03bc1c20bf81b5037c0de2dd9da209740df0bb80de03ac00a02f822602940df00280be237887a02940cb00d82cd025cbb62fe408b0028322084803687c82cd000c4c200082ee07d80625ea400312e808a025829a0bb809a00d80de2f683861a580ca00080ee03c812e05a81ae02b811e12b82ce3128d1243a90de425907e8478fae4c294d6512a2b204e40df0a682ee02680361a5808a35680cb2588956259816a52a40b71aa81e902cc6ea78a9ede8b3934e1bf934502ac84263e888a6cd409b0268036088815e12b81e60c288b622e82cd026c1f608840630cd91c1014c696013c1260a6403b1a583b6024403778480a22e6834e00d9fc600e81a204f804e111838602f809a04b861601882fe04480b20a9832a014917e07681ee02a875a30040b30cd8fe9018c6160ac82a6163805200b83da01840ab40d815d026c03600e8f1d014c58e1748291013d0a200d9fc62e680a2068813e00583d20a4862229e82b60d387820af831a06c860219c8051010c29a0e18f1e02c868d00dc5ba00d802e010817602d804d010c0423c7404f1aa80bd00dc44600d858e1744037013902a02680160f49f062e680a200d834e01482aa0ac811a02a81d1013d0a201340ab8baa23a64a404f086809a02a804e064846a1118a66060404f40a8b9a02880360d3804e22c81d2) (ReplayFast.packedGroup 6 0x27781a204b401f0e1800600c81fa007805e4d9812e0009e564d8968a423907e18580224d3405f001803207e82fe07083860a986163df835e04b869609c811606f8312470918a00d967d007c00206286a205d8f1a00780c618640330538025007c1760e1812e3c6805e00c803656a908e41f801e4d88d4a0528695007c0320e1803656a909e40c800600781ca02c8779017c0ae0e180064d994d600781ca35280b2696944900fd06200f400f3b2800d016c1e20034057065800d014d33a003404f061800d011dfbe0034043760800d00fc12a003403b848800d00dcab2003403303a800d009c006009402b00380f6055402700383261a581ce08583864d981ee2ac802604c81b60788a2e0698ca24238c4a414812e28381a25c381dd009c00e073832607b87824d98ab20e1800a0868ae205880ee070801a2f68b7e7f880260258a220ab934e59f812d009c9fe49a401b00f809a0e6401704c8809003c00600380be00580fe006985a07f81ce07e801a08180320e181025a2908e41f812e008ca26022401b07f801603f803207282d608086f2007820a06781b20a981be07380e600681aa09b8101007c2d60728065005c33200c401307381f9003ce06000c002062838602f80123c786be00e80d1000cf1e00280060bb801e000838602f8012283800e04280b600580a6188802a0088056027879601790d275540230088781005c12e7568d422839da2894869618581c20bf963a18e9bf20ef9bae2e080360e7918e02e8025003c12e3c7800a00182ee00786962f680020e180be00482020038016185963a08183920439bfa3859bf1005c12e18880fe00a8a3e0828dd21c3830d003c00a00182ee0808f1e1a580020e180be1aa86f200381c61de807e06b901e4098fee41f819a08186161d38015007c012010800300081d211a400305c805a05481d202f80520118b8a000810630b801e0df814200e804d007c0462e2810630b81d2007800201481720168152050815e01b8576013406f6cd99ea04d821a8f6990a0969b15013c15e1a58b6e013821a8f698de0ef9a01013d52a04d821a8f680a9011c006014817201681d202f8452050807201186aa05081d2114805a05c805201b800600781520e1804d01bcb6e2da9b81013c04e6e09a620209c35013c07667a9b3604d806e7c7804d01dc07a3e29d9a0138f1e715404f30683de0f981368f69a01011c33e0df818e02183a9007c05a02f803a0078b8a0488142074845205c805a02f812e34f80061a581167139b9e0209a7d007c00605c801e0138046086828d007c1d21a582ee114817201681520e180be08c808e01d83b217f85f204b801e04586aa19340775c58092194812207c8075013c05a02f804e023c03a062404f05081d2114805a155804e0489d226e39c4269c80872da8081013c5560748696050845205c8b4e0139c3a69a9b86020c13654a407302f803a016405f05380e1016c69605c80120e1812e3c781167544017076831e03f401334d80122f680be04b808236f91023e890fe3f08b7a05c8bfa1a580068048bbe16e800a0bb801601686aa04782021bc8169005c12e02f801604281ae1908201016c0127688b7a783a2523c780b9005c0be04b80823c49bae6fc83be08699bd004c07202f869604b808200480160168d821868a460ab8f1e2bf8091016c0be04b808216e80f9005cd3602f812e02086960458dbe43f8fc201c805e1ba85fe7da861a16e85960058f1206b8166403808605483b1005c05e17f861a165801613780be04b80821a581163c7816662886aa02180d6016405f0238f1e017408f02380be04b808218685963c78bce1298055023c0be04b80823c4805e186859601584a654b405f1a5812e04580be02098a6004807218585f21828d820178056291844602340131a58626188855616f85ba1658011023c166628809218180860364013175801101cc006086401302f812e02081163c780f26bc9ba2725807208e808e75281d22e18146041899e30b82627158f6a18d8011023c0be0428191015c05611e817d021c4a612d8055011c08603d8031009dd564fe811253940070cd8005002c00a01180bd001c032023812e00994f600193fe1c380a305e8695001c02642881f63c694f604b80320238386030980623e913a44f818a3e8907e04980be79580ae001865e1d180a1001c1e600140a3512808b05b8695009c15e0228026001408b05781f60228256033408b057803202381f61d4808a51280ca02886ee09d408b057812e00c808e0e18dae1d28eb63338006428813e02f8f1e1648089032c1f6377812e00c808e4708386079875253090a204f944a83297b607580ca09c84ca1a58eba1a1811a7fb413f66786160318ca21a5818a04f94d502dc0b60a640070018309082c00652e4207001943d080c0064fc41ff00187ed07ec29a001829d07bc29a0018c0907ad1ee0a641df1338299076c0064d641d3001822d071c73e0a641bb276829906dd132)) (q (ReplayFast.packedGroup 4 0x2800e000801200180160cc878204b8a1e0568706006825602893fd006c00a06e8695001c00a0cc801a0b5801a004800600594f61a586fa07293fe05e812d004c00a0cb800e00680121884017248802607e4013000800a04b86960458a3637783867e68012328806243690ea4379062425905a41f803a37189de00588fe00c94c1006c00e1e0400b00380060068032002930a4c092ea00d80520e1812e56a803e421400b00280060bb401b04b800e0e1930a0169092438908e41f8a2e0c992de0379f164bc801a4c6a3423288055006c00200383864c2805a4218fc201483264b7818260182564ba400f0c980020e1800e0079366459801a0168a2e423907e04b80de7c5934e00b93620108139006c00e007936607b838600181c20bf800a00180324d7803604b95aa421909241890e2008934601a80620118bda1f38019008c00a0bb401f00182a6012833a07390d207e82220f3400f001801e003802200a94c204b804e07293fd00ac006073402300181ce0028386016908e41f803600182ee1a581b632890d28d0812e07a93e601a9441003c0020e1801e4d9805a423800e4d88aca291802a04b400f0e1805a423905200d869604c800e) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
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
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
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
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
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
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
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
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  intro h14 h16 h32 h71 h78 h84 h88 h92 h96 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u7 := (R u71 (m.sepC 6 (by decide)) 71)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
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
  have good : Claims4 f s29249 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 28 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1083,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1083,Z1083⟩,⟨Z1856,(zp false [24,29] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [20,24,63] [] 0 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z164,(zb 59 1 (by decide)),Z164,Z164⟩,⟨(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120)⟩,⟨Z2028,(zp false [3,17,30] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2854,(zp false [30,33,51] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z364 16),(zp true [22,37] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1393 92),(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,18,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u32 Z1578 32),(zp false [5,39] [40] 1 0 (by decide)),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,57,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(R u32 (zu 63 0 [59,55,31] (by decide)) 32)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 33 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1115,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1115,Z1115⟩,⟨Z1884,(zp false [29,57] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,39,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 62 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1301,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1301,Z1301⟩,⟨Z2059,(zp false [3,20,51] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2958,(zp false [39,54,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1489,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u112 112) u120 120),Z1489,Z1489⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1614,(zp false [9,39] [40] 1 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1140,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1140,Z1140⟩,⟨Z1959,(zp false [33,63] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨Z2778,(zp false [24,29,63] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z277,(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),Z277,Z277⟩,⟨(R Z1329 u28 28),(R (zp true [14,55,62] [] 0 0 (by decide)) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [3,30,51] [] 0 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1510,(zp false [3,17] [46] 0 1 (by decide)),Z1510,Z1510⟩,⟨bk109.2.1.1.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R Z931 u84 84),(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,51] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u88 (R u71 Z1182 71) 88),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u88 (R u71 Z1182 71) 88),(R u88 (R u71 Z1182 71) 88)⟩,⟨Z1985,(zp false [57,63] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨Z2828,(zp false [29,33,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u14 14) u78 78) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1350,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1350,Z1350⟩,⟨Z2203,(zp false [3,54,63] [] 0 0 (by decide)),Z2203,Z2203⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u32 Z1534 32),(zp false [3,54] [46] 0 1 (by decide)),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨Z993,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u78 78),Z993,Z993⟩,⟨Z1780,(zp false [18,63] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.2.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 29 3 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1093,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78),Z1093,Z1093⟩,⟨Z1866,(zp false [24,57] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z176,(zb 59 4 (by decide)),Z176,Z176⟩,⟨Z1275,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1275,Z1275⟩,⟨(R u71 Z2035 71),(zp false [3,17,54] [] 0 0 (by decide)),(R u71 Z2035 71),(R u71 Z2035 71)⟩,⟨(R Z2866 u24 24),(zp false [30,54,63] [] 0 0 (by decide)),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u71 Z380 71),(zp true [26,41] [32] 0 1 (by decide)),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1412,(R (zp true [28,55,62] [] 0 0 (by decide)) u120 120),Z1412,Z1412⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨(R u71 Z761 71),(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u32 Z1582 32),(zp false [5,54] [40] 1 0 (by decide)),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨bk113.1.1.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1125 88),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1888,(zp false [30,33] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2745,(zp false [20,51,57] [] 0 0 (by decide)),Z2745,Z2745⟩⟩,⟨⟨(R u71 bk65.2.2.2.1.1 71),(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),(R u71 bk65.2.2.2.1.1 71),(R u71 bk65.2.2.2.1.1 71)⟩,⟨Z1306,(zp true [14,26,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2064,(zp false [3,24,51] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2968,(zp false [51,57,63] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨Z459,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z459,Z459⟩,⟨Z1495,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u120 120),Z1495,Z1495⟩,⟨bk45.1.2.2.2.1,(zp false [5,29,63] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1618,(zp false [9,63] [40] 1 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 47 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1161,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1161,Z1161⟩,⟨Z1967,(zp false [39,54] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨(R Z2782 u120 120),(zp false [24,39,63] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z289,(R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78),Z289,Z289⟩,⟨(R u92 Z1336 92),(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,33,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1516,(zp false [3,29] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk109.1.2.2.1.1,(zp false [5,53,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z941,(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z941,Z941⟩,⟨Z1742,(zp false [17,54] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.1.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨(R u71 bk65.2.1.1.2.2.1 71),(m.conC 3 (by decide)),(R u71 bk65.2.1.1.2.2.1 71),(R u71 bk65.2.1.1.2.2.1 71)⟩,⟨Z1187,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨Z1989,(zp false [3,5,29] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨(R Z2834 u120 120),(zp false [29,39,53] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u71 Z336 71),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u78 78) u120 120),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1358,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1358,Z1358⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,17,18] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u92 Z599 92),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1554,(zp false [5,9] [40] 1 0 (by decide)),Z1554,Z1554⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,24,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z1042,(R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1042,Z1042⟩,⟨bk43.1.1.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 31 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1101,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1101,Z1101⟩,⟨Z1876,(zp false [29,33] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.2.1,(zp false [20,29,63] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 61 1 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1281,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1281,Z1281⟩,⟨Z2049,(zp false [3,18,29] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨bk113.2.2.2.2.1.1,(zp false [33,39,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u88 (R u71 Z389 71) 88),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u88 (R u71 Z389 71) 88),(R u88 (R u71 Z389 71) 88)⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩,⟨(R u107 Z2241 107),(zp false [5,20,54] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u16 Z784 16),(zp true [11,14,61] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1589,(zp false [5,63] [46] 0 1 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u88 Z1132 88),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨bk109.1.1.2.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2754,(zp false [20,54,63] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z251,(R (zp true [11,55] [32] 0 1 (by decide)) u120 120),Z251,Z251⟩,⟨Z1314,(R (zp true [14,35,55] [] 0 0 (by decide)) u120 120),Z1314,Z1314⟩,⟨Z2068,(zp false [3,29,39] [] 0 0 (by decide)),Z2068,Z2068⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R Z484 u14 14),(zp true [41,62] [32] 0 1 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1499,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z1499,Z1499⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,33,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨Z894,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z894,Z894⟩,⟨(R Z1622 u96 96),(zp false [17,20] [46] 0 1 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 48 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R Z1173 u7 7) u24 24),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z1973,(zp false [51,63] [40] 1 0 (by decide)),Z1973,Z1973⟩,⟨Z2787,(zp false [24,54,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z296,(R (R (zp true [13,37] [16] 0 0 (by decide)) u14 14) u78 78),Z296,Z296⟩,⟨Z1342,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1342,Z1342⟩,⟨Z2174,(zp false [3,39,54] [] 0 0 (by decide)),Z2174,Z2174⟩,bk107.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u32 Z1520 32),(zp false [3,39] [40] 0 0 (by decide)),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨bk109.2.1.2.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z960,(R (R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u124 124),Z960,Z960⟩,⟨Z1768,(zp false [18,30] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨Z2575,(zp false [17,51,63] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z147,(zb 55 3 (by decide)),Z147,Z147⟩,⟨(R u71 Z1193 71),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1993,(zp false [3,5,53] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R Z2838 u120 120),(zp false [29,51,54] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u71 Z344 71),(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),(R u71 Z344 71),(R u71 Z344 71)⟩,⟨(R Z1382 u28 28),(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,17,30] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1569 u78 78) u96 96),(zp false [5,20] [40] 1 0 (by decide)),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,30,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R u32 (zu 63 0 [62,47,31] (by decide)) 32)⟩,⟨⟨Z1065,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),Z1065,Z1065⟩,⟨bk107.1.1.2.2.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2646,(zp false [18,39,51] [] 0 0 (by decide)),Z2646,Z2646⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 31 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1105,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),Z1105,Z1105⟩,⟨Z1880,(zp false [29,51] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.2.1.1,(zp false [20,33,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z194,(zb 62 0 (by decide)),Z194,Z194⟩,⟨Z1287,(R (zp true [14,22,55] [] 0 0 (by decide)) u120 120),Z1287,Z1287⟩,⟨Z2054,(zp false [3,18,63] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2942,(zp false [39,51,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u88 Z398 88),(zp true [37,38] [32] 0 1 (by decide)),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1468,(R (zp true [37,38,55] [] 0 0 (by decide)) u120 120),Z1468,Z1468⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,24,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1610,(zp false [9,24] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.2.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u88 Z1136 88),(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1943,(zp false [33,51] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2768,(zp false [24,29,51] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R Z271 u14 14),(R (R (zp true [13,21] [16] 1 0 (by decide)) u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1324,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1324,Z1324⟩,⟨Z2082,(zp false [3,29,57] [] 0 0 (by decide)),Z2082,Z2082⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z499,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z499,Z499⟩,⟨Z1504,(zp false [3,5] [40] 1 0 (by decide)),Z1504,Z1504⟩,⟨bk109.1.2.2.2.1,(zp false [5,39,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨Z907,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z907,Z907⟩,⟨(R u32 (R u16 Z1635 16) 32),(zp false [17,30] [46] 0 1 (by decide)),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 51 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R u88 Z1178 88),(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1980,(zp false [53,63] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨Z2807,(zp false [29,30,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u71 Z328 71),(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1346 92),(zp true [21,22,25] [] 0 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2178,(zp false [3,51,54] [] 0 0 (by decide)),Z2178,Z2178⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1526,(zp false [3,51] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨bk45.2.2.1.1.1,(zp false [9,17,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R Z984 u84 84),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1772,(zp false [18,53] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,54,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 57 3 (by decide)),Z160,Z160⟩,⟨(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120)⟩,⟨Z2017,(zp false [3,9,39] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2843,(zp false [29,53,63] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z350 71),(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(R u71 Z350 71),(R u71 Z350 71)⟩,⟨(R u92 Z1388 92),(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,17,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u32 Z1574 32),(zp false [5,29] [46] 0 1 (by decide)),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2456,(zp false [9,51,63] [] 0 0 (by decide)),Z2456,Z2456⟩,(zu 63 0 [61,55,47] (by decide))⟩,⟨⟨Z1072,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z1072,Z1072⟩,⟨Z1837,(zp false [20,54] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2651,(zp false [18,53,63] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 28 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1089,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1089,Z1089⟩,⟨Z1858,(zp false [24,30] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(zp false [20,29,30] [] 0 0 (by decide)),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z165,(zb 59 2 (by decide)),Z165,Z165⟩,⟨Z1254,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1254,Z1254⟩,⟨(R u71 Z2029 71),(zp false [3,17,39] [] 0 0 (by decide)),(R u71 Z2029 71),(R u71 Z2029 71)⟩,⟨(R Z2862 u24 24),(zp false [30,39,51] [] 0 0 (by decide)),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z366,(zp true [22,41] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R u92 Z1394 92),(zp true [26,28,62] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.1.2.2.1.1,(zp false [5,18,63] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u32 Z1579 32),(zp false [5,51] [40] 1 0 (by decide)),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(R u32 (zu 63 0 [59,47,31] (by decide)) 32)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 33 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u88 Z1122 88),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1885,(zp false [29,57] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2731,(zp false [20,39,63] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 62 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1302,(zp true [14,25,61] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨Z2060,(zp false [3,20,63] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2959,(zp false [39,57,63] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [37,55] [32] 0 1 (by decide)) u120 120),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1490,(zp true [38,61,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.1.1,(zp false [5,29,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1615,(zp false [9,51] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.1.1.1.1,(zp false [17,20,63] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1146,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1146,Z1146⟩,⟨Z1961,(zp false [39,51] [40] 1 0 (by decide)),Z1961,Z1961⟩,⟨Z2779,(zp false [24,30,53] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z283,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z283,Z283⟩,⟨(R Z1330 u28 28),(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [3,30,63] [] 0 0 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1513,(zp false [3,18] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,51,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R Z932 u84 84),(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 15 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 53 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u88 Z1183 88),(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1986,(zp false [57,63] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨Z2830,(zp false [29,33,53] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1351,(zp true [22,26,61] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨Z2204,(zp false [3,57,63] [] 0 0 (by decide)),Z2204,Z2204⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28)⟩,⟨⟨Z565,(zp true [7,22,26] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R Z1544 u14 14),(zp false [3,57] [40] 1 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨bk109.2.1.2.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨Z999,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u78 78),Z999,Z999⟩,⟨Z1781,(zp false [20,24] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 29 4 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1094,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z1094,Z1094⟩,⟨Z1867,(zp false [24,63] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z178,(zb 59 5 (by decide)),Z178,Z178⟩,⟨Z1276,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1276,Z1276⟩,⟨(R u71 Z2038 71),(zp false [3,17,63] [] 0 0 (by decide)),(R u71 Z2038 71),(R u71 Z2038 71)⟩,⟨Z2893,(zp false [30,57,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u88 (R u71 Z382 71) 88),(zp true [35,37] [32] 0 1 (by decide)),(R u88 (R u71 Z382 71) 88),(R u88 (R u71 Z382 71) 88)⟩,⟨(R u92 Z1442 92),(zp true [35,37,38] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,20,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u71 Z764 71),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1584,(zp false [5,54] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R (R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨Z35,(zb 35 3 (by decide)),Z35,Z35⟩,⟨Z1126,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1126,Z1126⟩,⟨Z1889,(zp false [30,33] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2748,(zp false [20,51,63] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1307,(R (zp true [14,28,55] [] 0 0 (by decide)) u120 120),Z1307,Z1307⟩,⟨Z2065,(zp false [3,24,63] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨Z2970,(zp false [53,54,63] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R Z480 u14 14),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1496,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u112 112) u120 120),Z1496,Z1496⟩,⟨bk45.2.1.1.1.1,(zp false [5,30,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1619 u96 96),(zp false [9,63] [46] 0 1 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 47 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1163,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1163,Z1163⟩,⟨Z1969,(zp false [39,63] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨(R Z2783 u120 120),(zp false [24,51,63] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z292,(R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78),Z292,Z292⟩,⟨(R u92 Z1337 92),(R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,33,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1517,(zp false [3,30] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,54,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z957,(R (R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z957,Z957⟩,⟨Z1754,(zp false [17,63] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 54 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u71 Z1190 71),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z1990,(zp false [3,5,33] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R Z2835 u120 120),(zp false [29,39,54] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u71 Z340 71),(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78) u124 124),(R u71 Z340 71),(R u71 Z340 71)⟩,⟨Z1360,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1360,Z1360⟩,⟨bk43.2.1.1.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u92 Z605 92),(R (zp true [7,37,55] [] 0 0 (by decide)) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1563,(zp false [5,17] [40] 1 0 (by decide)),Z1563,Z1563⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R u32 (zu 63 0 [62,59,31] (by decide)) 32)⟩,⟨⟨Z1044,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1044,Z1044⟩,⟨bk107.1.1.2.1.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2626,(zp false [18,29,57] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 31 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1102,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z1102,Z1102⟩,⟨Z1877,(zp false [29,33] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,30,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z190 u84 84),(m.conC 7 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1283,(zp true [14,22,28] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z2050,(zp false [3,18,30] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk113.2.2.2.1.2.1,(zp false [33,39,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u88 Z391 88),(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (zp true [35,38,55] [] 0 0 (by decide)) u120 120),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1590,(zp false [9,17] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,20,24] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 38 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u88 Z1133 88),(R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨bk109.1.1.2.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2756,(zp false [20,57,63] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R Z268 u14 14),(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1315,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1315,Z1315⟩,⟨Z2069,(zp false [3,29,51] [] 0 0 (by decide)),Z2069,Z2069⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [47,55] [16] 1 0 (by decide)) u112 112) u120 120),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1500,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u120 120) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2312 45),(zp false [5,33,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z898,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z898,Z898⟩,⟨(R Z1623 u96 96),(zp false [17,24] [40] 1 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 48 4 (by decide)),Z87,Z87⟩,⟨(R u88 Z1175 88),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1975,(zp false [51,63] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨Z2795,(zp false [24,57,63] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1343,(R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112) u120 120),Z1343,Z1343⟩,⟨Z2175,(zp false [3,39,57] [] 0 0 (by decide)),Z2175,Z2175⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u32 Z1521 32),(zp false [3,39] [40] 1 0 (by decide)),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u109 Z2328 109),(zp false [9,17,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z962,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z962,Z962⟩,⟨Z1769,(zp false [18,39] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z151,(m.conC 9 (by decide)),Z151,Z151⟩,⟨(R u71 Z1194 71),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z1994,(zp false [3,5,63] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2839,(zp false [29,51,63] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z346 71),(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R Z1383 u28 28),(zp true [22,61,62] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2225 43),(zp false [5,17,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk109.2.2.2.1.1⟩,⟨⟨Z618,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u78 78),Z618,Z618⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [5,20] [46] 0 1 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,39,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 63 0 [61,59,55] (by decide))⟩,⟨⟨Z1067,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),Z1067,Z1067⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2647,(zp false [18,51,53] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 11 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1112,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78),Z1112,Z1112⟩,⟨Z1881,(zp false [29,53] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,33,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 6 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1290,(zp true [14,22,61] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨Z2055,(zp false [3,20,29] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2946,(zp false [39,51,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z406,(zp true [37,41] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1471,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u112 112) u120 120),Z1471,Z1471⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,24,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1611,(zp false [9,29] [40] 1 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.1.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 42 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u88 Z1137 88),(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1949,(zp false [33,53] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨Z2769,(zp false [24,29,53] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R Z272 u14 14),(R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1325,(zp true [14,41,61] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2088,(zp false [3,29,63] [] 0 0 (by decide)),Z2088,Z2088⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z500,(R (R (zp true [55,59] [32] 0 1 (by decide)) u120 120) u124 124),Z500,Z500⟩,⟨Z1506,(zp false [3,5] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨bk109.2.1.1.1.1,(zp false [5,39,63] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨Z908,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z908,Z908⟩,⟨(R u32 (R u16 Z1641 16) 32),(zp false [17,39] [40] 1 0 (by decide)),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk113.1.2.2.1.1,(zp false [17,29,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 51 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u88 Z1179 88),(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1981,(zp false [53,63] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2809,(zp false [29,30,54] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u71 Z329 71),(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 Z1347 92),(zp true [21,25,61] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2195,(zp false [3,51,63] [] 0 0 (by decide)),Z2195,Z2195⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1528,(zp false [3,51] [46] 0 1 (by decide)),Z1528,Z1528⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,18,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z985 u84 84),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1775,(zp false [18,54] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.2.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 57 4 (by decide)),Z161,Z161⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨(R Z2018 u7 7),(zp false [3,9,63] [] 0 0 (by decide)),(R Z2018 u7 7),(R Z2018 u7 7)⟩,⟨Z2846,(zp false [29,54,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u71 Z351 71),(R (R (zp true [19,55] [32] 0 1 (by decide)) u84 84) u120 120),(R u71 Z351 71),(R u71 Z351 71)⟩,⟨(R u92 Z1389 92),(R (R (zp true [25,47,55] [] 0 0 (by decide)) u112 112) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.2.1.1.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk109.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u32 Z1575 32),(zp false [5,30] [40] 1 0 (by decide)),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(R u32 (zu 63 0 [61,55,31] (by decide)) 32)⟩,⟨⟨Z1076,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),Z1076,Z1076⟩,⟨Z1849,(zp false [20,57] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [18,54,63] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(zb 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 29 0 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z1090,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),Z1090,Z1090⟩,⟨Z1862,(zp false [24,33] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(zp false [20,29,33] [] 0 0 (by decide)),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z172,(m.conC 8 (by decide)),Z172,Z172⟩,⟨Z1255,(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1255,Z1255⟩,⟨(R u71 Z2032 71),(zp false [3,17,51] [] 0 0 (by decide)),(R u71 Z2032 71),(R u71 Z2032 71)⟩,⟨(R Z2864 u24 24),(zp false [30,39,63] [] 0 0 (by decide)),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [25,55] [32] 0 1 (by decide)) u120 120),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1395 92),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨Z724,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z724,Z724⟩,⟨(R u32 Z1580 32),(zp false [5,53] [40] 1 0 (by decide)),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(R u32 (zu 63 0 [55,47,31] (by decide)) 32)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 33 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u88 Z1123 88),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1886,(zp false [29,63] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2734,(zp false [20,51,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u71 bk65.2.2.1.2.2.1 71),(zb 62 5 (by decide)),(R u71 bk65.2.2.1.2.2.1 71),(R u71 bk65.2.2.1.2.2.1 71)⟩,⟨Z1304,(zp true [14,26,28] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2061,(zp false [3,24,29] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2962,(zp false [51,53,63] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1493,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1493,Z1493⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1616,(zp false [9,53] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨(R u113 Z2521 113),(zp false [17,24,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1148,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1148,Z1148⟩,⟨Z1962,(zp false [39,53] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2780,(zp false [24,30,63] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨Z285,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),Z285,Z285⟩,⟨(R u92 Z1334 92),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u84 84) u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,33,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1514,(zp false [3,18] [46] 0 1 (by decide)),Z1514,Z1514⟩,⟨bk109.2.1.1.1.2,(zp false [5,53,54] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z933 u84 84),(R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨(R u71 bk65.2.1.1.2.1.1 71),(zb 53 5 (by decide)),(R u71 bk65.2.1.1.2.1.1 71),(R u71 bk65.2.1.1.2.1.1 71)⟩,⟨(R u88 (R u71 Z1184 71) 88),(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u88 (R u71 Z1184 71) 88),(R u88 (R u71 Z1184 71) 88)⟩,⟨Z1987,(zp false [3,5,17] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨Z2831,(zp false [29,33,63] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z334 71),(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1352,(R (zp true [22,28,55] [] 0 0 (by decide)) u120 120),Z1352,Z1352⟩,⟨Z2205,(zp false [5,9,51] [] 0 0 (by decide)),Z2205,Z2205⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R u16 Z576 16),(zp true [7,22,28] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1550,(zp false [3,63] [40] 1 0 (by decide)),Z1550,Z1550⟩,⟨bk109.2.1.2.2.2.1,(zp false [9,24,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R u32 (zu 63 0 [62,61,31] (by decide)) 32)⟩,⟨⟨Z1005,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u78 78),Z1005,Z1005⟩,⟨Z1782,(zp false [20,29] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,24,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z1095,Z1095⟩,⟨Z1870,(zp false [24,63] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨bk49.2.2.1.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z182,(m.conC 0 (by decide)),Z182,Z182⟩,⟨Z1278,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u84 84) u120 120),Z1278,Z1278⟩,⟨(R u71 Z2041 71),(zp false [3,18,20] [] 0 0 (by decide)),(R u71 Z2041 71),(R u71 Z2041 71)⟩,⟨bk49.2.2.2.1.1,(zp false [33,39,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u88 (R u71 Z385 71) 88),(zp true [35,38] [32] 0 1 (by decide)),(R u88 (R u71 Z385 71) 88),(R u88 (R u71 Z385 71) 88)⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1585,(zp false [5,57] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R (R (R (R (zl 63 1 [62,59,55,47,31] (by decide)) u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 35 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1127,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1127,Z1127⟩,⟨Z1890,(zp false [30,51] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2749,(zp false [20,53,57] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1312,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1312,Z1312⟩,⟨Z2066,(zp false [3,29,30] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2971,(zp false [53,57,63] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R Z481 u14 14),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1497,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),Z1497,Z1497⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1620 u96 96),(zp false [17,18] [46] 0 1 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk49.1.2.1.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 10 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1166,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),Z1166,Z1166⟩,⟨Z1970,(zp false [39,63] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨(R Z2784 u120 120),(zp false [24,53,57] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1340,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1340,Z1340⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,39,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1518,(zp false [3,30] [46] 0 1 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.1.2.1,(zp false [5,57,63] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨Z958,(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u112 112),Z958,Z958⟩,⟨Z1755,(zp false [17,63] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 55 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u71 Z1191 71),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨Z1991,(zp false [3,5,39] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨(R Z2836 u120 120),(zp false [29,39,63] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u71 Z341 71),(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78) u124 124),(R u71 Z341 71),(R u71 Z341 71)⟩,⟨Z1371,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z1371,Z1371⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,17,24] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u92 Z607 92),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R Z1566 u78 78) u96 96),(zp false [5,17] [46] 0 1 (by decide)),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,29,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 63 0 [62,55,47] (by decide))⟩,⟨⟨Z1063,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u78 78),Z1063,Z1063⟩,⟨bk107.1.1.2.2.1.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2628,(zp false [18,29,63] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 31 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1103,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1103,Z1103⟩,⟨Z1878,(zp false [29,39] [40] 1 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 61 2 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1284,(zp true [14,22,38] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2051,(zp false [3,18,39] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨bk113.2.2.2.2.1.2,(zp false [33,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z392,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z392,Z392⟩,⟨Z1466,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,20,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u84 84) u120 120),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1591,(zp false [9,18] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 38 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u88 Z1134 88),(R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨bk109.1.1.2.1.2,(zp false [30,63] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2757,(zp false [24,29,30] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R Z269 u14 14),(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1316,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨Z2076,(zp false [3,29,53] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z488,(R (R (zp true [47,55] [32] 0 1 (by decide)) u112 112) u120 120),Z488,Z488⟩,⟨Z1501,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u120 120) u124 124),Z1501,Z1501⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,39,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z904,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),Z904,Z904⟩,⟨(R u32 (R u16 Z1628 16) 32),(zp false [17,29] [40] 1 0 (by decide)),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 48 5 (by decide)),Z88,Z88⟩,⟨(R u88 Z1176 88),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1976,(zp false [53,54] [46] 0 1 (by decide)),Z1976,Z1976⟩,⟨Z2796,(zp false [29,30,39] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1344 92),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u112 112),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2176,(zp false [3,39,63] [] 0 0 (by decide)),Z2176,Z2176⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u32 Z1523 32),(zp false [3,39] [46] 0 0 (by decide)),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,(zp false [9,17,53] [] 0 0 (by decide)),Z2329,Z2329⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z980,(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z980,Z980⟩,⟨Z1770,(zp false [18,51] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z157,(zb 55 4 (by decide)),Z157,Z157⟩,⟨(R u88 Z1230 88),(R (R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u78 78) u112 112) u120 120),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1995,(zp false [3,9,18] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨Z2841,(zp false [29,53,54] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u71 Z347 71),(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),(R u71 Z347 71),(R u71 Z347 71)⟩,⟨(R Z1385 u28 28),(zp true [25,26,28] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk109.2.2.1.2.2.2⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1572,(zp false [5,24] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,39,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨Z1068,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78),Z1068,Z1068⟩,⟨bk107.1.2.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2648,(zp false [18,51,54] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 25 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1113,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1113,Z1113⟩,⟨Z1882,(zp false [29,53] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,39,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u71 bk65.2.2.1.2.1.2 71),(zb 62 1 (by decide)),(R u71 bk65.2.2.1.2.1.2 71),(R u71 bk65.2.2.1.2.1.2 71)⟩,⟨Z1292,(zp true [14,22,62] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2056,(zp false [3,20,33] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2947,(zp false [39,53,57] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [37,41] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1475,(R (zp true [37,55,61] [] 0 0 (by decide)) u120 120),Z1475,Z1475⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,29,30] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R (zp true [11,55,62] [] 0 0 (by decide)) u120 120),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1612,(zp false [9,29] [46] 0 1 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 42 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1138,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78),Z1138,Z1138⟩,⟨Z1955,(zp false [33,57] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2770,(zp false [24,29,54] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R Z273 u14 14),(R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1326,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1326,Z1326⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [3,30,33] [] 0 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨Z501,(R (zp true [55,61] [32] 0 1 (by decide)) u120 120),Z501,Z501⟩,⟨Z1507,(zp false [3,9] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.2.1.2,(zp false [5,51,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨Z926,(R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z926,Z926⟩,⟨(R u32 (R (R Z1647 u24 24) u28 28) 32),(zp false [17,39] [46] 0 1 (by decide)),(R u32 (R (R Z1647 u24 24) u28 28) 32),(R u32 (R (R Z1647 u24 24) u28 28) 32)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 9 5 (by decide))⟩⟩,⟨⟨⟨(R u71 bk65.2.1.2.1.2.2 71),(zb 51 5 (by decide)),(R u71 bk65.2.1.2.1.2.2 71),(R u71 bk65.2.1.2.1.2.2 71)⟩,⟨(R u88 (R u71 Z1180 71) 88),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),(R u88 (R u71 Z1180 71) 88),(R u88 (R u71 Z1180 71) 88)⟩,⟨Z1982,(zp false [54,63] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨Z2810,(zp false [29,30,63] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u71 Z330 71),(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 Z1348 92),(R (zp true [21,35,55] [] 0 0 (by decide)) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2201,(zp false [3,53,57] [] 0 0 (by decide)),Z2201,Z2201⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u32 Z1530 32),(zp false [3,53] [40] 1 0 (by decide)),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨bk45.2.1.2.2.1,(zp false [9,20,51] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z986 u84 84),(R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1778,(zp false [18,54] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨Z162,(m.conC 2 (by decide)),Z162,Z162⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u78 78) u120 120) u124 124),(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨(R Z2020 u7 7),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2020 u7 7),(R Z2020 u7 7)⟩,⟨Z2851,(zp false [29,57,63] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z352 71),(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R u71 Z352 71),(R u71 Z352 71)⟩,⟨(R u92 Z1390 92),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,17,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u32 Z1576 32),(zp false [5,30] [46] 0 1 (by decide)),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨bk49.1.1.1.2.1,(zp false [9,53,63] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R u32 (zu 63 0 [61,47,31] (by decide)) 32)⟩,⟨⟨Z1077,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),Z1077,Z1077⟩,⟨Z1850,(zp false [20,63] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(zp false [18,57,63] [] 0 0 (by decide)),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,(zb 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 29 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1091,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),Z1091,Z1091⟩,⟨Z1864,(zp false [24,53] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨Z2681,(zp false [20,29,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z174,(zb 59 3 (by decide)),Z174,Z174⟩,⟨Z1258,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z1258,Z1258⟩,⟨Z2034,(zp false [3,17,53] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨(R Z2865 u24 24),(zp false [30,51,63] [] 0 0 (by decide)),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u16 Z371 16),(zp true [26,37] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1403,(R (zp true [28,38,55] [] 0 0 (by decide)) u120 120),Z1403,Z1403⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R Z750 u7 7),(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u32 Z1581 32),(zp false [5,53] [46] 0 1 (by decide)),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u49 Z2505 49),(zp false [17,18,30] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R (R (zl 63 1 [62,61,59,55,31] (by decide)) u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 33 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u88 Z1124 88),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1887,(zp false [29,63] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2743,(zp false [20,51,54] [] 0 0 (by decide)),Z2743,Z2743⟩⟩,⟨⟨(R u71 bk65.2.2.1.2.2.2 71),(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78),(R u71 bk65.2.2.1.2.2.2 71),(R u71 bk65.2.2.1.2.2.2 71)⟩,⟨Z1305,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1305,Z1305⟩,⟨Z2063,(zp false [3,24,39] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2965,(zp false [51,54,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z455,(zp true [37,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1494,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u120 120) u124 124),Z1494,Z1494⟩,⟨(R (R Z2294 u112 112) u124 124),(zp false [5,29,54] [] 0 0 (by decide)),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1617,(zp false [9,54] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨Z2522,(zp false [17,24,39] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 47 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1159,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1159,Z1159⟩,⟨Z1966,(zp false [39,54] [40] 1 0 (by decide)),Z1966,Z1966⟩,⟨(R Z2781 u120 120),(zp false [24,39,57] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z286,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),Z286,Z286⟩,⟨(R u92 Z1335 92),(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,33,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z509,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u78 78),Z509,Z509⟩,⟨Z1515,(zp false [3,20] [40] 1 0 (by decide)),Z1515,Z1515⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z934,(R (R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z934,Z934⟩,⟨Z1731,(zp false [17,54] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,39,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨(R u71 bk65.2.1.1.2.1.2 71),(zb 54 1 (by decide)),(R u71 bk65.2.1.1.2.1.2 71),(R u71 bk65.2.1.1.2.1.2 71)⟩,⟨(R u71 Z1186 71),(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1988,(zp false [3,5,20] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2833,(zp false [29,39,51] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z335 71),(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u14 14) u78 78) u120 120),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1353,(zp true [22,28,62] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2206,(zp false [5,9,63] [] 0 0 (by decide)),Z2206,Z2206⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u92 Z594 92),(zp true [7,35,37] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1552,(zp false [3,63] [46] 0 1 (by decide)),Z1552,Z1552⟩,⟨bk109.2.1.2.1.2,(zp false [9,24,57] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 63 0 [62,59,55] (by decide))⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1784,(zp false [20,29] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 31 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1100,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1100,Z1100⟩,⟨Z1875,(zp false [29,30] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨bk49.2.1.2.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z185,(m.conC 1 (by decide)),Z185,Z185⟩,⟨Z1279,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1279,Z1279⟩,⟨Z2043,(zp false [3,18,24] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.2.1.2.2,(zp false [33,39,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u71 Z386 71),(zp true [35,41] [32] 0 1 (by decide)),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(R (zp true [35,37,55] [] 0 0 (by decide)) u120 120),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,20,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1587,(zp false [5,63] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 37 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1128,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78),Z1128,Z1128⟩,⟨bk45.1.1.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2750,(zp false [20,53,63] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z247,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),Z247,Z247⟩,⟨Z1313,(zp true [14,28,62] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2067,(zp false [3,29,33] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2972,(zp false [54,57,63] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨Z483,(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),Z483,Z483⟩,⟨Z1498,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),Z1498,Z1498⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,33,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨Z883,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),Z883,Z883⟩,⟨(R Z1621 u96 96),(zp false [17,20] [40] 1 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk49.1.2.2.2.1,(zp false [17,29,30] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R (R Z1172 u7 7) u24 24),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨Z1972,(zp false [51,53] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨(R Z2786 u120 120),(zp false [24,53,63] [] 0 0 (by decide)),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1341,Z1341⟩,⟨Z2155,(zp false [3,39,53] [] 0 0 (by decide)),Z2155,Z2155⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1519,(zp false [3,33] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z959,(R (R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u120 120),Z959,Z959⟩,⟨Z1756,(zp false [18,20] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨Z2574,(zp false [17,51,54] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 55 2 (by decide)),Z141,Z141⟩,⟨Z1192,(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1192,Z1192⟩,⟨Z1992,(zp false [3,5,51] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨(R Z2837 u120 120),(zp false [29,51,53] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u71 Z343 71),(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R Z1381 u28 28),(R (zp true [22,55,62] [] 0 0 (by decide)) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R Z1568 u78 78) u96 96),(zp false [5,18] [40] 1 0 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,29,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R u32 (zu 63 0 [62,55,31] (by decide)) 32)⟩,⟨⟨Z1064,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u78 78),Z1064,Z1064⟩,⟨bk107.1.1.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2645,(zp false [18,30,51] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 31 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1104,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),Z1104,Z1104⟩,⟨Z1879,(zp false [29,39] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.1.1,(zp false [20,30,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 61 4 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1286,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1286,Z1286⟩,⟨Z2052,(zp false [3,18,54] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨bk113.2.2.2.2.2.2,(zp false [33,51,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u88 Z395 88),(zp true [35,62] [32] 0 1 (by decide)),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1467,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1467,Z1467⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,24,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(zp true [11,35,41] [] 0 0 (by decide)),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1609,(zp false [9,20] [40] 1 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u88 Z1135 88),(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1939,(zp false [33,39] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2759,(zp false [24,29,39] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z270,(R (R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78) u84 84),Z270,Z270⟩,⟨Z1317,(R (zp true [14,37,55] [] 0 0 (by decide)) u120 120),Z1317,Z1317⟩,⟨Z2079,(zp false [3,29,54] [] 0 0 (by decide)),Z2079,Z2079⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z489,(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),Z489,Z489⟩,⟨Z1503,(R (zp true [59,61,62] [] 0 0 (by decide)) u124 124),Z1503,Z1503⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z906,(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z906,Z906⟩,⟨(R u32 Z1629 32),(zp false [17,29] [46] 0 1 (by decide)),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u88 (R u71 Z1177 71) 88),(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R u88 (R u71 Z1177 71) 88),(R u88 (R u71 Z1177 71) 88)⟩,⟨Z1979,(zp false [53,57] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨Z2797,(zp false [29,30,51] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [13,38] [16] 1 0 (by decide)) u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1345 92),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u120 120),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2177,(zp false [3,51,53] [] 0 0 (by decide)),Z2177,Z2177⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1524,(zp false [3,39] [46] 0 1 (by decide)),Z1524,Z1524⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z983 u84 84),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1771,(zp false [18,51] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 57 0 (by decide)),Z158,Z158⟩,⟨(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112) u124 124),(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96)⟩,⟨Z1996,(zp false [3,9,29] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2842,(zp false [29,53,57] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z349 71),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R u71 Z349 71),(R u71 Z349 71)⟩,⟨(R u92 Z1387 92),(R (zp true [25,35,55] [] 0 0 (by decide)) u120 120),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u32 Z1573 32),(zp false [5,29] [40] 1 0 (by decide)),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u16 Z2455 16),(zp false [9,39,63] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u32 (zu 63 0 [61,59,31] (by decide)) 32)⟩,⟨⟨Z1070,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z1070,Z1070⟩,⟨Z1833,(zp false [20,53] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨Z2649,(zp false [18,51,63] [] 0 0 (by decide)),Z2649,Z2649⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1114,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1114,Z1114⟩,⟨Z1883,(zp false [29,54] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,39,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 62 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1293,(zp true [14,25,41] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2057,(zp false [3,20,39] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2957,(zp false [39,53,63] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [37,47] [16] 1 0 (by decide)) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1477,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨bk43.2.2.1.1.1,(zp false [5,29,33] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1613,(zp false [9,30] [46] 0 1 (by decide)),Z1613,Z1613⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 44 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1139,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78),Z1139,Z1139⟩,⟨Z1956,(zp false [33,63] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨Z2777,(zp false [24,29,57] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z276,(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),Z276,Z276⟩,⟨Z1327,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1327,Z1327⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [3,30,39] [] 0 0 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨Z505,(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),Z505,Z505⟩,⟨Z1509,(zp false [3,17] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk109.2.1.1.2.2.1,(zp false [5,51,54] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z930 u84 84),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,51] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,30,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 53 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u88 Z1181 88),(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1984,(zp false [54,63] [46] 0 1 (by decide)),Z1984,Z1984⟩,⟨Z2827,(zp false [29,33,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1349 92),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2202,(zp false [3,53,63] [] 0 0 (by decide)),Z2202,Z2202⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u32 Z1532 32),(zp false [3,54] [40] 1 0 (by decide)),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,20,63] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z992,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u78 78),Z992,Z992⟩,⟨Z1779,(zp false [18,63] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.2.1.1,(zp false [18,20,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 59 0 (by decide)),Z163,Z163⟩,⟨(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120),(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u78 78) u120 120),(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120)⟩,⟨(R Z2021 u7 7),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2021 u7 7),(R Z2021 u7 7)⟩,⟨Z2852,(zp false [30,33,39] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z353,(zp true [22,28] [32] 0 0 (by decide)),Z353,Z353⟩,⟨(R u92 Z1391 92),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u120 120) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u32 Z1577 32),(zp false [5,33] [40] 1 0 (by decide)),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,54,63] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zu 63 0 [59,55,47] (by decide))⟩,⟨⟨Z1082,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1082,Z1082⟩,⟨Z1853,(zp false [20,63] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [20,24,53] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,(zb 26 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
