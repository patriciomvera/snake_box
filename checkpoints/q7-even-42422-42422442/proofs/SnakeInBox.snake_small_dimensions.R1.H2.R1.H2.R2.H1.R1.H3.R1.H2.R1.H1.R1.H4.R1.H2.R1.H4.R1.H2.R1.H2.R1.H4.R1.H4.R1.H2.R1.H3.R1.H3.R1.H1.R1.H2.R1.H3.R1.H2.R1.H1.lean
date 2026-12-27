import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106334) (lf 9002947964452679057476) (lf 57349)) (node (lf 127004935774343) (lf 1143993478646038544) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819226783) (lf 116009482878988) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 1062953972912341004) (lf 843877) (lf 843877))) (node (node (lf 110510650499205) (lf 3457325) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243499) (lf 1116992771199516700) (lf 4228243499) (lf 4228243499)) (node (lf 57729796874249) (lf 950363986120392742) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 936830091722686484) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5435957261) (lf 3162479) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864371) (lf 9150404808059149271080) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297806) (lf 1153051261139943532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407143362735) (lf 9445579732637779984420) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 118757524684936) (lf 13423370312) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524279119897) (lf 109963377180726) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023641) (lf 9003074032256896827400) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 936846584397103154) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 141304358969585) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 6641611576436974796824) (lf 7046766631) (lf 7046766631)) (node (lf 532537) (lf 950349690858405902) (lf 532537) (lf 532537)) (node (lf 1990819) (lf 6567779558648170446862) (lf 1990819) (lf 1990819))) (node (node (lf 10403045515) (lf 3277119) (lf 10403045515) (lf 10403045515)) (node (lf 131403384971431) (lf 14227767324) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769480) (lf 1062965521945559082) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 8707908119275567382548) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 113260972589096) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858316945) (lf 6272559592575707807752) (lf 114912858316945) (lf 114912858316945)) (node (lf 8657969261) (lf 846767993437749286) (lf 8657969261) (lf 8657969261))) (node (node (lf 4228112399) (lf 83572547584016) (lf 4228112399) (lf 4228112399)) (node (lf 16845873323) (lf 136352327729216) (lf 16845873323) (lf 16845873323)) (node (lf 8120901705) (lf 1153002877057400844) (lf 8120901705) (lf 8120901705)) (node (lf 70926621122617) (lf 9445777898717966041138) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 13221798021) (lf 13221798021)) (node (lf 92919873962120) (lf 9150449835259330035736) (lf 92919873962120) (lf 92919873962120)) (node (lf 46734412161093) (lf 1044951121959649300) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 8781713106670514438158) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723237347941498886) (lf 3440973) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362461225) (lf 98966650126366) (lf 4362461225) (lf 4362461225)) (node (lf 100344827939109294114947084) (lf 134154579509304) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 6567806592340562624548) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 878285499884830736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098981675319459988) (lf 105564793733166) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1990867) (lf 8560036922513145774088) (lf 1990867) (lf 1990867)) (node (lf 1153054011731837160) (lf 9445804913718660546598) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 4362313753) (lf 9150296708473952649232) (lf 4362313753) (lf 4362313753)) (node (lf 68723839311925) (lf 131955220676686) (lf 68723839311925) (lf 68723839311925)) (node (lf 614427) (lf 801734195516096524) (lf 614427) (lf 614427)) (node (lf 9445854497302812360920) (lf 1044949469739221048) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 7305658333200028598407) (lf 3391773) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315218469) (lf 954855485616750620) (lf 7315218469) (lf 7315218469)) (node (lf 5302198343) (lf 950367284521107492) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 6936741465019331723284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6420178585566483398790) (lf 3359063) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11289920813158069854242) (lf 136350046027806) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 61028331806735) (lf 1098994320306765886) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332567834670) (lf 9445534696641506197540) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671546503) (lf 10940039198) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 9150449850652492824628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 1044909887320424456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329300565) (lf 9445579735936314867754) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1026919682362613922) (lf 9371765723749927010320) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 69823216672799) (lf 1144050653250683000) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 1062947375842476044) (lf 2056347) (lf 2056347)) (node (lf 68727329366077) (lf 9445615774628938547260) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 8781695128555888640080) (lf 1106053)) (node (lf 6715398561535624495238) (lf 918817891967795224) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833775) (lf 122606955347980) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925349) (lf 1098992666072973324) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3162419) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154436111) (lf 954868679756480540) (lf 3154436111) (lf 3154436111)) (node (lf 99135754527527676485861384) (lf 1062965521677123622) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 1153002877057695764) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114908697059465) (lf 3457393) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 7822284270745919422504) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523156041) (lf 639585914816921608) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855513644349823500462) (lf 9445669804630327558180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671579283) (lf 14228676692) (lf 10671579283) (lf 10671579283)) (node (lf 94298575369917379513745432) (lf 136351656640566) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728663) (lf 936826793187459084) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 1153019369732112434) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 872488965) (lf 141304291852528) (lf 872488965) (lf 872488965)) (node (lf 3825541157) (lf 6715425574329711493144) (lf 3825541157) (lf 3825541157)) (node (lf 12953567420) (lf 950362884998135822) (lf 12953567420) (lf 12953567420)) (node (lf 7315726437) (lf 8707610878401625505806) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3178821) (lf 13624500363) (lf 13624500363)) (node (lf 105015105872015) (lf 1015836) (lf 105015105872015) (lf 105015105872015)) (node (lf 99740291179273090748661770) (lf 950363986925699122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 9445795896623801139220) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 9150539916047970631720) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 6125057697579801018376) (lf 132505178579145) (lf 132505178579145)) (node (lf 8657969233) (lf 1062940778772758566) (lf 8657969233) (lf 8657969233))) (node (node (lf 999886538786652302) (lf 864770297587531792) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16845889707) (lf 1116998269026631744) (lf 16845889707) (lf 16845889707)) (node (lf 16711885013) (lf 90163711868940) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445950943288) (lf 9445831941913494585394) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 2617319431) (lf 2617319431)) (node (lf 127554691563656) (lf 116558433779736) (lf 127554691563656) (lf 127554691563656)) (node (lf 125907840344261) (lf 1098994317488193556) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 6567779561946705330196) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431691) (lf 3408207) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583834159) (lf 100066161770526) (lf 7583834159) (lf 7583834159)) (node (lf 130305886871749) (lf 950367286131720252) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 8707628904894762926116) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 954862087049461892) (lf 10939924496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638441930791) (lf 131953073193006) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 7010528434717234380808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011597586640) (lf 8707664936990316838954) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 319523) (lf 7527028265980833103888) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 136353669906516) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 882798990016725004) (lf 1810643) (lf 1810643)) (node (lf 1153058410315186392) (lf 1071984262045827128) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 40134926082057) (lf 3359007) (lf 40134926082057) (lf 40134926082057)) (node (lf 499749) (lf 92367298560028) (lf 499749) (lf 499749)) (node (lf 13490512007) (lf 1062965521542905892) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 9002776801278559600660) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842271574581174406) (lf 3490135) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12282405043) (lf 6715398561528040243240) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929432590) (lf 1098994320709419076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090799) (lf 936838887815708708) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1253401) (lf 11275624488) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 918833288352202804) (lf 66524279136309) (lf 66524279136309)) (node (lf 729171) (lf 7231970428395444469768) (lf 729171) (lf 729171)) (node (lf 136905641320629) (lf 8560172049193664806954) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1368103) (lf 109960827043856) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 950352988990685192) (lf 12953575599) (lf 12953575599)) (node (lf 6241820701) (lf 104457765847052) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672121417788) (lf 9445669817824467091516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1597573) (lf 70927023841345) (lf 9445795929609149972560) (lf 1597573)) (node (lf 8486322024707295297670) (lf 6715326495137909162008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 116011093688332) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1153049056546455564) (lf 1925351) (lf 1925351))) (node (node (lf 7379382255801213173892) (lf 3391797) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468943) (lf 105561438289948) (lf 7449468943) (lf 7449468943)) (node (lf 114912455598217) (lf 950357389318963242) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 8707709960891962720276) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13959831694) (lf 3252619) (lf 13959831694) (lf 13959831694)) (node (lf 33538930286613) (lf 864783495753891880) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523123217) (lf 801715503818178568) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974385) (lf 8781713118765142343716) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 16644595832) (lf 1269899) (lf 1269899)) (node (lf 12819341491) (lf 109964048269376) (lf 12819341491) (lf 12819341491)) (node (lf 2023623) (lf 801722100888010764) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 7674728338052042227762) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 9150395792063801491480) (lf 57728185999397) (lf 57728185999397)) (node (lf 17181450430) (lf 1153037512614084622) (lf 17181450430) (lf 17181450430)) (node (lf 7852564549) (lf 8560090969007209201678) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167620109) (lf 3342661) (lf 5167620109) (lf 5167620109)) (node (lf 1071961176664260774) (lf 6420223629252828135454) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15772278987) (lf 116011093688376) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 747687701855387684) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371454885892) (lf 3539325) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460773) (lf 11275305000) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080978823360118984) (lf 8560027915313891016712) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107217) (lf 8560136018197622521894) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8191210140077751713934) (lf 79173158928400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004373065187498) (lf 13422788680) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16711884953) (lf 936838887815544844) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955257345633878072) (lf 1062952873400696888) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 10134560903) (lf 3178773) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 10201563160) (lf 15771984011) (lf 15771984011)) (node (lf 125908377247941) (lf 1004396186398179364) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 7674584206371291693076) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938927759) (lf 3211601) (lf 96217938927759) (lf 96217938927759)) (node (lf 925737) (lf 9371810767442782191646) (lf 925737) (lf 925737)) (node (lf 130306960629957) (lf 1071972722408276028) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833233612) (lf 6936777502612443775012) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3691192343) (lf 878307490654584856) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841255) (lf 1080959576402952238) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726246480931749908) (lf 8707628889501600137224) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846332147) (lf 1098971775351849002) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 95667175669776) (lf 1368227) (lf 1368227)) (node (lf 12886450356) (lf 1080980467123880020) (lf 12886450356) (lf 12886450356)) (node (lf 1827019) (lf 1071950177184858124) (lf 1827019) (lf 1827019)) (node (lf 17114816755) (lf 1099008059235991608) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79791760605869320014209028) (lf 3490079) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 892989) (lf 1080959575597105180) (lf 892989) (lf 892989)) (node (lf 8486430125394151096454) (lf 1153037514090479652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 7231925398996240449556) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973581) (lf 3514795) (lf 1140973581) (lf 1140973581)) (node (lf 133602810945683) (lf 9371729708147047514152) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405666967751) (lf 1071984269629177960) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735759) (lf 1098968476816965668) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3825410057) (lf 13087653934) (lf 3825410057) (lf 3825410057)) (node (lf 31339772715033) (lf 131953475846196) (lf 31339772715033) (lf 31339772715033)) (node (lf 680007) (lf 8781496930589865377800) (lf 680007) (lf 680007)) (node (lf 136905641074869) (lf 9003056036550084984874) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88859811084653856798556166) (lf 113259361976336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691372703) (lf 950362884595482632) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 140746078748684) (lf 14832804045) (lf 14832804045)) (node (lf 70927023726655) (lf 8781713131959281877052) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 1597575) (lf 70926889590897) (lf 9445795942803289505896) (lf 1597575)) (node (lf 22542605918217) (lf 7822176175558769311768) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362575929) (lf 129756532932620) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 1153052355081388044) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399556) (lf 3506487) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770711055) (lf 13690830876) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 1004406082405629994) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150634525732254580904) (lf 9002866873271107174420) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 9371846801737359360040) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901283135817486237712) (lf 1062924286097981448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211049) (lf 9445831934216913190948) (lf 7584211049) (lf 7584211049))) (node (node (lf 4093878285) (lf 17047249022) (lf 4093878285) (lf 4093878285)) (node (lf 12685041835) (lf 113262583201856) (lf 12685041835) (lf 12685041835)) (node (lf 1777753) (lf 1044916484389896204) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 8707800049377184710706) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 9150404799263056248856) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 116008409301012) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 7674692289463813898254) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863553039) (lf 3457353) (lf 43433863553039) (lf 43433863553039)) (node (lf 385065) (lf 9371702681051725103134) (lf 385065) (lf 385065)) (node (lf 44535388872717) (lf 127558314950712) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 8707610890496253411364) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 3441023) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319574692) (lf 98967723868206) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1080978823225868432) (lf 747672308692598792) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419347177) (lf 8707908129171172032550) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080579601) (lf 7379409277394614468624) (lf 2080579601) (lf 2080579601)) (node (lf 1126004372394033306) (lf 136353133035596) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1007709) (lf 1153011673150554124) (lf 1007709) (lf 1007709)) (node (lf 141303956283625) (lf 1071961172301299768) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 11208351879) (lf 11208351879)) (node (lf 352269) (lf 1144001175226662940) (lf 352269) (lf 352269)) (node (lf 8412634141899923931268) (lf 122606552809508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 9445471637450629873684) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955787) (lf 3424597) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583834153) (lf 116558836432926) (lf 7583834153) (lf 7583834153)) (node (lf 1062970472298815690) (lf 1153044112770859068) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826572574767) (lf 8560090981101837107236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893319) (lf 286748) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161190) (lf 100067638165556) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510330671253) (lf 8707664918298619166728) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415253) (lf 8560136020396645777450) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3557105701) (lf 810727106085814288) (lf 3557105701) (lf 3557105701)) (node (lf 69823350956079) (lf 16644014200) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056403) (lf 846774590507466764) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 9445588753031174275132) (lf 2056427) (lf 2056427)))) (node (node (node (lf 110511187370119) (lf 3211559) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315365901) (lf 12080021532) (lf 7315365901) (lf 7315365901)) (node (lf 57729259986953) (lf 116009617260582) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 9002812830075578630164) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140957193) (lf 3211625) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 7379517376979811090472) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 1071986467847127148) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485231) (lf 8560136017098110894116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84122707067016) (lf 13087719478) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953542169) (lf 9150666023434607001652) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038938879508502) (lf 9002893888271801679880) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1117027414004367540) (lf 9003083058147849257002) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 96218610196615) (lf 136349106503696) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200686117023) (lf 1062965519663857672) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 1062952873400696844) (lf 778271) (lf 778271)) (node (lf 115457138711701987074490430) (lf 9445831947411052724284) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))))) (node (node (node (node (node (lf 90119) (lf 9445881521099733975230) (lf 9003074065242245660740) (lf 90119)) (node (lf 100617059360903) (lf 783709901133414424) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 122606552645644) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 1062957271447273484) (lf 942183) (lf 942183))) (node (node (lf 92919001325701) (lf 3178801) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154468879) (lf 100063880069148) (lf 3154468879) (lf 3154468879)) (node (lf 99135754527527676485877828) (lf 950367284655325222) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 1062930883168108564) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (node (lf 33538661834789) (lf 9371765736944066543656) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125265038) (lf 1153051261945249900) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 8707718976887310499876) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118757524668552) (lf 13691805772) (lf 118757524668552) (lf 118757524668552)) (node (lf 66524816023593) (lf 112162400469046) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777815) (lf 9445795890026731372552) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 1044932977064607794) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597587) (lf 141304358969537) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 95667712540696) (lf 31338833174537) (lf 31338833174537)) (node (lf 8657575993) (lf 950350790370050062) (lf 8657575993) (lf 8657575993)) (node (lf 1597603) (lf 6936714440123032567822) (lf 1597603) (lf 1597603))) (node (node (lf 11476787339) (lf 3309887) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904783) (lf 116556554731548) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560262142083443753096) (lf 1098994318964588586) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 8781695095570539806740) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 9371873823335123632168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178595529) (lf 6936642379230459625480) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194641) (lf 855775192826708006) (lf 7584194641) (lf 7584194641))) (node (node (lf 86441664369572064459407374) (lf 711647907975233552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819259563) (lf 12885917760) (lf 12819259563) (lf 12819259563)) (node (lf 5973286937) (lf 747687700647411724) (lf 5973286937) (lf 5973286937)) (node (lf 66528306077753) (lf 8781713126461723738162) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 882795696851320965) (lf 3293449) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 127554691580068) (lf 109961363914776) (lf 127554691580068) (lf 127554691580068)) (node (lf 97926681079912863791333380) (lf 1044957719029415956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 9003074035555431710734) (lf 16443547813) (lf 16443547813))) (node (node (lf 81605370723245044590043146) (lf 3457357) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 3154452497) (lf 9150395795362336374814) (lf 3154452497) (lf 3154452497)) (node (lf 100344827939109294114897932) (lf 140752454680632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501005) (lf 765702100364902436) (lf 8389501005) (lf 8389501005))) (node (node (lf 954846693886673028) (lf 107212047613968) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 112161863598126) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 9445480638052814864392) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 801734195918815274) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 4362313745) (lf 9371657637358869921808) (lf 4362313745) (lf 4362313745)) (node (lf 8389140541) (lf 136353267253326) (lf 8389140541) (lf 8389140541)) (node (lf 1007643) (lf 93462246801420) (lf 1007643) (lf 1007643)) (node (lf 1153058410315284712) (lf 1062963868517138488) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1122313) (lf 3440925) (lf 1122313) (lf 1122313)) (node (lf 4093992973) (lf 11274616860) (lf 4093992973) (lf 4093992973)) (node (lf 6912811079) (lf 950373881590972452) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 7231889370199221420052) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3408215) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031301390908245950482) (lf 10604216350) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 1153037515835310142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110620845065368920025317422) (lf 846766893926121508) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282224791) (lf 13087522846) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558581) (lf 864790092823658548) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 1062924286098341896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 8707718980185845383210) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1026913085091496068) (lf 7527136352371890192400) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216607263) (lf 1004384089891045384) (lf 69823216607263) (lf 69823216607263)) (node (lf 9224371956932425629850) (lf 1098976173398310924) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658419804) (lf 8560226102284798001212) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 9003056057440805912656) (lf 1138821)) (node (lf 8486322024707362447522) (lf 954846689523630104) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140200551833759) (lf 116010422517772) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990885) (lf 1153035862406725644) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3195187) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449468967) (lf 12885426204) (lf 7449468967) (lf 7449468967)) (node (lf 128107132035271) (lf 1062972118746890278) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 7010609506107596963860) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731948680) (lf 3482023) (lf 9731948680) (lf 9731948680)) (node (lf 64324987412517) (lf 105564391079976) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434573) (lf 666607512983797768) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762365821102) (lf 8707908128071660404772) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10671579275) (lf 16107462768) (lf 10671579275) (lf 10671579275)) (node (lf 94300641436780481776877608) (lf 12214829110) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827015) (lf 1062927584632881164) (lf 1827015) (lf 1827015)) (node (lf 17114800375) (lf 8707709977384637136946) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2483101701) (lf 141304291852480) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 7084360455804573614104) (lf 2751766537) (lf 2751766537)) (node (lf 140750441922748) (lf 950363984509779982) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 8781397854696597929998) (lf 7852597349) (lf 7852597349))) (node (node (lf 909820593553129611) (lf 3195205) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 131404458746023) (lf 17046683676) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893214411) (lf 1062965522482430002) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 9445831925420820168724) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 9371900844932887904296) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 6567779555349635563528) (lf 114912724066449) (lf 114912724066449)) (node (lf 111225898279995991999184976) (lf 1071947978161717286) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 999903581552459926) (lf 9663905808) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12013887643) (lf 112163608428616) (lf 12013887643) (lf 12013887643)) (node (lf 14564368537) (lf 846766893925957644) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445950812216) (lf 855787287454646328) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2617368583) (lf 3244301) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 9150539907251877609496) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 950350791846445092) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 738671706507608084) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 3440975) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583686673) (lf 819742001921966110) (lf 7583686673) (lf 7583686673)) (node (lf 121510062301381) (lf 1044951124644003900) (lf 121510062301381) (lf 121510062301381)) (node (lf 131957302051044) (lf 9002776810074652622884) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 954862087250813060) (lf 13087408144) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307680295) (lf 136351119769646) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 7231889363602151653384) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 9002812842170206535722) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 92368640737296) (lf 352291) (lf 352291)) (node (lf 68723570810909) (lf 14228095060) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810635) (lf 936842186350477324) (lf 1810635) (lf 1810635)) (node (lf 1153058410180968664) (lf 1099005860212703288) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 79790579942186610048679940) (lf 3408159) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 303117) (lf 810743593928343580) (lf 303117) (lf 303117)) (node (lf 15503843527) (lf 1062972118612672548) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 9445498659048394145812) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574514024582) (lf 3359067) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 133602945179827) (lf 7600842277067709333544) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644899552838074382) (lf 1062965524495695952) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735783) (lf 1044925280483213348) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677893641) (lf 13087604776) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558569) (lf 113261777895476) (lf 35737953558569) (lf 35737953558569)) (node (lf 778329) (lf 7674692286165279014920) (lf 778329) (lf 778329)) (node (lf 134706483601589) (lf 9445615764733333897258) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30239724216359) (lf 112159850332176) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 1004400582565707784) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 127550328602636) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 8707908141265799938108) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138823) (lf 70927023808625) (lf 9445804936808404729936) (lf 1138823)) (node (lf 1384489) (lf 86871619387416) (lf 1384489) (lf 1384489)) (node (lf 4362592313) (lf 122608163454988) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 1071986461069115404) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3424565) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 25841409253391) (lf 1144019866924613660) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 116009885696042) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 9002857866071852417044) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114358941237384) (lf 3375481) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325524332597) (lf 9371810772940340330536) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843418185) (lf 74770548883464) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 9003074047650059616292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946378261) (lf 1335420) (lf 1946378261) (lf 1946378261)) (node (lf 12819341483) (lf 900825486912454720) (lf 12819341483) (lf 12819341483)) (node (lf 1630359) (lf 81367618715660) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 8560172053591711318066) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 3825541129) (lf 810731504132325400) (lf 3825541129) (lf 3825541129)) (node (lf 17181450428) (lf 950349691261059092) (lf 17181450428) (lf 17181450428)) (node (lf 15906709733) (lf 8707664921597154050062) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000833945388945089052676) (lf 3375433) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071952929991475342) (lf 6715371534432717832222) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13893197963) (lf 122608163455032) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 6936723459416915230756) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 139649252048936) (lf 134702859460757) (lf 134702859460757)) (node (lf 941365585509941392) (lf 8707601867903835865096) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303419363561) (lf 8707709970787567370278) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080612377) (lf 1143993478645252112) (lf 2080612377) (lf 2080612377)) (node (lf 1126004373065187482) (lf 139651399532616) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1117012018828214424) (lf 1044925280483049484) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 141303956300021) (lf 1098981670956531768) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 11208302727) (lf 3227925) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981793255562) (lf 139648178307096) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117111747289221) (lf 950357388916310052) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 8707601874500905631764) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124972175) (lf 3244369) (lf 113810124972175) (lf 113810124972175)) (node (lf 532497) (lf 109961766567966) (lf 532497) (lf 532497)) (node (lf 8707854109071898132676) (lf 1098994320172548156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957302001868) (lf 7010564478907416199204) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 3691241495) (lf 10939990040) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 9372026949020989390894) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007239381) (lf 7231925392399170682888) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662515) (lf 1153014971685601322) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 7527082309176361648144) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1098971775351734284) (lf 2056415) (lf 2056415)) (node (lf 17114816747) (lf 1153051255569743928) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 84122371432583) (lf 3522847) (lf 84122371432583) (lf 84122371432583)) (node (lf 892941) (lf 819754091852234780) (lf 892941) (lf 892941)) (node (lf 1646665) (lf 1153044111160246308) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 7674647256766074994708) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1140973577) (lf 3228003) (lf 1140973577) (lf 1140973577)) (node (lf 12282388627) (lf 7084360464600666636328) (lf 12282388627) (lf 12282388627)) (node (lf 114912858267791) (lf 1099005866588143720) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735727) (lf 1153011673150717988) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84628054252196339615170568) (lf 12080930868) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136297) (lf 136351522422836) (lf 66524279136297) (lf 66524279136297)) (node (lf 974931) (lf 9445579717244617195528) (lf 974931) (lf 974931)) (node (lf 134705544077493) (lf 8781713122063677227050) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88859811120682653817520134) (lf 116557896908816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117047) (lf 950373879711924232) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832795852) (lf 882808885621522444) (lf 14832795852) (lf 14832795852)) (node (lf 115457138711704186634747998) (lf 9003074060844199149628) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204363) (lf 70926889590849) (lf 9445804950002544263272) (lf 1204363)) (node (lf 57727112241189) (lf 92369177608216) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362575929) (lf 134154579509260) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 1153055653616320524) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3522871) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 1080976068271767580) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 950367284923760682) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579047833768) (lf 9445588731040941719572) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 7822338313941447966760) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716465226540220432) (lf 1098953083653816328) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8657969263) (lf 6936741474914936373286) (lf 8657969263) (lf 8657969263))) (node (node (lf 33537050976269) (lf 684626310076760080) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685041819) (lf 116561118134336) (lf 12685041819) (lf 12685041819)) (node (lf 5973385289) (lf 1062930883167813644) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968363702) (lf 8707908135768241799218) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 819738703387082776) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 122605479067668) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 8707709957593427836942) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750411) (lf 3244363) (lf 25840603750411) (lf 25840603750411)) (node (lf 532527) (lf 6641611579735509680158) (lf 532527) (lf 532527)) (node (lf 59928551661581) (lf 129756532932664) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501035) (lf 8781397866791225835556) (lf 8389501035) (lf 8389501035))) (node (node (lf 117108257235077) (lf 3473791) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098981675319574676) (lf 7084369475098456277038) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 696403) (lf 6936723444023752441864) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 8781713119864653971494) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4362330137) (lf 7526983229984559317008) (lf 4362330137) (lf 4362330137)) (node (lf 1548349) (lf 13691224140) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 846767993437601804) (lf 680011) (lf 680011)) (node (lf 141303956283609) (lf 1098982770468175928) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 13355835527) (lf 3490073) (lf 13355835527) (lf 13355835527)) (node (lf 892971) (lf 819747494782369820) (lf 892971) (lf 892971)) (node (lf 8412670170696942895236) (lf 950362886474530852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 6936723450620822208532) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 3473749) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161132302352) (lf 9150539910550412492830) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1062970472097464516) (lf 1044951124778221630) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856700463) (lf 8707664933691781955620) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282175639) (lf 1335324) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161174) (lf 9150404814656219037748) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134705007206549) (lf 8781451894593591590920) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867093) (lf 8707709972986590625834) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99517145063557) (lf 7527091316375616405520) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823350956063) (lf 139654620758136) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 855781789896425484) (lf 1728667) (lf 1728667)) (node (lf 70926889558125) (lf 7674728343549600366652) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 110512261111943) (lf 3260711) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068532865973654683660) (lf 1116991671687872540) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 57729796874309) (lf 122606687027238) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 9445534687845413175316) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361882121) (lf 3228009) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286643) (lf 7527091329569755938856) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405532684431) (lf 1071986468652433516) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407411798191) (lf 8707709969688055742500) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 972861642219094152) (lf 12885426211) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023605) (lf 1080962874937835572) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777875) (lf 8707800026287440527368) (lf 1777875) (lf 1777875)) (node (lf 9150688575524852891828) (lf 9445831937515448074282) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 127005338443943) (lf 9664692240) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292335) (lf 116008006303756) (lf 12819292335) (lf 12819292335)) (node (lf 1827023) (lf 1071960072789655564) (lf 1827023) (lf 1827023)) (node (lf 115457101795695841518534718) (lf 9445669818923978719294) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155655) (lf 9445881521099197104318) (lf 9445831951809099235396) (lf 155655)) (node (lf 127005875364007) (lf 819738698689249304) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 116009617113100) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1153029265336860684) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3244337) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468971) (lf 918839882200645660) (lf 7449468971) (lf 7449468971)) (node (lf 99135164195684672269221896) (lf 1044951123167608870) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 1071938082557067284) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957257) (lf 3342703) (lf 5435957257) (lf 5435957257)) (node (lf 33538661834773) (lf 7379562412976084877352) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092016033906830) (lf 1153055659186454644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 9002893903664964468772) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269787) (lf 13826023502) (lf 1269787) (lf 1269787)) (node (lf 66524816023577) (lf 116560447045686) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 9445831918823750402056) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 1062947375842525234) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7158066364012550996100) (lf 141304358904001) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 8855220865286147522584) (lf 57728185999399) (lf 57728185999399)) (node (lf 1056833) (lf 116008006647822) (lf 1056833) (lf 1056833)) (node (lf 8929278100447367282850) (lf 8707601871202370748430) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3350935) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746027) (lf 16107044892) (lf 131404458746027) (lf 131404458746027)) (node (lf 1663051) (lf 116010422566962) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8781713109969049321492) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995749) (lf 116559507521576) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858284177) (lf 7674512142180183867400) (lf 114912858284177) (lf 114912858284177)) (node (lf 8657969257) (lf 936839987327336486) (lf 8657969257) (lf 8657969257))) (node (node (lf 87421577519247) (lf 810727101253779472) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819259547) (lf 139650862661696) (lf 12819259547) (lf 12819259547)) (node (lf 8120901657) (lf 765702099425329164) (lf 8120901657) (lf 8120901657)) (node (lf 70926621024313) (lf 9003074055346641010738) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 1105927) (lf 3326217) (lf 1105927) (lf 1105927)) (node (lf 1044928033423917192) (lf 112160387203096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 97926681115943859833552900) (lf 1062965520469164052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 6125057704176870785044) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 3490125) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583686697) (lf 810734802667208734) (lf 7583686697) (lf 7583686697)) (node (lf 114912724082885) (lf 855787288863948860) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 6936741473815424745508) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087250813074) (lf 878294295977984016) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638441930803) (lf 113261375242286) (lf 34638441930803) (lf 34638441930803)) (node (lf 1744981) (lf 6567806576947399835656) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837136) (lf 7231925411090868355114) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 4362280977) (lf 6420223621556246741008) (lf 4362280977) (lf 4362280977)) (node (lf 68723839311901) (lf 13825441870) (lf 68723839311901) (lf 68723839311901)) (node (lf 104576584825608356753915930) (lf 846770192460890124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153058410315284696) (lf 1098992666072973368) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 22541666230281) (lf 3490077) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315365931) (lf 1080956277062172700) (lf 7315365931) (lf 7315365931)) (node (lf 13893181639) (lf 1044951123033391140) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 8560054943508725055508) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842263877932630150) (lf 3424599) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289920812058490978322) (lf 139648580960286) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 100948774286038799349235726) (lf 1153044112905076798) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 855774093315080228) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282159239) (lf 878307491728326696) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813353) (lf 109963242962996) (lf 31339772813353) (lf 31339772813353)) (node (lf 9002984002601856041108) (lf 1098953083654176776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 112434528969722038816768052) (lf 9002866885365735079978) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8412526037914533249156) (lf 105562780467216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11732417495893667069982) (lf 950349690455752712) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820749) (lf 1153019369732063244) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 8707800054874742849596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1204357) (lf 70927023841401) (lf 8781713142954398154832) (lf 1204357)) (node (lf 8486285992611741450374) (lf 10200776728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551768223) (lf 14160429068) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876163) (lf 1062977062656868364) (lf 1876163) (lf 1876163))) (node (node (lf 110512261243017) (lf 3227955) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228243471) (lf 1080969471201902620) (lf 4228243471) (lf 4228243471)) (node (lf 128106595147913) (lf 1098994318696153126) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 7231970434992514236436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114358941237384) (lf 3506545) (lf 114358941237384) (lf 114358941237384)) (node (lf 64324987412501) (lf 8855301938875533361192) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523155985) (lf 738665108095467528) (lf 44535523155985) (lf 44535523155985)) (node (lf 9372026984762097385646) (lf 9003056033251550101540) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302683) (lf 16107724912) (lf 1302683) (lf 1302683)) (node (lf 94300641436780481776877592) (lf 139650191573046) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 2023647) (lf 738671705165299724) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 9002857882564526833714) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630585349) (lf 141304291786944) (lf 4630585349) (lf 4630585349)) (node (lf 7046766629) (lf 7379508360984463310872) (lf 7046766629) (lf 7046766629)) (node (lf 140750441922748) (lf 1062965520066510862) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 6936741461720796839950) (lf 7047258181) (lf 7047258181))) (node (node (lf 1946296333) (lf 3260741) (lf 1946296333) (lf 1946296333)) (node (lf 131403384938639) (lf 131949717749788) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 1062972119552196658) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 6272640672762163413028) (lf 16846282987) (lf 16846282987))) (node (node (lf 83417800140907063963435012) (lf 3473789) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573461) (lf 131952670539816) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579089) (lf 738665109437841416) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107241) (lf 1098969576328593446) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999903581552459918) (lf 1080943082922541072) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16845791403) (lf 116561655005256) (lf 16845791403) (lf 16845791403)) (node (lf 16711885001) (lf 855774093314916364) (lf 16711885001) (lf 16711885001)) (node (lf 113643491687329514818043960) (lf 936852081955274808) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4765048839) (lf 3260687) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 131951596797976) (lf 11745452171) (lf 11745452171)) (node (lf 125908377215173) (lf 1004393987374891044) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 6936714443421567451156) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 3457359) (lf 96216999387271) (lf 96216999387271)) (node (lf 532521) (lf 9371765731446508404766) (lf 532521) (lf 532521)) (node (lf 130306155323589) (lf 1062965523153518652) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152652) (lf 9445498667844487168036) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1237015) (lf 107212584484888) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 11677958190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 7674611221371986198536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 846770192461004842) (lf 7852679219) (lf 7852679219))) (node (node (lf 417827) (lf 9150341744470226436112) (lf 417827) (lf 417827)) (node (lf 8389107741) (lf 139652204838996) (lf 8389107741) (lf 8389107741)) (node (lf 2056413) (lf 1044928579017981964) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 1153049056546455608) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79791760605864921497911300) (lf 3440927) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 892965) (lf 864786790262095900) (lf 892965) (lf 892965)) (node (lf 13893165191) (lf 1071972720797663268) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820872) (lf 801722101290909716) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 95668786282536) (lf 12148170899) (lf 12148170899)) (node (lf 131405666967755) (lf 1071972723750453328) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 1062939679261130788) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3825410069) (lf 819750794189783086) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 116560312827956) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 8560136001704948105224) (lf 729159) (lf 729159)) (node (lf 136905641205973) (lf 8560226092389193351210) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88858040197222780681601030) (lf 8855355968876922372112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114341567) (lf 116007603994632) (lf 17114341567) (lf 17114341567)) (node (lf 6241755165) (lf 129749620293644) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792886373586534460) (lf 8781695117560772362300) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1204359) (lf 70927023808577) (lf 8781713156148537688168) (lf 1204359)) (node (lf 2751782949) (lf 6715371531134182948888) (lf 2751782949) (lf 2751782949)) (node (lf 532543) (lf 116011630624780) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1099008059235991564) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793297612932) (lf 3359031) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049810471) (lf 13422362652) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 122606955462698) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063144) (lf 9445579723841686962196) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13959831688) (lf 3408249) (lf 13959831688) (lf 13959831688)) (node (lf 31339638464533) (lf 7822320299542938452008) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 846751500762972168) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211053) (lf 9445795905419894161444) (lf 7584211053) (lf 7584211053))) (node (node (lf 1946329101) (lf 1597564) (lf 1946329101) (lf 1946329101)) (node (lf 12819341467) (lf 112163071557696) (lf 12819341467) (lf 12819341467)) (node (lf 2023575) (lf 846758097832804364) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 8707746006181656166450) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 7046897705) (lf 7084369463003828371480) (lf 7046897705) (lf 7046897705)) (node (lf 565315) (lf 950350790772703252) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 8781451897892126474254) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3408201) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 7600815249972386922526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8634004080183119200394) (lf 116011227922488) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 7674593222366639472676) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 1144006672785571880) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080978823360118928) (lf 9445471630853560107016) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192074449) (lf 9445579733737291612198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080612369) (lf 6715326490739862650896) (lf 2080612369) (lf 2080612369)) (node (lf 1126004373065121946) (lf 116561923440716) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 778333) (lf 1062939679260966924) (lf 778333) (lf 778333)) (node (lf 136905775554793) (lf 1153024867290284088) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 13355786375) (lf 13355786375)) (node (lf 352293) (lf 864777994168942620) (lf 352293) (lf 352293)) (node (lf 8412670172896167502018) (lf 1004400584444756004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 8781388850795878055956) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198713999) (lf 3375445) (lf 113811198713999) (lf 113811198713999)) (node (lf 925761) (lf 112160789856286) (lf 925761) (lf 925761)) (node (lf 990906280989769924) (lf 1099000917242314812) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 7231925407792333471780) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 13087473688) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322663) (lf 7084369478396991160372) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 7674647250169005228040) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 7231970447087142141994) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1466531) (lf 98965710602256) (lf 1466531) (lf 1466531)) (node (lf 35738356211743) (lf 16107143280) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 1153014971685486604) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 1153055653616320568) (lf 2089211) (lf 2089211)))) (node (node (node (lf 92918464454791) (lf 3293473) (lf 92918464454791) (lf 92918464454791)) (node (lf 4093943821) (lf 864790088797028380) (lf 4093943821) (lf 4093943821)) (node (lf 57729259987013) (lf 950352991003951142) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 8560090972305744085012) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 139279) (lf 3309923) (lf 139279) (lf 139279)) (node (lf 16308953267) (lf 98967321215016) (lf 16308953267) (lf 16308953267)) (node (lf 131405666967695) (lf 1153049062116687976) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191861423) (lf 7231970443788607258660) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84122774184073) (lf 13087703092) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136281) (lf 12080611380) (lf 66524279136281) (lf 66524279136281)) (node (lf 974919) (lf 7674701293364533772296) (lf 974919) (lf 974919)) (node (lf 1117027414004498644) (lf 9003074050948594499626) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88859811120685952352403462) (lf 9150539902853831098384) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691307167) (lf 1004417075240370184) (lf 106115691307167) (lf 106115691307167)) (node (lf 778319) (lf 936852081955274764) (lf 778319) (lf 778319)) (node (lf 115457138711704186634616894) (lf 9445795918614033694780) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1335435) (lf 70926889525313) (lf 9445804952201567518828) (lf 1335435)) (node (lf 3825541159) (lf 9150341748868272947224) (lf 3825541159) (lf 3825541159)) (node (lf 532541) (lf 140751649374220) (lf 532541) (lf 532541)) (node (lf 1925283) (lf 6936642382528994508814) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3178809) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904807) (lf 1117004865827602460) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560226109437932765320) (lf 950373881993625642) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052578913616040) (lf 8707745989688981749780) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299813) (lf 112161460944936) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858317001) (lf 6936615357632695353352) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584211025) (lf 801731996895559718) (lf 7584211025) (lf 7584211025))) (node (node (lf 85837127663780156267462668) (lf 6420151563962208682000) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16845873331) (lf 954868682440998976) (lf 16845873331) (lf 16845873331)) (node (lf 8120901717) (lf 1071938082556772364) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 8781695112063214223410) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 7822284261949826400280) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663171) (lf 950362885400789012) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 8781496933888400261134) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 3375437) (lf 43433863667727) (lf 43433863667727)) (node (lf 385041) (lf 95668115193886) (lf 385041) (lf 385041)) (node (lf 100344827939109294114947140) (lf 129757338239032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 9002758795676143108132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136316053) (lf 3506559) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 100067235512366) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1745107) (lf 7010510420318724866056) (lf 1745107) (lf 1745107)) (node (lf 141303419347153) (lf 9003074048749571244070) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 4362330129) (lf 86871082516496) (lf 4362330129) (lf 4362330129)) (node (lf 4362575925) (lf 139651667968076) (lf 4362575925) (lf 4362575925)) (node (lf 1007699) (lf 1044926379994693644) (lf 1007699) (lf 1007699)) (node (lf 136905641238745) (lf 1153025966801928248) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11208417415) (lf 3522841) (lf 11208417415) (lf 11208417415)) (node (lf 4093992997) (lf 864783491727163420) (lf 4093992997) (lf 4093992997)) (node (lf 8412670172895966150788) (lf 1004406082002976804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 6567806583544469602324) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955783) (lf 3490133) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 954849990743326750) (lf 1466419) (lf 1466419)) (node (lf 1062970472298815684) (lf 1062965523287736382) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826438324303) (lf 8781451909986754379812) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546515) (lf 548892) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 819754096549871668) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704470204565) (lf 846751500763332616) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867061) (lf 8781496949281563050026) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229469349) (lf 100065222246416) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638307647519) (lf 17046683772) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056395) (lf 882803388063301644) (lf 2056395) (lf 2056395)) (node (lf 70926889558077) (lf 8560172059089269456956) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 84122371432581) (lf 3309863) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 98964368424988) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 950362886608748582) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915945) (lf 846758097833099284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 139277) (lf 3309929) (lf 139277) (lf 139277)) (node (lf 31339638579237) (lf 7600878305864728363048) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297862) (lf 1099008065611399276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 8781496945983028166692) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118757524684948) (lf 12886237248) (lf 118757524684948) (lf 118757524684948)) (node (lf 31339638497305) (lf 105565330604086) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827033) (lf 8781587002582412951560) (lf 1827033) (lf 1827033)) (node (lf 1103514964915290292) (lf 846774590507515954) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100616656707719) (lf 139647641436176) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 116008409006092) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 1098981670956531724) (lf 2089183) (lf 2089183)) (node (lf 141304358887615) (lf 9003074061943710777406) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9445881518900173848766) (lf 8707908152260916215888) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 864774695634042904) (lf 127005338427527) (lf 127005338427527)) (node (lf 105015642808479) (lf 116009885581324) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892581) (lf 1062963868517138444) (lf 1892581) (lf 1892581))) (node (node (lf 92919001391241) (lf 3309873) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228243495) (lf 927847081589604380) (lf 4228243495) (lf 4228243495)) (node (lf 99135754527527676485877768) (lf 1044957720237375526) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 1098959680723943444) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 663569) (lf 3408241) (lf 663569) (lf 663569)) (node (lf 64325524299827) (lf 7600923341861002149928) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 1153055659991761012) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 9002947946860493013028) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080612379) (lf 14228414548) (lf 2080612379) (lf 2080612379)) (node (lf 66524279021593) (lf 131953610063926) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 846754799297871884) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 1098976173398360114) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1089541) (lf 141303956250817) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 9150368770466037219352) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197744829) (lf 122605076414478) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 6936723447322287325198) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3547567) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 16643981340) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231115) (lf 950362887414054962) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 9003074038853966594068) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460787) (lf 8855392010868080934952) (lf 134702859460787) (lf 134702859460787)) (node (lf 132505178595473) (lf 8707529810309797806088) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584161873) (lf 1044926379994841126) (lf 7584161873) (lf 7584161873))) (node (node (lf 105014032031887) (lf 819734300642738192) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819194011) (lf 1080969472007602240) (lf 12819194011) (lf 12819194011)) (node (lf 14564368585) (lf 801730896981164044) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445950943320) (lf 9445795913116475555890) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 1006706695) (lf 1006706695)) (node (lf 127554691580040) (lf 113259898847256) (lf 127554691580040) (lf 127554691580040)) (node (lf 117111747322053) (lf 1062972117538930708) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 6272631656766815633428) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3359055) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362461201) (lf 7527091324072197799966) (lf 4362461201) (lf 4362461201)) (node (lf 130306155323595) (lf 950363987596787772) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823949) (lf 7010528450110397169700) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230218758660702340) (lf 878307490117713936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772796967) (lf 116559910174766) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 6936741458422261956616) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731804368) (lf 8560090984400371990570) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1297071879068254224) (lf 7084306408210998558736) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 4094074909) (lf 131955623329876) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 855777391849848844) (lf 1827037) (lf 1827037)) (node (lf 1121531563521933528) (lf 1062977062656868408) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 40133852274697) (lf 3522845) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315218445) (lf 1116985074618007580) (lf 7315218445) (lf 7315218445)) (node (lf 15503794375) (lf 1044957720103157796) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 8707628896098669903892) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842271574581174410) (lf 3473751) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11289920813158002606098) (lf 1116979577328959518) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100949364644900102929465358) (lf 1062965523690389572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 882795691481956388) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6715326495144419672198) (lf 900827139132686376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 112162266251316) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 1152996279987929096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 7674728333653995716650) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1026919682161262724) (lf 7527172381168909221904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575607) (lf 1004392885984198664) (lf 12953575607) (lf 12953575607)) (node (lf 8389369941) (lf 103358120001548) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 8781587031169715273788) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1335429) (lf 70927023841393) (lf 9003074071839315427408) (lf 1335429)) (node (lf 8486322021408760414342) (lf 83571205439512) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371810785588483047582) (lf 14965735436) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876131) (lf 1099005860212703244) (lf 1876131) (lf 1876131))) (node (node (lf 6198790635083801870468) (lf 3277107) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449600047) (lf 1116998268757737500) (lf 7449600047) (lf 7449600047)) (node (lf 128107132035269) (lf 1153037514224697382) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 8560136008302017871892) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114358941237384) (lf 3277173) (lf 114358941237384) (lf 114358941237384)) (node (lf 33538930286629) (lf 9150449844055423057960) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434569) (lf 765686706262343688) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372022478413690945710) (lf 9445777891021384646692) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269907) (lf 16644333688) (lf 1269907) (lf 1269907)) (node (lf 94300641436780481642561560) (lf 1144014369366966326) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1826967) (lf 765693303332175884) (lf 1826967) (lf 1826967)) (node (lf 16712130743) (lf 8707718984583891894322) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1409392645) (lf 141303889133760) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 98966247473176) (lf 31338833158153) (lf 31338833158153)) (node (lf 140750441922748) (lf 1071979316391034894) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 8707628892800135020558) (lf 7047258149) (lf 7047258149))) (node (node (lf 5167521805) (lf 3293509) (lf 5167521805) (lf 5167521805)) (node (lf 855780147877691534) (lf 136347764326428) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758980235) (lf 1098994319501459506) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 6567788577942053109796) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 136350717116456) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178546321) (lf 7674584199774221926408) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363565) (lf 1153012772662345766) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 999903581552427150) (lf 1116971880478375952) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 855787295240175770) (lf 136352864600136) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14564270233) (lf 882795691481792524) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445145505848) (lf 1044938474622779448) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 136349643374616) (lf 15772016811) (lf 15772016811)) (node (lf 117111478853765) (lf 950352990869733412) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 7010501419716539875348) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431687) (lf 3490127) (lf 113809185431687) (lf 113809185431687)) (node (lf 335889) (lf 105563719991326) (lf 335889) (lf 335889)) (node (lf 130306960662733) (lf 1062972120223285308) (lf 130306960662733) (lf 130306960662733)) (node (lf 131957302051020) (lf 801730897383931940) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 2080579607) (lf 878294296514854936) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 139649654702126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974708232082422267924) (lf 8560054936911655288840) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 1062942977796014122) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 9371702673355143708688) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 9150666041026793046100) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 1062942977795899404) (lf 1810587) (lf 1810587)) (node (lf 8523849851) (lf 1071986461069115448) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 79791760605869320014209030) (lf 3473695) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 499725) (lf 11677319196) (lf 499725) (lf 499725)) (node (lf 15503777927) (lf 1098994318561935396) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820840) (lf 6936777493816350752788) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 8855220874082240544808) (lf 16308936883) (lf 16308936883)) (node (lf 114912858300559) (lf 1062977069569114216) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058031) (lf 1071946878650089508) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759285257) (lf 11678277678) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 8855392017465150701620) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 8707709954294892953608) (lf 974937) (lf 974937)) (node (lf 136905641205941) (lf 8707800044979138199594) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88859811120685952419553314) (lf 9150503874056812068880) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691372719) (lf 122604673761288) (lf 106115691372719) (lf 106115691372719)) (node (lf 8389369885) (lf 134148203675660) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 9445777904215524180028) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335431) (lf 70927023743041) (lf 9003074085033454960744) (lf 1335431)) (node (lf 31338833174565) (lf 7084306412609045069848) (lf 31338833174565) (lf 31338833174565)) (node (lf 8657575999) (lf 127557509644300) (lf 8657575999) (lf 8657575999)) (node (lf 1892515) (lf 1153051255569743884) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793767399558) (lf 3424567) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61027123585067) (lf 109959484866588) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035209) (lf 950362886877184042) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 8707718968091217477652) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 109962437656616) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418129) (lf 936823494652559368) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 9003083054849314373668) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4093878293) (lf 17046986878) (lf 4093878293) (lf 4093878293)) (node (lf 16845889725) (lf 9150503900445091135552) (lf 16845889725) (lf 16845889725)) (node (lf 9076798002143725928598) (lf 882786895388639244) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783927) (lf 8560226096787239862322) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 100065759117336) (lf 7046766601) (lf 7046766601)) (node (lf 614467) (lf 950352989795991572) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1071934784022183950) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 3424585) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176664227982) (lf 92369580261406) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679437) (lf 127557509644344) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 8560036937906308562980) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 3408255) (lf 117110136283283) (lf 117110136283283)) (node (lf 846776247694688404) (lf 7822230230848925761582) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1080978823360086160) (lf 6272640657369000624136) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419363537) (lf 9445588740936546369574) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 4362330141) (lf 7084261372214724771856) (lf 4362330141) (lf 4362330141)) (node (lf 1126003272882405530) (lf 131955086458956) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 761939) (lf 1098968476816801804) (lf 761939) (lf 761939)) (node (lf 141303956300009) (lf 1062953972912341048) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 10134610055) (lf 3375385) (lf 10134610055) (lf 10134610055)) (node (lf 499755) (lf 10603446300) (lf 499755) (lf 499755)) (node (lf 7822338331541218279556) (lf 116009483042852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 9002749779680795328532) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 3391829) (lf 96217938911371) (lf 96217938911371)) (node (lf 925713) (lf 113260301500446) (lf 925713) (lf 925713)) (node (lf 1062963875027697860) (lf 1153037515701092412) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826572574799) (lf 7674647265562168016932) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671562903) (lf 107215269134364) (lf 10671562903) (lf 10671562903)) (node (lf 855784546461073558) (lf 7527091336166825705524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704738771093) (lf 8560090965708674318344) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 7674692304856976687146) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 9150395787665754980368) (lf 1351717) (lf 1351717)) (node (lf 69823350956087) (lf 139654083887216) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 97860293378060) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 8707718990081450033212) (lf 2056435) (lf 2056435)))) (node (node (node (lf 92919001325703) (lf 3162407) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315169293) (lf 954862082686615580) (lf 7315169293) (lf 7315169293)) (node (lf 40136939708425) (lf 950357389050527782) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 8707664924895688933396) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957263) (lf 3178857) (lf 5435957263) (lf 5435957263)) (node (lf 8929043885775664726162) (lf 7084369471799921393704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 113813078204559) (lf 1153049062921994344) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 7674692301558441803812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119307280490633) (lf 12215148598) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542185) (lf 139650057355316) (lf 35737953542185) (lf 35737953542185)) (node (lf 974871) (lf 7674728314962298044424) (lf 974871) (lf 974871)) (node (lf 1117027414004498612) (lf 9445795908718429044778) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 100617059377319) (lf 131951059927056) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117039) (lf 1044951121154342920) (lf 140200686117039) (lf 140200686117039)) (node (lf 1040479) (lf 1044938474622779404) (lf 1040479) (lf 1040479)) (node (lf 115457138711704186097745982) (lf 9445804925813288452156) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1597579) (lf 70926621089857) (lf 9445831973799331790956) (lf 1597579)) (node (lf 2751782921) (lf 756688308603781144) (lf 2751782921) (lf 2751782921)) (node (lf 8657575997) (lf 140752454680588) (lf 8657575997) (lf 8657575997)) (node (lf 1990851) (lf 8707529813608332689422) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3277113) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 13825064988) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 1044951123436044330) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 9002947938064399990804) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 3539321) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 7822347321140702724136) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178595533) (lf 7674485120582419595272) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584194665) (lf 8707664934791293583398) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302559) (lf 7526956208386795044880) (lf 1302559) (lf 1302559)) (node (lf 12684976283) (lf 131954281152576) (lf 12684976283) (lf 12684976283)) (node (lf 5973385241) (lf 1098959680723648524) (lf 5973385241) (lf 5973385241)) (node (lf 70926621122665) (lf 9003056040948131495986) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 105563317338136) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 1004410478975811604) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 9445579720543152078862) (lf 15906676901) (lf 15906676901))) (node (node (lf 81604190059559036492267526) (lf 3391821) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 925743) (lf 7822230222052832739358) (lf 925743) (lf 925743)) (node (lf 100344237589254090412032012) (lf 130856849883192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389533805) (lf 9445480653445977653284) (lf 8389533805) (lf 8389533805))) (node (node (lf 117110136283269) (lf 3539327) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 9150404811357684154414) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728707) (lf 7674593206973476683784) (lf 1728707) (lf 1728707)) (node (lf 141303419314385) (lf 9445795906519405789222) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1946361873) (lf 8855148803294062952464) (lf 1946361873) (lf 1946361873)) (node (lf 35738221977629) (lf 116562057658446) (lf 35738221977629) (lf 35738221977629)) (node (lf 1007691) (lf 1062940778772611084) (lf 1007691) (lf 1007691)) (node (lf 141303956185305) (lf 1098986069003108408) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 13356032135) (lf 3375389) (lf 13356032135) (lf 13356032135)) (node (lf 2885984269) (lf 900812289282998300) (lf 2885984269) (lf 2885984269)) (node (lf 1630279) (lf 950363985986175012) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 765693304271880212) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198828687) (lf 3539285) (lf 113811198828687) (lf 113811198828687)) (node (lf 11289650596080848748562) (lf 131951999451166) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1695823) (lf 1071979319612260414) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 9002812838871671652388) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282159251) (lf 1597468) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220062870) (lf 105565196386356) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002018649834406084) (lf 936823494652919816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528305913909) (lf 9002857878166480322602) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 810740302977712260) (lf 9150404794865009737744) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216672815) (lf 1117024657305698416) (lf 69823216672815) (lf 69823216672815)) (node (lf 1663131) (lf 1044932977064558604) (lf 1663131) (lf 1663131)) (node (lf 70926889492541) (lf 8707746011679214305340) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 92918464454789) (lf 3326247) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468903) (lf 12214255644) (lf 3154468903) (lf 3154468903)) (node (lf 57729259970569) (lf 1004406082137194534) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 855765297222058004) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5435957261) (lf 3342697) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579221) (lf 100066832859176) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191291231262545068174) (lf 1099008066416705644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452463) (lf 9002857874867945439268) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972861642219094152) (lf 13087801408) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279119913) (lf 9150449851752004452406) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777863) (lf 9002947931467330224136) (lf 1777863) (lf 1777863)) (node (lf 1117027413064843444) (lf 855781789896474674) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 127005875314855) (lf 1116971880747565072) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325175) (lf 122605478772748) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 1153024867290284044) (lf 1826975) (lf 1826975)) (node (lf 140204578824383) (lf 9003083069142965534782) (lf 140204578824383) (lf 140204578824383)))))))
set_option maxRecDepth 524288 in
private def p35129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140a86dc78f0f89436631c81e0a1ab17fc86a506f8bfe0fc4837804f035d41be2ff83f1216641bc0c48024a1af16342ca90d587d62902815c0d5205521ce4538872912f246444b485992322162869c78d0f121892868c929124e1fa2867c6f109f943363e987d10c49432e2a087d10ea943262fe87d5080a2022863c53d0be2158a862c53d0ac5157e223855ea18718cc36540998a7a157a04bc09700120262840c6812101430637c86ff0c4942fe3b4876f0c4942f617483aea1770fe421650b98dca1bac31250b78b6205f285ac6d90fed42ce2ff83f102c606aa858c5b120fd42be0c580c50351226e453889aa15b16b434587c8a113422446b50ab8d56094a854c9351265429e3458748a0f30f1483c50a58f1e058c851c2e906b542862fb878707ae1fd284fc18d0bfe29041d9815d02c60bda84ec5f70f0e0f843fa509b849e18921b0c20506c142663c383d72119425e4948926a12b24ac848854ca12723643f389191255122624488d7125222d2848c91911b1423e1fe8163148142362fb87cf102241e43fa908b924e42264948936a10f1f543c585fd10460fb4401508582ae05f2841c64f100142063c585fd0cee18943e986e5100141fe0ad817ca0fb14f43b686af0c4921c6478887090c324a4430507b82b61e5c1ad5079902241de3e787e6a0eb055c52050738ee241c62d487c4a0df062c0d5506d8be2111c2b0506b80da21de43b8921107d197e32f865d0b2d41a63588706a0cf1f54832c79710051f2e0e8865f0f95216e478885aa0c7164c24d505d8c661a5282cc6330d99413e0018d2f209e35341cc82691ad535ee32a8d7aa0ab18ec368504b8b5a165a6bec5b102fd137632d86b109ba08426bdc059042135de2ca817e9aeb19043bb4d5f81c234fe02b85969a4b193c3834d1f8f1e345e2d686910f8d2fd60d083e4915f23bc4574bf388ce128247dc469004923ce2d38596911318d434b4885807e15740a447cb80be083a3e1c7c30b021f2a434c885122223ea429c6a50d95212e0c8818f004921264918848908f0fcc38348319062001a419c29f00b2094c308821085bf063c1d941f58c7e1b2a001c8f3000635ac1378d1683071c643374003888a3494001802f1a2d000e83180031a2d04c682c82da800711146928d7b042621a40e782591a9a1aac0c18d7f06624174368905504a612dc6aa827d0726073408c8d75000604c40788d1f054e0a7c6be8d3f0c9a0d2c8254131888a34941988869032a04c2001c1cd04fa000c04e8d1f054e0a7c6be8d3f0c9a0d2c16f81f4826304640e680b30262211c2a288330efa22243a582e4888b073c01e832f03cd060e12c8d4d039e1aac4348bf317ea11140f383251aaa357c3b28d770da213442648182826304c405988531222212a454c4d10992178a3b2c4350ec9111612c8d4d10d2010482a8d771aaa10d43188547039a1d3408c82e5111220cc42888a9026202c42224d7b90d2073c4ff8d77086a23cc0f181e1004e00f468b8d2504b209cc1378d4d1af635ac82a86ab066235546bf8d5f0ecb1b4431885470ec9418e6bd82731a2d1d9625b8765088921764908888907b20f442e490f8bba1362456c7bf0f6e165a22ec43908b9215602f8596906f193c34a476582321d340e688a9115a20cc41b888910aa243c171876506ea04ba830c0590419417e4908876a0bb073c00581e711e7345c31f82731af521a64348d551abe0be40e782ff060234946bf803d0c86079a27dc43b00b613ec32c847090d30be40e788691a4a00f40f3863f1af6096c13888f31a99416e35386a90bc5416643b89211105415e0b2835e90d3413c4348d4ca0ab345c13788f2a0a7073c321875303ce003417b50518f721dda827c2591a2d4136004800b041a1844129488f906e223a825c1ef05bf401416f5049887201043228458a08f10e4020864508b5401643c888b9246222a002c1cd044a0d1c00244a38b560602002c4a3000a0b8a26ec01304a5135e26e85cb09ad3efe25784d89b0b16bc25049ff839e010432281e290d321a46af48f3873235aa434c31105fe35ac1cc8d54906b20d447986048da7028c35882528d9f1b3c30486d28397072c025829303e103a649a886881cf039c00980e893eb275c4fa876313fd35266c2847f1f7e1e948024d3d8092192c0f84d379a7a34dc1438d489a7b09fc1408d3ca08b091c12086390d25410e05485e29b0b36146b3879f1ac936163d287a31b0922e632d86a50e1d1a7648588b88d371a74303869aa0830a8481fc6b10e1140f63598252a0771c9c3918fc6a0730edc81bc7d90fae189281ac18b004940ce23384690421128e32581f2893b128c2bf849c8d5f1abc35685e2a06316bc0bf46758b5e0602339c92911ad180633a86010ce540be46c891910c512fe25384be919f12cc282483b9076233a816c13d02fd40ae2fd84650956147427f502988ca140a813c7d510091c362fe87970faa202415383b48e171c34308870aa04b16c40c04b6190e223c449e48d18d6a178a0c1c39f0742178a0bcc1830b0605e21d8c8ab124623421d7c3b10bc20eba5adc2ad042129060c681aa947316442c0808d093d16d62d283750f5515ae29d856b0b6a15321b6ca3906da2dfc1b38b609473290451c836314610db61bc836d16b5408e30e8609007a079a810c11f05ed) (ReplayFast.packedGroup 6 0x127422f843f117619cc2a45181803605028bfc7030a01237646e854889f31abc27c84b4a25f0dd4897517d895e13528bdc46109c945e631d86ca926b12b42f1416582ca24d28bbc7cf0fc545d60d685950bc220228b9d0e909c5230e220912d097a230c46d4d6382d6358a486c4e921d21fda41dc4e30e5620ec486517182ba00928b7c78322db1f3c3fa516b831a06a288fd11f093d355640587c29a5f355417e8d2ea2d312ac27e477f8db613a23bcc77f0c161de28b3c15d024145960fb835ea0af07f482b5161a2c21e9a8b1c0410c8a079a8b0c5750905450625384e2a2770ba41ab511f8b221f1a86ec4ab09fd433e36c83df0ff142be0fb8356a103131c2f1507d8f9e42d283cc78f0f8d41362328498a05b00dc01d856080ab01542cb4d3d88a202625adc03d0ac924d60af80248ecb0c043b249298ece41f2491c5ab215d24862d89140923316bc89d49178f0e447a46bc81311ad242e4109080920b148c86749038bf64372480c5ef20f120ce0e9883289bb074c26e48ff844e34f247ac1d3209923c62d5902c83db07240f648ef83a22d6a173c1cd05cd0b8e0e682e285c3073417042e5839a0b920f8c1c903e107be0e481ee888710d4221454f8a76153a272c5f509c9153629d854c8a9314ec2a445518a7615423fac5f70fe9068e2fc81a28fef17dc3fb47f38bee1fca3fdc5f70ff513ae2fa84ea89d317d427444e38bea138a273c5f509cd238e47888e290cb23c443248ab924622aa461c90b11852206485888091cb246447248ed9232245a449c9191125239e49488e6917f24a445f4891925222422e2c9350b892296452890491d7229447f48b1914a22c243ac8ef10e9213e477884e908723bc42148a19206228244fc903113d20c6490883091d32484480460591ea18122e2c8eb0b89239e47685c48af3239c2bc48e591ca15e2471c8e90af122ee4718578895322ec25441f3839207ca828c63520a1157e2d385f10abd44ce0ab81aa8ff317dc3fc45b58f0a16d2841c5fd210541862d891329267148c4994d7b83a235ea829c1d120c1413e1959052a067074481950418cb6410281ec1d32079409e2fe9026919f17ec46741e7839e079a0f2c1cf03c9115621c845488b710e422d47558a821d52090c543024107860e781e083c7073c0f141df839e077a107c1d1041d08460e88210841b0744106420b83a2082a104c1d10411159e29e85668ac314f42b045658a7a159225ac43d0969115e21c845688b310e422c44ff8bf613fa238c43b08e1094e0e982528a0317ec28044fd8bf613f2281c5fb0a0514162fd8504901317f440448018bfa2002402c5fd100934be0018d2e9aab413c6aa42f783aa0bda810c1d52041457e0ad9024835f17fc0d741a98bfe06a20d5c5ff0355200e2fe8802900f17f4403511187fa4442865c791219545760aa817a836317fc0d8515b88ce165a8acc4650a4a12828abd095004945560689153831a10040d6c5ff0359454687787aaa29f05441a750838f2a420a8a6c59502f9452e68a8dbb044e37da857c17d030204d487a50958bfe42ba46ec43f09352366246859691831d8c84a454b8112130e0ab86748333166c29d85ef0d7a11048a5854b11ba23644788919125e23043f481990985452e2f78197032a1fa42619149925e231647888c4a12b14ec2f783cb2129451e890892ea28b18e434b514382b605fa84ac7e7025642528a0c78b0f8a1f243b49080a27f16943ad813f21ee1eb289ec0c50196009209fc5a50bde04fa89dc52f011205ec89cc593094144de3c1880d0f9e17bc1e5875d0e1a1f9a89ac9150f4d436609e9104a053073c86c48b7824605f2453c919116d219e453886692671bd481449118f5e244c49a85f712661fd2446c911111944ce3c787c8a2630dcc897c7850f5d41962ff840b20c940a62ff80df205144b629d854aa24f073c19c48398672449c19d4007800e23bc41c511987fe4462895c6330c4944a62978746a0cf17f48335127807a078a867c465219d44960448114a247164c0bd512191e22372463c935118d42ae0e990aaa23f0f7c493511d8a761674095875f0bd215322afc53d0abd41b629e906c9213242c484511b8b0616543e2511985d241ea369c7970da6432283ac4050bfa41d288bc5ff20e929062ff8a40a22b055c2ff81a9030205f4062813321e9249e0f5834e8ac714f42b1470d8f560d661ac89268da71f541ff818d22220ed438686d2a22716942f7853b024e1d6c2a690fda1ee1eaa09fc53b024e43f209bc13f026e0092888c5ff02c606340d8510f8b2616441ad510d8956178a885c13500494426379882e91af179c46b4359925224521abc3570b2a0d62883c86511e224ba46bc7cf0f0614ec2ce875b11ad44160ad91038b5605f2880c5cd0b9e0eca87fc53b21fb1d6c2a6506787fe419a87dc3ff214543e6044867491af153446b88dd125223c448a8937125e1e9c3f987130fc543de3398914a1eb01f40398024a11f17fc847506f830205f401b906ea1e71e0c84650f18f9e427244ac93511291be637c90eaa1df42a448950ed88c2238649a88e10af143ae3c887950c4943a649d88cd92162332873c59d0bde14ec3ad87e7032e1532872c15721a9438e2ff84051481158e09e8562a1c3168433287aea16b17dc1f190b4a1bf15042f150dd8a4e)) (q (ReplayFast.packedGroup 6 0x85c1178d409b67358410c8f2684eb08b411082371a51099e1338ef904d637da133c26f04d236ca131c26304ce37141308daa84cf099c76242639bf23bec12f8f5a84bb097413182751d9109766e7825d1b694c76005801b02854c6e01c93198c7e078a98bcde70f4a37fa98ac2a104154c4e32181e0a6233bdc1358df4a61f02c405689da9d8b09dc762530d84e63d8a985c2591bad4c26765825b1e254c1e6db82731e254c166dc82731e294c0e94a8a36a6030bf476652ff836a2b0297ec08325f701dc0124ec19d82096c12a8eda9f43006c0a44ec19e9209b47604f9f9f3e3e8476f83191c913e8618b83151cf13e7e7c38e6d06423b3a7c1cf831f123ea43d18fa09f074bec7cf87a11f054bee3d2879f1f0d4be612c82551b4d4bde6e0826b1d814bd631f81e0a5e717b4058819c91df196c47752698d1e49a2472c5bb11c94bc601e8566a5df198c95b52ed807a01042b052eb8c2a186c38452e980fe0452943c447250d2da635f86c116d14b9e33c86ef0e8d4b962dd84e2a5c716fc27152e1835e177c2c98504a5bf1d4c96ec63b0eed4b5604c92d521894b6e2f88566a5b31ddc3208560a5af431404c811f25ab00fc0a052d38b9a173c1da50ef901a1f3c3d590ef0fe54b4644182daa59f12cc012506d8b4e41b2966c121004942ee41290baa2e71b7c23084a722e61fea89ec15d22794b2e3198244a27b44f40b0c15d035e06b40b09034a59343ac40352c7818e033401252c580fe01d401252c3a19a1be640186f910094b063ea83ed104a200a95fc3eb085d4af61f5818d07654aee0c681aca5730f7c59c52b78b06164c24f52b58a561272959c46d019e13fa958c26d1d8d4a1e045928682bb06240ae81aaa55f0c1c1a652ad8a5e0452955caa9101a2aaa8b3c18922cd4aa60ae90d4a54f1eac1ac87eca54b20345e552a38366293a950c67100da4a7e42188fca53b06242f1529b89ea14d294cc4a709cd4a5e0588d94a52b06fc4ee5293837e27ca8b8c16122e14a4606881ac8333144c0cc528f87ea03440d7520fa41e1eba876c5f521d944fe3c2913ea51b037c0d6519b817a466c0d1528b9c3609ac78c52898d861fa2943c68f0a5e12725c7c7850f062e3a942c75d0eb62db2940d28104aa09ac1348dc4a5034a046d2826f1d894a0e12a826d04d23d6a940c25904ae36aa48fc25504d6374a3d6c11b02cd194e01e856b8c86079a23ac53b08ea235446f867311c220f448a817308f21eb22a7c03f08b911de06a811288eb14ec2b5854f08ee05cc42b883d11c2247c23a447788ee11fc47089130f5912562ce85a51491122e24a848b0b2d194632986510b2d12262898488a4ff167c2cd8a42a4fb18fc0f3527b946e2b240dc89dc9a0f1d7c2f291b89a07340c3f08d06a4f311048965147a28e41da4ecc75f13b149de3ae92758f9e45443fa52738f061e145c65271979220345e6526f8016094a3f5c92b0fd549b61e486c31fe5226e44d893ea4d716743ad85e7237149a623285230941499e046815b0ce949963798806a4c70f9c1e782e9220149863789168a4bf1bcc402414b8f1e48f20a2c14b001a051292ec75b0f55496e2d692598d16126292bc65504214956296810ea4a70bd4174877ca4a3002c048524f87de10aa461c59b1185493636c87f8906b028c01244a9906a12a2419c0a31065492e06f8504a4931f3c46052478d620a8412952458d5607d28cdd19b09d146ee3ae91baa487190c3ba524187da48fe379902688eb11d43d6523d904e42b291dc3e9085548e637884fca46f0fdc3818806a46b193c86652338b2a06c282bc1f720ae0d5c1798024a463193c31a8624a45f028c129522d83ee090a915c63b24531a94312522783ee091a302c605115e110a912c2e90faa0eca911c2ad0e11488634887c8a43f093c1da521d8dfa1bdc312521b8c7a116290cc595100503660c580d90351485e2388596a42b04ac74a52138a9243de87b87a6a4231e9c907c8e3123948360a990f10f0e239449c520b8c261dda904c4af09b5481e3a88776a40b0da43d552038faa2022900c591094147fe23284fca3fb056c0c051fba12a248a81fc2a7207d47e60468178a3ef01dc0ac8d7ca3eb129c2e251f38f121d526bbc5811aed47c62968748a3df16c48a691e8a3db177c26c51eb88c245028f4c5b123cf1a343e451e5810e09228f1c0cf0049478634687c281b7116c31e84d881af035c06d802491df016447751df8cd644c28eec8210f161f228edc08702f147663c58800a3af021c0c051d585ea1d52891c57f2245474e3c3916ca3a31a2431251cf8c8a11728e6c5950301472e0ab8180a39302f40d151c78cc61e9a8e2c4650a69470e35286cca383014c12151bf887e1d5c04c51bd881606aa8ddc3810f55122622085e5091244b28dcd0fd0a9946de0a8836702e546d68a387e2a36717dc0a8878711c624f43f951b189c643a43f951afa05a09228d6c595035546ae2f381290ec615328d4c5dd09b5469e0ff87990cc146963cb840b1011468e031849ea343013c048519790321f3c3c19196a33f10148cec7d51005466e466886ea3331f3c3f951978dae1fca8cac5910f91464e2568624a3231e4c1758754a31f16fc3f9518d849a0ed28c5c4b10dce13f28c4c5a5070244da8c3c7cf0f061fca8c2d09d21de16d28c1c53b0942) (q (ReplayFast.packedGroup 6 0x43a494c53f182b6475a977c59d0eb615243d8843f25dd4596204879702b645929f7c15900f205ea9f6c401148145463c183db2119106e3ad859d0f060f6c9f6916f083645429f6c7830bca1d6c84653eb8bd6110487e52798bca49e281dc1c5135506f650981bd13413f0681d8fc0a1df1e0c87744898b361222490c82112414e560db9394a19f1e1c867522587fe489283ec80f20f944be2d2912e992b190464a4c7b8f9e31ea98ac65b262946f60b191bca357167c8d549058bfa241226ec2a109b9194e19a8652a7d30bbc86552e38dae4b8c3fb52cf8f061fd2281c5030a0211b496751d185d207740ed91d0900b1e543c890cd21722012479c53d11e543f63ad90fd0a9113e62f180a509f143ee3cb90fa8e1b1e0c3869076a7cf0d0419b87530ee94f960ab8181212a43d29f1c82708654f867d883011fe54f7e0438696a1271d8c849854ca7bb24dc84b87e2a7b724dc84b9076a7b3183430d86caa7af10e430f860d0b56158404c813d0eed40260ba8596a00f401c38a9008a7ab3e7c74382fd1cad4f4e3838504a78314bc9e053d187d210a29e7d2b70ce94f364af81b512954f2e3468246a79306fc4af53c7874e178a9e2c25504da3d3a9e1c1291d0d4e663cb9398a78310e421d80890b5e126a9dfc52727754ef66f6825b1b854eee21e843b2471496e21c843b24b54ee62d48560a76f16c429f843b0f1e4e660ad8596a72f0fcc83d53558c4a4d2c4c8935512fe205c4cc878b0bfa25fc29f843b272e16c42cb815711fd4e5e4aa81c112bd23fe47f895ea70325549bcc1b312bd4d56312934b13222654407908713314d2e40c8994a3a30d5c0fe81ff109640dc1d944b3819212cc27f51b590424762850d1c30d921a9c40042758bce46d42a6422f84ea08ba65fc1f707f60d7a64ac55d08b531ee40890a08fdb100c8ce47e58cfa47422dcc7e50b721fb2613d355197e0a2c142829118f632549a58c26a6ab4de46138283051232549aa8c7aa6f323bc63d827f192a4cfe05186b1267d4db61f490aa8fb71f6c9d453638dde1ba43124cf7899a41223edc7db18b24e5c62c938113ca4de40da8a8a8fb731642c7857d0fb64e640f147db8b1a15f431f86430c724db43e287db16224d8c67b5399807a4e62617cadf0dae2b5a2e8c5d10b8e125c24984d4816f02dc61753b58012002c07553818b1e15f48eb4b35a7022cd29d9c6b70c4923fe0db89628393072447f53b180a6023a9d6c61104a5330e0db8ae4996707045094c59996631642108c0e98b3104421093af084a09ac6618c5906624eb29d7c27319794eb62c685fd0afa20ac41687390f8d4eae32a820aa7534e9c609826918054e9e135826f18b94e9619987c499ef330c11a8cf6a74718e411f93a0a6db16342fe857d26d94e8601c81e2a72308f49c848e991d223da9cfc65b041d4e76571939b8366294265cc3ef0851321e6438c7b044232e2643c21d046a321a9ccc17d272f4de45459395836628fa9c9c655041d32ce20e842119654e169c28ba2989b4e4c626822918f54e4e10e821518b14e4632a938f80a6083a9c6c3e708514d8e5d1936317b14e2e32d820aa7130164104538785de1d529c2c5fd270a2f5c2fe881d17494e164078811173d2d4e5a9880f16914e0e19583b2a6ff20445a74cd5901a2d2a63fcc5d042a31fa5f7c03701252f9e7ff8bef1ffe084c62c821d0466313466a8be697df084c10a8229045631ec66a8bee9a07014c1064cff80a6082266ac0530fbf195410647db8fbe335466c87db199d1f7e68187df0fba33fa581c5fb0bfa2c0c9bf8af0a7032cc44068b2ea6ff17ec2fe8b030db62c8a581c6d90dae2baa55cc0ef008e01aa559cab315720f745814ab387c60f7c559537d8f721dd29bdc4730a614de62ff8acea6ef070c4de5375837a06dc4d55373836e298a9b8c50916414d2e14f934aa6df01249ab536d8f8e20aa9b5c65b04194da61a481eea6cf205c40e8bdca6cb01240f953638bfa20549b0c81b17b94d7e02780eaa6bb1c643248670a6b7016415480ea8537012c14d9356a6b3193c2fd85fd0d4a1cb438253578c9a07c24dbc9b7036626a29aac5fb0bfa1ac432d870ea6a71cdc38553518f921f1433b90bea64b1dc4992534f91d621fa9a6c65b20a54d2e2fd85ff01464d2602c80ea9fff319c65c822d18b13de62d887c898cf08a411a8c669ecb3bc41168fca85030a047ff82851ec90a06140828f1ef14d1e2d685b101294d1619c855d066d4d0e051829f04a5488e352865b0e6213d49114459a092116401d8248a6831244824533f854e094a99ec8b1108939b699e8e6d06363b3a99ec3050606392a948c3f525214cee36f87f6a6731d4c17b4f819ce63a0477483091f0139ce99c8e73062a3b5a99cc2fd05fe394299bd337062a0bfc76d53379dda0c247c246ed8dda11ac27e53358be212ac28f86c726671144269516f901a45ba998c4930c6e00ec22d53258b6204f486393250ac9447e2d6911ea65f2e9490ccacf21c6101490c532d8c6618ec3e0532b823a028401253298b5601f409d817aa64f1a243e353258f1e056c3e3817f1f8700ec31b849308b13f067e1871f1f814c8e355863f0d994c863338665162d4c7e0f583df1e454a8e1bf836907022852762cae125462a9a6d9c367171108be1178eeb1d6e088c698422f9b66) (ReplayFast.packedGroup 6 0x4dd42d0859d15422a6454a8891888e022495a4415836e1054555441b86f60f6c93b441588ee06dc554841b082a1d741bd81bb036e1e745508a7f141a167444887aa88374dd403781b703762a6420d852d082a1d741bd879d14fe283444887ab0f52168433194ba91230f0420889151122425c2dc826d05760c8c53781230f61106e1bd841b0eba10443ce882f2965106e9ba806f036e2a643ce8411105e1054a5c85ab07821d741bd81b70bf229fc552878507aa054c20d8ffb294a1ea487093730cc62a5404394bd888e12727fdc915212e16e41648a6f0e46100c7fd441b8be20dec28385210a562a7c20d8a94a9671de47ea441b8b421994230841b241e24ac2de85b7253110563ae837b0f3a52cc3bc8414a9671e74a5954bb952a111c044849ca96b16ac9f854af8c4a1b14256824f0d6d52ae3bc85dd0b9a481c228863b09a5503683394ab105d454612683b889e313c42cb4d758ac235d4862406f80de11de0db8a7880df28a42f5875d0782454403781b715550ade297874880df28a4037879d033e06dc0dd9401141a52cc53f878508ee0adc54a940d0b2a43e2a06c41111ba2f0615d8a6e856f054c1ea87850eba0dec2f585f90b421eac489891501d2225484b834f253207a42e185bd0346238405a828908c229bc5e08403056d11de1e0875d06f617ac35e94af281a19949538925152a0b2438c87270ada231c0448a6f228211dc54f54b3836e06ec50685ab033e5004208879727e22374a5993728f63453446e441b8cca168447687b10aea4382037d4b500de1e743bc81b7155229e41bd841b0eb606dc2ce8aab152a4fac3c2841514fd1a76289869c80df01bca5cc1b7296f06ec506406f80de52d60db8aa080df28a40db8a79036e067ca5a83c106f61d6c2f2859d0b5e500453f80890f0a01bc953852f0d7a2a92a5ac41b036e1e7493384111556298c3ea83ff0f2e4424a59c2c114dd28a60db8aa8870b0dbc1bd8385145152c63979202a94b0dfca52469d8bca1104332869ca95f0f04a044bc197821bc43798b4497832f043818b48a4d3023493454ada2c24a145ba54ab90561cdca54c79707fe480a34ec5a10d3910561ff84151f75529e0469030a42717ac1e19288a2c30be4942875f1795236e2ce92128d3b152446d86730d3a24548b054a58cce1ea225ac6b5096948fe81b85e2a37f0f6c8b74bd1880648fa5bdccd304e233f25b7cbd116de2dea47dc43b11f52d561c0837516a944ee0fb913a90930e641584841909221023d8c8ed114e1ec48df8482a9471e5c2048808a9431e5c2049264a93f07dc12045718ae2239aa4ec7971001526e3478742a93304a4849549784aa3c023d5c78506de1eaaa4ac6330d25524e1ed83d517195246a488b4905b22bb2a48c2c105922cb2a47c75b0fcd523615d8aeca9171e544045109900644244044007800e21f2237c46f0cc152263cb88dc8db7142c05e86daa90f198c3328b910a4a169c232948581161282a41c60f290318843bb547f822a13d4085520b8c0e482a736ce6d1dc63df41848e7ca8fb183430f8776a8f74adc0bd4bd196de1d7c5e85479842211ac32d8504a8ef185430f879b280551d61208d7b04914f4e30a843b0c3610f49e9547386d22e2a8dcc59d237151c65c683dd169d51be14e8242a55b013c07051cf81124ab222bc041239d115622b8455209200ec31b8248a8db1cc4400546b87020dd45ae5469a1061a52a33c03d03c911de2928476a8cb00f493e54638c660922a30c3e705ed517e776945d84d637b2a2dc2090416017432f54599fa21c7c7e5545787c60f8459e4d63a88e358aa2ac43308520fb44145453886610a41f98828a8a3047c1d9544f8b3a43faa26c63f03c911a62c0858306b501ee234807b093d512e30486190eed510e3e79442a893182430c8774a88f05b40b88d26a85f50bc517837f14353f3e7e387191f9d4cde99b8e831ca60bf473b54458f2e201aa21d3dd22dd51062be85e2a87f07dc157543d8ea6505a6b1cd631d0550ee2ce85a1175950e633990fea48320949205435879250d4a1951e38192478aa1bc825086150d60ec892b11260c8aa19c6c3079216e2a18c64303c949de3c19276a85f0e041c38af48b6b0dd43c288ed112e16d41a6875705ba0ceaa16cf6104d23b32479c5fb08ca23caa15c3ed204d50a649290a921e102460488248a84f1de4743542588ce19828e0c82520cd02468e08090a2ef1d6c3619176a8470fb48ce54218d8602bc260541f904a0fb4215541d87f220a28e2c49f238a1272a0dc63d0a9d48163c29204a833014c04954178c861ddaa0ac5010a0a119429c50438bfa1f5482183b496df1d6c3ae8b6ea827481c3bb82f5076550460e78336a81f16042c18cbea81b0f043ae940906b21ea294cc3c10eba1f9a36dc6db2531502e004800b01c150263ae86bd0b7144ee1fd913aa80f19e434290cca80b3d3c3d18f74a80710ec29f8596a2bb16ac09a915ca8034dd452b53ff85da4fea9fec57b0b1205ea984d30904da09547ba53fb82aa04828a6c581229901860ac8060a7f3366c1368d8ca7ef07540e8835ca61b096498653f5884210747da4d078842105420e8faa91bb100c3f69109240501c609e91da80df16743af8d070f56048c48a817b0ce6164c46e400180de000403847a98f5215bc3d853f38ff2)))) (q (q (ReplayFast.packedGroup 6 0x19cc48a841521fa2c2a7e6c12d0b7a49ac448890909c616743ad8d79122a24dc88c82e9174a1e0c8b787a707a60f8c3358357168207dc5854d798ce6425c88c8ba50f9e439a448c44f0a5a138c2de859d0eb6179c09685f9011216bc4488b7d02a61e14503d1830cc61e9c0bc8915024650e2448c47909c51b6e3d389150ce6425c35f90ff032e16e22dec12d09c62e6c227812d0f3a16f436d926b0bde22445c885a1140e2d7c5be8b9f0eba0f2c1b487850d7e4a9a503c79d105e521409680710d3653145cf93211f99224693585ef0f3a113c36d85bd105e16ac09690d927e22e442d08b5f16161d741e5837f0e1a1ec68338ba48db714ac36d45bd889e04b43ce85f90a5a224436d926b0bde2e442d087b116be2df43ae83cb06d244dc0a98785240a2e944898915212e1f9c2de88e108be118444ad26117311ec6096844f11221e7429686db17221684a428071027a2c2c5be94c529961e1448988952152249c8788b410f622e9236dd06d027604f436d4891889e14b43ce85ab025a43640ad93f1265249ac2f786db121216844488b5f16160f2c1bf870d174a1e5c46e82b9168122463ae8b5e8db7157c44886db0c6a5202484c12d1721236e959884a8db716ac2f8906d088e022409a849b11f612bc216469da94a245484b9408890b0dfc89b445588c21424242444fa90a04b43ce85f9089e28fc9358b95173617bc3ad859d08aa2e7c34e8b91011216bc46d8b7d0f0a43e40bc85950246235c87f8ba511aa19cc46e88c7122a2d043d386db0cc645645cc48db8eb62e7c34e8b9108f3056c87c4455889e04b45cd859d0eb614ec93585ef172a521451f85f912122df40a9878508aa14bc04485af2306198c3d388db122610fc470845f093511563c28b9b0b3a1d6c29d8b95172211049f5854911b60da41b988d50cc62d7c58588e123b6021c23c824908aa0cd46bc4909825a521451f815b121243e45c849098b3a1d6c93585ef025a521451f879d088215243399091122a24ac4848b5f118210543e78b0b174a021ca068114921344648bb8ba489c752140969395140d113ea42812d0f3a113c51f926b172a2d7c2d583cb0eba24244178b9f2812249449588c7215223b4a528b0b27e22df41b490f1240a1ea45d2856d290e2e6428584a70db6138c5a086d51233100c8134909825a113c5af875d290a28fc5ca890916fa246448a9097286542861588d77856a246e02c820e92331d7490285a1299d24263ae926b079617bc0969485147e16ac29e879d02b64fc4585890912262454463909720ee1f9c5d285bf0bfa1e5c1ff88dd0b2e480c5a0845f0daa1bc45cc80bd09d524261bf875d082a1ea45c886631232048ca1a4569a2ba0092227d485025a1e74a5f882f24d64e5403890d9172a2e7ca628b0b16fa1af43338785089e244c48d88952152242449390f116822e9420190270daa1c0c395850b1731113e9359395027a04b45ca94bf173e521486c94c500e22c2c5be93ff0cce1af44be897f0b5617bc0c3879d105e17e48ef91310f522e442b4875701124fbc86285651aee448c2e6844d089e00948508ba50f9e43c449b88e7094e2e6429284b2a1434284a349018a97f5214096879d24d64e5403890d9027a53145858b7d0f0a4ffca5f891323be533e8e78b90a97f2df4585897d12fe225485490f1174a52fc493c15307ba249aa65d1df22622e443318918a99318f431d8098a98b28fc5be807106e62c2aa5fcb4111ba1bcc20187951aee01cc87a820f049a0ac2a4cc63d0d9552160d9926aa41f16941ba8785241d4dce2c885810d1e5212977c063022949ae0968a8aa1bb148486e525d8c221b2a8dfc153034543f60438114882b0dfc20a5089a2de422420d50938d7e3fca69fc5e7212528a61f9843092bb1ae413993bc8eff11843bf495987924dca418c5e729311eae0ec8ee2885b14ac22384d487ab0f4c1dd8428869f016c69f434d905210b2096c035145101be2ce925c806b4dd401a91bf126e19cc0dd81b700de2834096813d297d04b68df893911da24dc84b86730f06476c5318383025a29fc8ef8a950b5e02240bd834d153241b455085e725dd0d363e79212825b436483f8aa10b324972026c07d02f100d6a5c94c5037606dc03782f908221e742fc819f2802257c4ad8a7f12b22574555878506de0f540a994c9154214ec2ce85e70eb649ac87e87ab024600d448991db112a2384531834f069a01340f5811914de04b49ff88dd10a235dc418809b21e953260db94cb1532054c1ea836f0f0a067ca00806f08221e74038813d20da298c54a91df122622541a781eb2991532e2f5836f0f0a06dc0cf9401083a532c550859d0eb64fac93590fd254e2a54091843f0d7a16bc0448aa5299b448c297849aa99706dc0cf940100de10443ce8071027a298c16094c98f6229ba8efc5a123bd531e2968114a98b52e40db8aab223201ba9ffc18f27fd036e06d84d4a987020ca60c13902f152fe091841b154152ee29684d6a2131e5c2049108a9671dcc228c4510acd528e3b58754a89f164c0c053738d7e16e295ac08b0229010e227902d25da010a532c2c114c947ae28491ea9ff74304a51447783ee1e5c204835e80df01bc23b441b8bce513a037c06f1451105633587a880df52e41bd806f0eba06dc20a91bf083624e447687a90cc6) (ReplayFast.packedGroup 6 0x4dde32a93758f96083c02e85969f1b25fc4ca881b132139e65a68b4b10362d0252ad16b081d0c7e38d87290e42403201ac81b00690c6e18d9375151606d44f2431b86364ddc567431ba8022952182c0130016024a181c30506363e3418e83031cf10c16ab283051dfe0c347684305860a0c7c76f55659c9239341838e569f1b0c6c737830b1d250c6e190831b06123e32ab1cae115c62034572556194a629444068a4eaabf27f440689fa84cb004c005808e84bb098c12e827904ca3692097c119025d0b8e3a682e2aabb002c0f14603868e180aaadc5e1036153b640894d0a51b18dc34c4b0f87ea4a32533cb0f0382299a971c0d30a4e53b2273d0a9118e1b5c27381a125c523ee0ac80cb0351010e04485af0be2111c836852b0086126c09a917d11f555564d081c3147d39ee73d831506123e2273dce8905fa39ea8e2d555238a14e20dec1bd147d55666b9847f1fc1555e233849e865b0cb481055558b5a14e2aa9c6350f6a1ddaaa8c7190e3e4072aa7cba117a6205c5ed554d973e552e40a881f17ad550eaa18b8a8d3b206434e554982724b1aaa3c1cf03a20902aa2c5ed0bde2eea34ec75d0d39550e40c8b86aa830924121805304215236166948ca6cb10140c6919d204e165499f81b08c07417c42e93650c060b8a99ec62d08fe000499e8442aa7f203440c8bd6aa7b0fe4a1b5539aa7206aaa9dc5b12a7306040be804f006e4caaa9bc03903cb18e40f25535a3b6021c2228240aa67150c29e814899e733d465b87a119e554c62f985e2aa37476c0438445049153b60ab90950352044c0c490f4a8cf0cd4a3348ab808e00a4077806c839318b40e48443115621e29b4d51b29d948ce27c92328ac716ac2b151d187ce474417483af06ae0cdc19c81ff03fa04dc3b9876b04a218928e8c3e723a13ece10e93689f0f3ecc76f8f8d061e3e1a7d9d5311dfe0bf47d9553185f60c0c778552f9f620d1c7c5552d8f1e32faa95c0d12221139e46390a909cd4b662d585f125b2431aa94c4fd0a0211b4070552780260832a92c5b10f89548e3be93b90eed5486025828903e1547e02982390129547677582211d61392e725830d1de1546e136826904d637e2a76d51b04e253b2a8dcdb504de3beaa8cc65f242d0e16208838506d9413628e904c9d573aac7ea83151e31545e08e8140aa2b14f42a0877caa27055c8b555118f0a0dcc493518f8f2e2022273c4e909ce15d48c7550f8b2606a2a86c6330d31542e37a93eeaa13055c0d755078faa20029f2c47f0885445688a818927c954163c5882123d142362b7908caa071ad4129522f8d5648ba921d2430675540631987c6a7ef056c3c793f69ff743347fd47ad80ae1eb269ec76d0b5234f281dc1c12075497e1fb925ea6e714bc9b951d58f26475293cc59b24f1415e1fd905688eb168c23a476580661d928e8c1cf23a145ce2849172a41b17dc906509f89c6427aa7fc747099a1d02a7ec32b29f71d4c3be51958afe4652a7cc6810f8d53de39f873909ad19ee33d846709311c063808504a9eb100c90154f38daa4fbaa78c6430ef953be1e494bea9db09cc6d554eb8f1a1f22a74c76312b1539e28384d6960f1b5c58354e58c72538e01e81e6a9c307ec12354df8cf61f22a6ec6ab0d95536e1c8835ea9b318ec3be44518ad611440f354d78fae1f643f290370f1a1f1aa6ac43d0872136aa69c7e306261fa2a68c7cf0fd1362607c8d88a99f150c2a082f6a5c71fe42ba92e2a9971f3c3fb4917849a02aa1b8c371122d5316290810ea4bf209492f54bf8d7e1fa2a43c5a9218d5216963810e8d0f1a1c3e3548187c64ceaa3dc019003e10ec07084fe96ab209c2154a2b96aa28ac1b48a34a8db164c1af54698b5e51eaa1cc3e322dd50d625780aaa487490c19b541189b6135c2558536a81b3fcc12d8f5ea8131cf4a3653ff83aa50429f7c0d527d7148499ac4ab0a0145a628f9239087645a291cc53d0bf612ac28f86ed247144362fd910ca643114c2b0526b83f6090a930c671088623e645588f8a3ff12ac28e91fea47f100c37c5239a66a48fa86fc625206e437a908c79707e6201a8e6c4ab0a3e48e28c6c6830931460e0c885e2a2ef4b1c08550f7a1ee1532831d06321f1456646f886721fd44c62358596a1ff0f1c97947af8cd60dfc3d74b6196c2068a873c03f09353f36425918d004935e636b8a8686c30fec1b04c95824e1532503c00f00420502402c8051005117631e845c9223047c01e81489213018c12348d7807e3252452c581239921fe452887e912b1e0c4884891807a077a3d8c13327fd010e2d7813b00851e9e17981488db7042c08a80b50a0e13922dec21f26dd138e0ea81d3075d113e06a86f5120504b60968ba3025a17e422785bd0a761d6c2ce84e324d622445cf87a716fa054c3c286db0a4214ac5cc8b9108c2199490846db8b3a1d6c2f387b11722199436d47b18b3a1d6c2f380890b5e281a3d3c12d11222e7c3ce882f24d616f42fc87b10f4e2d7a3d8c12b11ae1ec23d3c4e3025a22445cf85bd0eb649ac23c8b910cca16746bc89150f4e1e0c88c8ba49123113c27185bd0b3a179c29d812d0a5a22444848fcd16fa1e1444a891311aa477c87f8b0b0246476a44ac1530bf242a447090f108be118444a8ba49f9b04b422785bd24d62244484852d09c61d6c7e68b5f223a)) (q (ReplayFast.packedGroup 6 0x586e3c587ecaab70f3c21452eb8f164d2c97590c8a9db0f14a76534b8f1620848cf5283803e0064a8995f901c9483e17b83b88ae326549a585f5232e15c449b8983212e38dc3f391358eb626221acc3730cd63c9a037c35900dd3e7e0a8920e929f586c4a6406580ca253a725cf6104b63fd271bc5f127ad38d629f843b0b562f7a4b3c7e7212e44d2033c40b20ca058caad406580ce01944b34e2b842238aa184c3091f3e0c041858e4a9c5738d471b83471c553b1e9e6896284bb4a0c12e4dc79b8e3b1c12c8dacab1f3e1cb11958f1ef9588e7c383131ef9588641391e899e31c442d886150c1a056c9db93f121f225ac34b89810cd233c2b05c0110c3e18343be960b2c3f446c85b561d8ec64262b0dc1c5128558663b88140a80716a43c79402ac2f1dc49ea55ff8b5615829eac5ab2bfd0c267cf93d505fe0c247785537847e54da3f5c6b90fd5585604081149b8f09ac12a8dc6ac271aac9a15611847a06029b0cbdb26c22e926f5d6110f3e1e84775826b1bd55846b0887a51de209ac6f756119e1a09ac707560f8c761892b06c03d065e077a89cc6750b5e44e2a7ec64329f912a601e81e288c7118423184a8a4ef03d468e51279b5209546e15103901a49da2bcc13d220511562fa84610a76110447085791166233422a4839a24e20e2b05c023029158264069274ac0f00e404a52578482495c124560582ae5712b01d4c30f620092ab7c68d0e9147ae49d88cd23d5479e3c791e68da744440c694a90faa1b4c99f956f07a158063c982f506b555ee413957aabff04f42b255fdaafa0bccac2550981a25422ad9c13d2b6557ee04690248ae31f3c3c1850b094e465c36b91b10ae224daafcc15727d957de06f91528db71e1c3fc445588aa018c36d55f58f9e57ce3c383df22e55466976856a90ab2154a8c529d8a864a72468c8d107713c767968eb106163c72af8c3cf086557be1f48430abdb179caeb432d8ea60cb2abac15b030255d468155eb82b20602af4c78d0cee1f22af3c3ef1a05579619893129e4b1e343c4922a9d6b3ad479282151dd13ad6114821d1d6948ae3a4922b0e8d0dc60a88370abc70fd4218509b87d610c215ad09b05690ed62ff83eb031a178c1da80a904a54f9601693e4abc316a43e455df8e8e577629686d0abb708b479355d98012002c08a810b09ea03aaaebc59b0a9957561f69436a46b1e2c403923510054e2e155938aa47317c491c55d3836a27ca996d32d0da15746319872d0d950a4e023847f00da4a7c30041cb8526012c0e588f9817e213c43e466d8c5a11ec38b844311f219b2a94d52901cd573e2d580988c07046430141f38092192c11381f2ab9b17c497849ed8076486a4d6c9ed016226b2ae5c4b901f6279a4cfc78905ed266e4cd80ad0162267a54ec6190ef927bea2586d0935f26bc05680af153926be4f780b1135d572647c8600ab8f18643684555888a0cc4504877d2a4615549764a09866215aa4cdc99b015e2822ae2c0872049570e4ff8564997f056c65f52218b5a1e3c91055c1901610c2adcd5b924f156fe4138430a5e3010497851bd837e28ba8d2d1bd0bc24692aded1710b2d420e8418698ab771e5c1af46db88c2129c36d4511810e042a274c4610a2213a2486c6df1219508625394208aeb16fc2ba52758eb61e0c93a52898bde0f3494455b991aa231c8f551418f164672874d0e9228156de068913d205a042a8a4d1490fd132562f48c94ab6b1e2c8cf55b38ee2521aad8c6912b3956be288917aab5b16c488a55ab810605faad4c03902f1569e1398d6eab4b1d9c3b690c0ab4716b43e455a182aa42daacfc5df0b9e10b2acec5ad09413c8e77282151e45519e3219466ab3707540e88356ab33203c59853e58c5a4f929a7c18d0faa10141da4f6783e24d3c3374d4d9ece11fc6a6548b84164e2ca455597881a037c40485dd0bc214142c981b0a1e71d7c8dc48e58bce1d6c87944eb90de233443685f908c202f447284eaab2b1e3c2d890610f8a18d4a7d5449811a19d29ccc155026642da5f7c249048e076c0fc8fcc95cf14d42af853695b70bf47d24abf95b62afa56ec15b06be06040be805317dd2b160ab81a895872b6c5614abf957e2b1256dcadd15ce1d8c56d4add8eba1d7c56e4abf8eb62afa5efc5fd27312f3e0ac805496f3181c92e49f5a89245e24ecc9f513b227ca5b7cb6f17be2de43b18bce93b31d6c4ec50a587fa4292825c6970d2a1e3c82555938b3609d2ac8c80f1699563e18e8eceab1b0c1c7c34f7d9efa0c0418b8ed09efb3b8c1858f7cab172af40d98a22ab130f9c81055878b624882ac2c78f06b5560e0ad835aa97f17bc1e694beab03181c108557f879e4e32abed0b122be00dc0a4557b8f1e0f9c0ad835b0b62436c830863524a555e630386550efa1f1a493c365124d466e230919aaaef0fc4214553baa7606baabac3ef08613cde671945b1e6d55ce83285e1237915d62ba84ea926b24d43125539aa725422851c78f214555c602f820c9217242c3e891b480f3056403c8674aadf0ba41dc5501a2f25404365556d8d8e1892ab5c6330f8555a63e7880f0fe518160b181aa886b10d4302556787d2094a403c78b100d559614f865520a54ece29f85410bae17649d9554f973e2e944078ba2aa9b18dc22d554b8d96184434b5401aa9e552caa688131749) (q (ReplayFast.packedGroup 6 0xa648148c4e828f14f42a185890af600f41978146a9b731d4024802901f208cc64b816f00d620fcb1f94db19220bfc30154db8a82150c2c3858929b60bdab1fc233192e0a6462782f9064a180c648563d8e221b3ab1dd05f0b79325e64b826f180d58e62c4857b0301051e0c081468ce3192ca90462f8c5e086c32586708b7b0a2c2de52298c9e48a2af8c6370935341668295f11741072623f81c8a453150429f86332451011e02380f300d958de01b8180853309ac60341ed80960a640f65441987a05bc5f845198af651021d8c44307621462371c87f0dc5030643e884f0181279e23e84b913921a3c4f3563584ae37e29dec27104b637142228d8e92bb25749de82591e9d3b26b1a826b04e6096476456359b4a36d412a8dce9b4b096c1368da4ac3b09ac1398c6895b70c5c56d42758b3e09d2b0ac63b2a294d8630386090e0d34163ce936099e733cc68287a51981582e00c801f01c14d869b095f1101a2e8aae5c47d2b9513de2fd858509ee178aaf8d361102a20445ec558d814603827c3cba30eb62e827bed58d1efa3e1aac7c15b06b95636ac6958ea78f0ea49e35555a07628fc4f281bf151540ee81d95551419449e893826b04b23b0aaf3cb7103b22cb291fc7d5247d072601681c8a67b00b499e4ab980522ae279dc5eb1e7553b62f794ecabc314acb0a55bb82b656eaaa8c7252aa1574635295d0992b167c64a5187901a461aa8fc0392a3d554e3a79552a8f710f4a3d53d3a7a602da25ac0a90969540e05495029a7b17c469e53bba77602da9dfd3bf016d576e14f90530c224d0a2dac1510b6945a62f89168a1ef167487b44518be211423d7c5a10f5d46ee2d291baa08706448215443901a510a94cc81b2531309e13e8c2691871794461547ba8f602da1b0c79906c110b62f8842cab2f0cbc01e8140aa3b195411e95e7272154063c686551ef152de30386130f1a19f4af0877ca14f14a441390a6a8ef08141af542182ae4ca489e51d58fae47529ecd5e52b854d36156934c8d5f0e6c35753d793f606fc55453cd93ee29340df8aa4a37b27548de8a78a793540441453218be24c829e0c21d1e4f3bb41398da89a833e141a58fb69a734f0469c82350466350269cd3c11a7208dc79353c1843a087c1108d609d6f3adc10a821d2a393ade75b82292bb53ade75882351d6d06ae2ff85e30b1206aa54ec609153946b66c682731ca544fe0e9800b003e028c0b04d919b26367c1808d909e771434a104f138072358a720c78f105138a64e58a1b037e298a659ccb31e760a447144cb385160a24720498595b22b8c3ad8ae0930326049ca94b71515260652b8cb3159d25ae1f580d3257515c6381959688eb16c48e5413f829200940ac8922816f04fc4af80b7036e25fa05bc13f12be061c05b879d130a44fc8d68f13279211d44ca899912ea17bc3c187cf0eba0f2c2b887e7131a2494497892b278242a489088ed130243c488e85a10f5e25e44c494b512d54f2609f93cd279202dc89f83cf1e2604fc4af8187130a10a41e983e924ea4f040a98785133225c44c080bd0dbe168427581a2a79302dc3ce913f12f24e061e780110c36187c00f860d07ce498c17493d7075e1dd419c81e32276094a93ac79d079e5152789c3ed1e26556c4ba4f13a34620944c693d9132a0fb405b879d05f21d74a3e82f90022183421481e726121afc1cc8fd115b63c4a8d6c0b7101644d48d1c3ed086144fe9c0813ea26b26544068998907b44d44ca4475a79a04fa0a6c12d063504fe4af927512aa258c05b89850bea26548d68989024e1d6c09f88df107a07044bf85a5087210ec84790d512f2160c0a6878506ea44fc23a81730cc6468c4c051ad92be49d44aa91ad038225fa8d6c0b724ea258c3ce91aca4eb4f244b190e502ae17fc05b879d12fe266440a908f222e25e4a3b83d306de16642d5898924ea26529e4d07512c54bae04c83350ac14a0e194832b0acd46b686a858307d6556c795c4390022008c0a0947d0ac938ae1e78cf187d610a23fcc6df07b21fe24a7c405031a46b446e4941928243224a2d19f12831654871490187d2556a037c75b10361e0c037890091ff0f1484c406580ca25121e0c5e7078102de4c880b71332421c47f897e816f25044b1938112be26543e788ff12fe1fbc4c889850c3618544a7880b104e263438286d7016e25e4b1480e3926e425ca5f40b79282258c4c88985003e006467893b701c602dc4a5494f932210e44a789892c2e265447f897f0fde25044b18991130a186c00f861500323cacb15897101d61c3c05e86df2c66187c0118615003225e417b8e2a9e571fbc4c2861b0c3e188c30a860d131a1c149ec93550dae1afc80e494f91fe25fc4c885452be2582a1e0c3c12c3923fe47f8941a5d63cac4a092830386253a4a0d283128207044a152eb92fe3cac87289552792252a795c991130a186c30a8f2b12fe063487283eb210e42cc9488955133225e44b8870f0dbe0f7c7dc842906ce0f3c4ba4f2b930a264497587ef0c36185400c908f22aa25e44b8870f04221b7c4af81c112aa5814795896aa5d7266497589909e570dac0f58f2aa5d745549755633904e58c61f38430ac5f1e2c4109506ac5b1e2c41087ecac57209caf756298dae1e1c3f956278b2a5882b0cc4390022008c2d485f101325864b12c5f12771) (ReplayFast.packedGroup 6 0xa4462b858503f6469c1e783930732317c6298413068a2cea002c00704b2051c2c285870af604bc002817f005e09bc44f8cd11996200c38c866103f6584c11c809b18524ff4a2080f1052226745138a25021e1cf4af4402f82fe00140978299000e09640a385850b0e09bc44f89ff187a3344665863f10063324017871903c6198401c95db17e230a407c829282ff00140978299000e09640a385db0bb214f42c285870af605fc137889f13fe30f4665863f100633240f18661007223d45f89557053a11fc1d98b150a8e0c920bfc1dd0f3a150429e8775000a04bc1378ccb19621e8c6694005825e001c12c81470bb616142c385890af60cc413980050eca200c17186612c2608e40bf83cf0726060a3b2c76519dd0b8e2ed85850b0e16242bd863f1006078c330803911ea576c0bf829d079e060e0d88980800b09cc2bd812f0662161c3e382990a7a162400289ff1652046431f81e3007205fc1e78a67143904666228cfd0a8e339a002c273066209640a38399025e0a6400382f910a233bc6228cf9195633f465d81190e9a18ac0c188f711fa417c42e884305c600141a18c89106608e46168bf902de2ae2428c1dd0af604bc19885870f8e09640a380070b0a1aac40186612c2608e492286d124aa03f44fc476599fa1e8c65d412f853209640a382f90eca2c041cc8331274609cc2bd858902fe21e429e8c4517f2339c6558cfd197600bc2a3816f025e2864428823b0c06322259fc28b180d2c063b2889f84de2c023b2c63904b2051c2eb85c90d56200c3b286790e7627fc26a86d08ecb0964323d245028d0a6614c821d04e632ec14c821f042a08741098c5726362fb214cc647042609640a38c35113e075c137827313fe31f414c8c8919060e64355863f18ee1d9463c489f8c8e312c1148c788c8f09640a38647113e1954b0e832783a6150429f8326949712dc25c84bb18c631a439d86ab20b1227e323889f18ea319244fc229045a32da323c21304b2051c323880304de227c61b8053053a083c5258b0184e63332525c5870b1225b61cc835a913f09640a386471006227c1398bf8913f09640a38647100608cc445c273197521e62eb853d0b92115c823848f09b1200e0e985410a7e1aac31f86248c8f19543238233046e32da323c6550c8e2fdc11a8bec8c8f084c1c5c60727410c9e355912a851b0a8468141ed844219c2003c1ed000e09ac62b41ed84b2051c0e986b110f2001c17c8c39196e07b465a826f19620e64198933f192632946608c2518f204641a582210ce2401417141ed84b2051c0038393013709bc658400784b2051c35881d30b0e162419381d704de09cc99f887903da0a9412983930746004c04d8c3d199a30a46658ca7149600bc11a81cd023231f41ae8289009619c41a3896d000d07b619385db0bb207b4198938283db09640a381d30d620c9c43c933f04e609bc17c85870af60a3440187c7043a191c0f6838a90f3150429f864f0c7218920f6c64703a6227c5808ccd185a311467e839903da32ac43c811911160b8a580c1d324522c043d18c9f19e52c060e99229193e33d244fcce119ba1e8c9148cda8717161c2c481e906be0be444f838b05aa104c5c3872f19b9191e1a38349198e0e64654438b8b0e16240f4835f043a0be42a0853f16020e2c0ee889d0c4a417c3238c9b2a4230aa44fc21d1862338c209834903da0e2c44f887a9007161c2c48259028e0c9c1378273051a07a41af857b1016108c3e2880319a6331c21587a106922dfa401c5d90b0e202c401857b0f8a0f3c682428da67e075c0e985410a7e161c2c4857b19420e646478c9306b6202c14c8c77190232243e287a1068a48a431f8c850e4a2e1c611828d26c62cfa650c33b18fa0ba426e4c8f8732324c6478c89193f1cbc9224c938b0e16246494c9b850e3eca193c259028e1ac40e985870b124cfc64b8399067a0c9c649c4dd07260d6a193cc9304863adc135961d064e30841448c4a864f312c2a0853f0b0e1624193863b18a60d748bc9363068e2ba264bc26b04de316a649c5410a7e48c2648c6a522f100c6018802f186531d611a8c56864b0cac1928cd28307192411a87a30305313e32d82ab0421292e35c86a5149530de11c8d02980f08741a3864d03dd2fa610e834703dd292e2a0853f03a2196c106862503ba0cf431d8c68853331f46468331189505b62a0853d0c6a4df20a3c299189e051c9d18299189e325c0a38c91194631d45f48c9b193e14f42c3857b19261f1c11a87a3180e32841978c370a8e27cc594808702da292a603c299189e301c31f963e99430a646278147193b00e40f34c918a8214f432183310ef931d607e8c0697d314f414c8c4f208e051c2488c9d0c8a327c01c8c970b0e16242bd8c070202458c0f18a09064a08e40458ca30f8e324c648835d18ea1e8c1a389de828f051c6494a2d89764cf20a3cc072c820a64627916317d203e4b2094db193e0a646278c97028e30dc0b7857b0b1205fc11985851936127c99e847f097628b465083192c2a328ab20d4db193e2fa414c8c4f192e051c61b816f0af616240bf853d0b0a161c1988ca30f8e1e8c52585471936115c82384a1180e1334b1fc2731941536e5f48299189e325c0a38c3702de15ec2c4817f046614f460394db04762864b1f83311946151c4ff8c9aac7f))))) (q (q (q (ReplayFast.packedGroup 6 0x436a434c86905b54b263d28f4ca58709641378f58a46708ec91952b1a5623d841378dd4a563096412b8dfea467195448d5215a46648549c88229042a3cba919cef30466087469a93911d7d48c690a8ef3046634d290ac22b0452359a904d42d04ae525a8d3c43b087a13f405b51a5a34a09bc1388deca34b379c1398fb085bf0bb416f5183887610f405b852709fa4cfc37a950309fd46060518110a2b31d0426e8242a2af06cc56c50db8876401405b4db9a1b609a41378db8a1b737fc1358f009ebf1bd405b93629ba72d1c1f18bcc993332646fe82591ebd326613782571ba5304e6098c9904de3022609c25904ae304a7add0db1eb60964b1a4f5ba1b63d6c1378dcea1b709c4139825b1b8932f686d927c9927324c12a8cbca2930a2478d512b956a29e2892cad90366292286dc03902154026ac58a6ea00b149c27f4ffd95ca06cc5554021801e00840a44fb78256456488e4fb382aa05227d0c1772a6640227c7c015001205227c5c03924f93d9e0d98a529ec706fc4fe4f51807a3b227a5cecf04da3e127a1c0d702c12cde0ef960d009929ae292912494432cdc535812714413c6601c93a30ad61f0a78ac0390472077a72ece5d1cbe3d441868f429cbb397473482ff1e95397618c83011cb93b361808ecb9ba609cc7ba4ec384b63852755c25904b6366a743d27d12b939eea8c80989b133e3c7db83011ff934ce3c7911b06bd349612a825b1e2933e612a826b1ba933d6352872d1a4933be9e28cee99e736dc12c8eca99df3b0c12d8eec997b324c12d8e5298d731ac65e8c0294cf39ec5338e5899db09b46f082fd1bd932f61368cad05fa32f2635d3af19da09cc6354ced85fa09dc65646518cbe194475b4ceb80163e82629c30118a5339e6dc82591d99338e01b814099c30c546014cdd84e63bb266dc2591c8d331e19082551cbd33067558cc1062e0c6472c4cc19d120c847794cbb9f7639fc1908ee4996f18e42224cb5996a3c0c12a8f62996b096c9584cab9f6e09b47724ca99ea609646f84ca5847640a2651d11b2b09328601c81de993f16c486d4c939cce09b47234c8f9d06096c72f4c85990a09b41398d0c990b34cc1358d18990704140798d88906f38041368dac8f2b4c14136826b1c2d1a5684383ed0d2a20dc3ca9202990318e434a46ff8dfe1e54a7a46758caa340c33a4c7987e656ea63bc78b2b4519d60ad915f0cea1a6a63ac79702c60d7c8d2934d035d31b609e817898d31f443a7880898cb1f3c9ed92ce95db2bb455b83e316652ace5598ab695d32cbc598881916592ace53181b5139500be559802f15d1318e2f885a901313186119822b1dd5317e0ab953b2265315e1b49136989717c490448058faa201261cc0872a6a090431c824696c313f427f86d5016a2d843fd45178a2e1af42604c358012076c92b4c33a5fa05e2618c7d5077126de97681de837b0bf41808f18837306f44db8c3103722b3a618c1bd038a26da616c2532a06460a615ca4f03822a9a612c5872465308e41391e11e4a1f22610c7e50f8526de0de89b7037626f2603c2a7009e13d408480e497f30caca1840e58146039243bc06b10ee4dba5fbc2f10ea92fc65a08b49103a2d325f6c5f122192f962d4859696ff02dc38492c30e092cee31f8444898317042e1914909812cae3b990c496530a7c0854b278bba17349994b238fa21f4c86092c8963f06cc5644b1ba7c23e2a55ccab914252c060d98ade95fb57c434d4af190322dc2577c7d10fa642e49644ab5956a2b02575c1b3157306d44d04ab5836628ba558c1bf1379299e77982ff1dc129860da89d49497002c8c04a2782ae23ec8ab4a25887602dc9df960b0de2141250ec1df250128664118430933b06e44d548fd870204a43af8e8691ef53243a088f58c6e18d404c48e983662b8a43cc6290d4219bc47486e090a3012c32582891ecd1d9632190cc8a7f06dc57044e1806a295a22ec41113010cf62d58d7483cb00f40f24325836e2b8a171c63f25950a661fd90a2830721541af412f828a485204dc09b0e2a1c8c676409b99f21c7467540318b0e16241ad402f95e20f845584007874610a2002c00500620a640038259028e09acb0e8c3318da1aac0178633064e04bc630809b0cf21b2a097c3270caa312c29e933117ca03e42de804910fa210c035816f18ad026e31986ab087e292c36585d70b921cec26a8b1c805f09640a380052c3a1aac003826b18da30cc14c81d30bae150429f85850b0e17246328719005e026c0c1862502fe198426a95db025e3084078829115de14b44e2418384d6001412c8147000e0a64b0e802f013631846368c650e3230cc29e863b18de151c59386c7163602c4530412f813631846368c650e321aac0e985d90bae150429f853d0b0a161caed829d0a0a30844048c5f01e204bc312863b18de151c5938b1f165613843f88c630e7a31c2097c5892bb6176c14e81b118be30843558607040a04bc2708c6302fe1b2c29689ca82ff1aac368409b8d5631b40e985db0bb2175c2a0853f0b0a161c2c4863d0c4a1984aed850518420a4404d8205053a202462f81b1025e138463184cd0da104be57e8b2307c22ad204dd5db184214f447a8aeb08ba13842668c62805f09ac0028259028e587464b800707321aac0e985410a7e00bcb07833c805f31b412196131842) (ReplayFast.packedGroup 6 0x29025d6c65b06bd2e161df83c516e9292685f91d5264e189206ecb87103a2e2a06cc0d901ba0092274c0b909d11e4e2fa878506ea199428790e108c2244c7cf88c725c91af624a8b9b0382292224ac49515411a763c9835a892b12548729125092a261c4c48bcb0d3a41945da8bc7170a1af484385b12c562f345a387cf239e2eb4af98bbf0a4e308cad146bd9796439456c81870d7a2f24b2595d523912f1e5e590e515b2061c35e957b23822f248e4964a8d7b439456c83cf2afe525c9e895d5170a2f245a38dd3179a054c8b78939127a225c438951103462c9405a80bd010e2efc29381128d3b2f2c61284950d3a421c35e90e5178e2b645e6963f1709038e3e780e28d7b1a74a6d84948d3b1a7483291650ef22ed45e38bcb17922e145b692850d7a0da43678fd0a2cb49d45e4469d8d3a20a4b18469d892a41945da9119184a2f1c5e58bc916da0f2c34e8b2522ca57628e4d2711795317e9db8c5ea2af01f4a605125ac8627ca745c78b246d12565508a4922ae0facae08494984b2f2c5e38819101e58d229ad4150a6912565248bcb2ba605148e4912507d6063483285f3092a30940df89f325222db45c28b47179a04948c483df1792209c74d4495aba605148e4912520ca2ed494983eb0bda2db45c28bc7168e04941e583670d7a12545e4964f210e3a2c1ef8bcca5274a4c8924c25904a3092ae9c3cf19e24492949c18d25224a4a8e4d08f224946362ee85df07654196832965115422f2c8728ad9030e46345e49087179a203c5e3962b2ba6202c5a38989130e14b48e4868d2b470ae459251c99e4a3de28c6c9891016568cb20918d177e2f1c5d6943b179620345e69067284650ac9208b850f021b545a3815309d60f748e45651979641945508a492ca22f248438bcd101e2f1c0d98ad907d656fab28c80b179620345e6894522ad59363e187890ef946364c3880b2c822f1c2948bcb101a2f341f69423100a16042c884492319590640c8bcaab472f2c405880d10322f345e386f128554196550906521ca2b64ad18bcb0bde59045b6964b179255ec84388272c562e145e68b47036a1e1c3f190f113e61ae449c852d112e55bc4938b24ac972f2c5b683cb0bde439456c879d295a1de4b258b8506d259345a383dd1f760fb45e6942920ed59361f492411f760f845e6564b879617bc8728ad923822f343c19077124a24ac85488ed28722d1c0da89f308f22eb43d7964aac832f2c8728ad9030e0f3c480941f2afe374c5e68b8523a6054c49e81b510e227cc0d1960f8a5a583aad1caa120ca2f1c8728ad91796568c5a396411792421c5e687cf01c641f2b20d5a315424194b208b6d17962f1c8728ad9295a5944aecd4ad17962f1c1f38b4715422db48728ad912b2249449590a911da41f40da94a5179a27cc59294a920f6476c04382f32bb20522ad1caa1179617bc832964116da2f1c8728ad907d259345e490872b462f345c296538d7e1f8ab26d64116da2f2c5e390e515b252b4b269651970a1e141b483cb0bde1afc4ac92a7125650ec47681b50f5227cc331852b011244e2b26d0e515b2256449588ed036a52944f9964b964a503c9f85641978e439456c8bcb2afe2e1493a8bc9210e2f34b1fc7cf01c643c2b1acbcd210e2f22832caa1149259045e5963f211e0fac5c2953d179a38ac0a28b6d024a46245e488272c6a3a6c4f983df20c959065248aa1178e58fc84783eb170a59340a28b6d024a593cb209087179a2f2c1e58e8b07be592ab27ca49211e2e145b68367031a0eec5e585ef0d7e12545e49087179a1f3ca7789252152433cb148b47161e2efa24ac4950f0a52b4953564d9c5658fab25c1bf168e45544f956499f6209b4771564197962a845b683cb2c8141968328b46ac8f0fbcac25645905210cab21c1b515b159065e48aa1149205143bc94ad16da0494749563f9492455c5505635949206fc550560f816a0442afec15d01ae06baaf8c5cd0bba13529efc08927bd56ee06392c4a0cb14b4068811095df102c5779064ab47056cafe558ba42a3ada3bfc0bd0efd55b61f98a18922f12bc0c880c7122d54ee362956caa6b14a404695b0aa430feca69551d8c72190c3e3550f8a0a02da3d3c03d0f4d536e1f394d382b6428cafe549b8a52526aa4bc3cf27c53c9679287c28f570d943d5544d8dbe461aa16c78b10114f862ca85830d1a1f1a9edc593035d3b864138ee12b7d30963ea8c2498471a346114c25831a17fc202919f184a409a9e2c08d04914abe2588500a36704ec02651afa5da46ba3f1c7cf0f0e054c1f0909d126e24e484b88970fc61fa4a6992aea3630f8c05e890c8b7746c42dd91b295ef12d42f14a17827604fa50aceb71a7200e4a264379955620445544363942e0de41b18a14942f2bdc1b38a16a667034c29385011206177ca874fd58b9e0eda7d4cfa904d209ac6fe4fa99dfe09bc6db4adb9f123b6c1368ada9f130bf418093069dc348c47798235043a3c3ca8e8ebe837b06f47c48ee1062e3ea266dccdb1b193b6e6d382731db506f60de8ef306163f5297cd33325ef4be497b4c939d8233bc17f8c92a7074ccc893537da71233fc085533385fa0c0467953058366298a97ec2210ce30a240988670a543012432592a08f3f18ac3cf8850a59f15fc2c08660a5973d741488e2c852700b414950db887a)) (q (ReplayFast.packedGroup 6 0x55c8b5894b129217fc2d887cf11fe0b043ab89cb0d1a4094afd90b70f8e020c02789e9026a1e343c480d91f7627c4af989ea943b57e4b028157212a4ca49d9818d2a2623ec05b8a1d2cae009250ed11702ae4ca409a916707460e4450e4b2583862c949a589fc964b57e4b028989a0ea2d3c1608b32930f26244c389f32c0a2c9492982c1168d3d067a0964ea17320843c594030ece42e4b174c25984a58fc16a90e0ac7f58fc0e189f7059257e44e85641a0ea27f27ddc84b1a3d3dfe7dd8ee506163dfa9d9c5b10ee204f4ad9961702f245349d946e78a4e478c37342b587f6056c1ad82f326524b1c15a56118e7604527eac4110b52021c34682492a8e091c7e187c703f61d9c7af94f9206e189412783d1209e3f54a8c54f9816e149c8d354038b521db434087c0856b0d7c1ad820505ea0ad2868c0b70bf6500a7e1c5a90eda53e215acf5f05692f7e284917a975b1dc47e143c58d160f12483d0f522ed20ee09d93208d0f17c4a8c41838b5214f45ef815b0f1617f41ff94a906b60d7c5d682f500be1a1c3028087228604ec42581830ab624a20c1c5a90f160d7c29e85fd0d0e1814993921d03051a1e3c585fd0b5214f438195a521821a1c42a472b8e5620ec48385bf21a13f0e88d8fc2ab3b4fa4a90d0c129e953b685f91e0a97b2f344088bcaa7f70a8438753db8802037c9ed84fe91ff17bc47f4fc38ee204f4b0b95b31afa3f0c3e151b58de246d29d9cfc30f8d4cee32f8d1f8a7a34f42f88935a06e24d262cc52918b1060e3c785a90a7a347c0c151eb8dbe47ac99d52afa7ee4edc4915269826a4fea8fac4ff016d35066a08f2896b7458c5ad50a3889a15927d5c81d16e9316634594bc944b07440e982ae8cf714ac33d496d8abe1a5a486d05b0d9517d605b92c688bb17d48fa40e381c611745b98a2517b624341ec964117b124360718b4b0a7e038c200911718551b9e37392ae88bb038c0e189f90a7e30ac0ab9095131e26443d895f9031a2d2c47d802529860b04597432588463eaa0fec5af24d1038e071896d08ba24340db81fd06490f16044852f2b3907f62a281fd2a422b04b08964083fb2b04a76964081c725b4071890d08ba06dc62c85b10bd21044b2e878f02b60a6417493b706ba07f430290a30eae0c9418d90b121f22b4c1e288110246166c8a350a382b6428c9fb85b1193e0ba43c787c70d0219dc399873927660e4c41c565d8bd21044192831b159223fc3ab90392cb70b3455b5039810e4f84812496d836e25b2524c6c5297525b6512890d15c907fe1c9896c83fb056c3c782e906ba1ec49fb85b10d1a55740fe81ff216e1f1c425802514920ccc3b7825120714d46869935088bb243422e56598c0a0d7ab28c0b50a0158461ec83db157953b61eb83db1591539e31f9540a63f0f641eb8b3ca4973d7c21e924b016d44b605889ea86d70dac98f490da11e59440ab85b1144a17a4b2c81c32c8657e488b916b129625244ee89d113fa1f3c40883d3016a31ecb0889370f6242dc33990972396048c09c94ed01b21ae44f8890d13d2023416089ca921b166c23095f3225a24344f5843f29cd5966b2896052bf25232b2bc96f058225a2000c601253e0002b2ac59b24911fe68478a368aeb0f6436f87f90aea4ceab28d03b2c9f0704b25c2bb144540ee208903aa5cb1514972551381a6544aac1c78f2b05576609190b6aae318141ae503ba2aa40ea929c0d12bb1464e0ac807303013d06208903b0ceb45544c0444989ae136422491928533056c14c46058b2e197cab840e3944a181407184110a8a16c43c7882d20c2327c31a815b24a60d6c1ae83fb0ce9038e5128f4101c6590e0e189fa81c74d9c0e189fd13ee038c4ee561193aa0f044ee460588223d0481d4407880e1812444c7c511121f227a0ca25036e58447a0908f02b642c487c81230bd21044416936715c62b945698c9f078a166c3ab9146ac8320441e285e90ec642349244f41ac2206dc208882d26ce59041928bd517ba2e2cafc95132c0a2d34069938916621b6438581eb1e815906b20963f0b6217a45648adf11fe1d5c88d818105b2021c55b564195ca58feafc9605292158462089611211e2602b08c1c126ce28dc5298a51149a038e0718c7aa28f451c2a65367a6ce5842b1ac78f02b656541ad561197aa20445eb55d982ae42540d481892ba743d408555ab8d1e0adaad1cb7321f71d8c5ec4a25944a14fc83a90faaaf7181c3429540aabb04e4ad554278a8a1d8ca13477f8a1e1dfa87dca251855058e0b190faa98355741295415809e0392972c12b144115c6206857102ba02dc7a14571881a15c406f92e4a7d7467c20292e58b2a06ba949c40524e306341dc51258c5a2142512d125144a49c2942c1b712c1289651287d5236a20843c595051ef21cb434084112509485e00a8155242d4a161e881e126d128960db8a24a4eb17f49fb93b7124128962d888210f1657a4a92876f0ed220843c5962f233e58b43728a2512c21892336c6490cd9289621e8a24a4e34494208923790421e2c8cf89809f3f184c7cf50c18e0602dc8604675ac2219d28e4d0cd23b14596208831aa24b0b54612907521c306dc56f50dd8b9e06a2612cc2508225552832c78b1016467a7cfc6190e11374e06993ea984b11748aa81c114460b245264bc781a643725dfc40b02c6) (q (ReplayFast.packedGroup 6 0x2f5c3678fbb132e308a7ddcbbd0d863d4e0588df89e5f1e3c810499780de2e9419e8bdd179610542b086cf17ae2ef436180b1084e26644cb8e01057e0b440d08b4f1666362c06387908ac316c45bb882727c656fc1f38393171a32a41b28b332c4e475a20ac997008634f441d81e7082a1582611d5ef057e2d3a2b0cbdd17ae1afc5d98999132e2ddc2b08c23166607643348efb2a963be2611c7910a22028c940456197ae16c44cc899708a20b445994451a7e2021c3c88511187209240638d7a882b16c44cc899716ee209c9f195bf0a5a0f9c1c98c23171a32a41b28b32867b2f6c5bb806f174a061c5ee85ef0eba06d44fe833d092a1de40958fb7223a2ef446f909110ce24ac0ce94e90b722f5c35c82772976458c983433d96ee2f6c5ee875d132e16ac19e8bd712b224bc495886511da529420a8b331766476c021812325e62ef219ec5ab16ee2f6c5ee875d067a2ef48e79433176624ac4768414867b16ac5bb8bdb17ba1d742f78997008617c441d8bb31e5e105448a8861033a048c19e856108a2476c309928d166607641bf866b1dd510562d08415240a2ccc9f88b8c9e5f14b43ae90fd1666105448a909704e616e26d9c06f15ca294c8728ba49987055c8374c6590763eea62fc1b513f12f860da89dc8f5f2ec43d78b30979706d44fe414d833e05325c2c39507360d6a5b6c5a109092b661f081c2942f0e046d9498982d246f2481c123024e521c24a48fb904e479a46ec37d06ce2bfa43fc99907d62d3c94885cf1449205629e933a8b770fac89e45a38a1e168c3c385ba8ebf037c95d45bb8dae11842dd450d836e423c5be40b98dbe143405c93f28aeb1d8c3af8be0877f0fd458780df25c10ece3b1837b8bde41da1b7c3f12b3617fc62f41c38eba0702097c12f092907062f78c64836f0da4561406f838201ba071c26b1dc5020e681810e80df06dc2ba8ae30aea0ecc47d81c3010640ec8b280e322762b241b7806f00e22b62041c0e30aea2b041bd83bf07661fbc041841110fd070e2ba80e307662adc1c181c315b201bc57141c38386237486c903a838715d455b83b31582038c1c188150fde020c2088ae3105617bc3e791370eba4a642d0892512562b4c85488ed230e52943d486d515be198c0e19129137923762ba8ab71592038c2ba83b3102a40ec2088ae318f60c6c49c88ed23be0b6456991cf15bd1e46043915d142e476a1d9c3b30f2206dc81d857522322b923c8c1b70aea2b944c483b30106104446e80e30aea2b241b787850b2a038c2ba8ae3103617bc81d8083229a15e40918ad9130a46e2370c6f112050ece0e186e1036e038c04187d508222624884910b0aea40ec4b08963158226f45718ac910361e1456188dd15b216042ca879102fa40841d98191124523ee2ba88fa931315d40db88fb85762af2275c5a109d51b866618575a07657e4370903b211e1fbc0ab818d0aea1ec49c3909511fe23ec15d896f004a530ca464575838615d247fc0b701a6436c9e9457581c615d459e8b39169a1d7447f4575970a038c885931f031a1e0c40a8157010626248b580b50aea24945b689fb16ea264c4ca9095010e23ec561856917952db60ab80e30bde1f3c037929916da27544b98975212a021c47d85688aeb205446390a90aea45bc5e2951313f526263f784111056442c98f881502ae3ef47da83931ea645ac9c4827f1e5d21fe68283d110563ed2370c6e12bf240ea370c98920751a8e35180490c9a0a540f8c1f110fe1b824c4d0751332265c9ec818d11f6055c84a89892c0641d40c688fb1332423c04184111a0a42122b4d3290ad14f660e19640a70f0aec16989d0a25b02b489653678be2158a939c81f10362f52885c37b06de2d62842c0e3171a0dbc4cb927302ae42545bb8ac3179a16ac994910b21094d8e8639048a07710444c0903b2c951a4e3e794be8917122c34952938e6e043a942c59d0eb6451a929c3d3222d492e2529650a1e70ffc83d4ac38bd204ac8794abf957e2b0a281d1a70a0531d63b793268817102c63a4da584e63692037c06f01c544c6b0693d88aab0bfc2aa50e18b3a58227ead3672a9d2c8e21d8b229f9b1f549494e8b90463a2a3ebc7d7270d32463978c909f870caca1e4a89892a2a2241dc5ab1075020e3ce808297df1bac37286f1016e1892231d54717dd10de21b84628da70ff43694f378c2655e2672cce51e6d180e2718fcc8aab088c30141cb8c86155204fc09f039527be31d89ee957f1e7455f48318b3e20c27dfd06d0666157a7a0d03726c652ba615c191095e437a612c1570af12c9620680d885db0bb48b34a2581a22894adb43b38faa100c1e883b28df307dc82b902d25da0902071c1c301c513a636f84e881c7020c07189f88a7f14b47df40e3810614fc59280e301061be45e44bdf8bf61e6489844f389e6165a5a3c4a717bd2c960418c2a9647183430f924a943b433440446f99322263c0ab91fa856b10ec21e950e81b32c8c37c4083984a06dc0718f4101062b640db80d915ca104418d85b115c60ad455e8a1d15924fc41608ab6943b16c447f82c10eae2adc3468087130f22943e342b5836e4a144b184110636261c564878f1f860ad24c3c1b727660d0c208831b2cb63f542ca95c481b35414b168ab705822af2041c1c3130e57e40e18a1d13a22c94b21908f13ba) (ReplayFast.packedGroup 6 0x10c471b883b0be214f487288290a5a531c8e790fd022201cc2c589170ba2263c96387f982aa248a2e8c5d107c22e2c5c087a996da2bfa2e8cdc70386093c9a18b8b16620da4791458ba8ae371c0e983a1014614340754517884e0e4c1358ce68983021419e8ae315c22b243ae8c5706f616844928ad32152473c5358c2f230d0dbe5278a51146e070c1ef83e1144645545094085810a010c19e858b06de130428ac1b513f513060c387cf098206d44ea89eb124e4a24858892f0246219487f44c18f9e061c0da89f913aa27ac0e1928907c23edc49789dd092a2194882812325e50dbe042804306de4394571436f8b165514896808500860cf43e784c10b6214541b7815b22be42c43c789bd15aa048c01b83e7251254cc1af892f10ca23149798f3b0a2e2b5c56f8bdf104e23ecaba45158982162c04287f9137a010c19e87cf0ff22b545649289124a42a44cb91d289830cf43e7858b2a8a44b404280430ba2439456089bd15c22b543ae86c325121704497837f10ca448455b911d24ce125456991050a2a048c26090fe8ba3162c89680850ff22b045708ad515921d7436183690b8337bc4f78dec8b170214021858b142a27ea2c5c08500861ea419e884911b6249c858915f006e54cc3c7815b129627544a487cf0b620f9ca69958506be34f417a80531e2a212c2e0881513ee162c2fd94bf13e2249427385070a1e27a422385d10931249e4ea819f0bde27743c390f10fc624dc49c86bf212e225c4fb837b2c56209c3ab89d123c2249c55948db836a21260428043109243944de48498f520214021833d11b6212449948db86de0af446d4849815a1f3c2f78849092a04ac1d99249124a24bc2b7859b215221948b687f3033a0f4c36a818522662b2456983df23fe2af456b962b2c522b7a424d0e515921e1c4248925215245b44cbc3df11b72af4b158996909317c42b687cf0bde53bc1bd8adf0eae209ca439071037a04d44cf47a9810a010c19e88db13f227544fd81c30eba0f4c1bd8925125e24ac85491211126461c88e86d5092a1ea41f083e313ba274488281230646272c85781f7109210a2191c1d906fe0c8a3d4c0850086236c4ea89f9067a27ec3ae837b125e448488e84950b56252c4a489bd19861ea246dc0850086236c50ad0e5036a2b8a46dc085036a010c46d8933a1ca2b0246dc5ef00860cf43d488db092a04ac94290e515c1236e88281230bde02b48728ae10eba0dec492892f215221948c3819d030a236c499499785ae2b7a499cabd0daa0f9c21482cf156e42bc0fb884891b7461c36a8961289a1b6456b916915bd1ea6021833d0ff22b845648783036e12542f8856d0f511fe687280428f532b84564875d18ae0da41bd85a112562b4c44988ed20da1ea40918663064607649e28ab68ddb1d741bd45c187ce561417a878f06be252c4a4882711f657a44e58f4103b231cc302456d8b56458ca8c95ce8aa31e64a3b4085934206d45098085148a2684021833d14a21f3c9448925125e42a44628f3b148e06348478b0f146e139651180d787be474a042c9a1036a2684509808514a202b45178043067a17bc3e780d7092a04ac92483b30ec616642b6856f24fe249449788c72152219489087f3033a15441f590d5211e4aec36a85c1087e164c51b80b523fe291cb1484e5149a141c92c40d7815a010c19e85f10b521f3c2f7895312aa0fac954908f25764b5451b80b50eae1e1c1bd8925125e231c85488650fea1fcc1ef86d514460efc06b8a47264240b4b148123149a067462c85c12b5e290a042ca4f14a20cf4517804303861d741bd892f12564484476911d092a1fe41e9815d0be228bc3ae895312aa315c1b483df0b3216843d48a2321aa4aec521866301ae111c81692b680870cf40378a3f16be010c376806f172a2e8c2f6806f0f9e1b0c9448925125e42a44328085159e061c3f192f316fa048c0a690b11741021603780851742581458582b916825424a9583d323a62df2042c06f12fe25f40e1808507a650845cd46ed8636010c03789e5172a02c419e8ba307a21f3c3618dff251237e4416892f0e7a23146fa8f3b057a14545cc8b4112662e42286c5210956236c886408580de1e0c286404380de2d7c51f833d174617bc0428acf00862e6c095924907664a142cd892506362e845c890a9011243c48af8b7c808701bc0428acf174617bc1e88b5f147e0cf42d5883b132e05345d08d3d03ce010c78081d916164fc45be8dff04ee1f8a021c82d0a5a010ca8584ab0dda4acc29685f121fa1364585820d1429010e296883b1a7a079c4be80430be216ac29e8b5f21fa2c2c0ec8c5d1dc60d945be815b255e1e3c29f8855142b1ce450a49978636021619e806f17461f3c2f78b5f12fe25f451f8157132e2e6c095924907661d8c942856f0b3624944978ba1172242a4890916d0fe615441e986d5087e47fc5cc86d70dbe2e7c5a085290d16127404295fc932f01bc51f815712fe25f48fd806f147e20ec1e889e5015a265c415882d1a7a079c0838df513c71cf49b4499780de279405683d11bfd158603780ad0162278a20ac39b20b50cf66d98a5300de2e9419e85b116ee061c5ee85ef082a12540958763036a27f42b08bd729d224bc432912121fe1544af68bbd087e2ecc044852b20c510565ee833d00de2e945e584150ac2)))) (q (q (ReplayFast.packedGroup 6 0x2bd4a5f892f10ca09ec979891716cd092e0218021145e43940eb8b750bde021419e8b7304964fc48ed85ab02464a1424a424b804202140218a2f21ca075c23c8b6516e6168419e878316ea1f3c2f78ac1030e2bd459b866b12ce52b4882824b0246145c5b341d7867a00845ba87cf1582061c0428b5902a60f848788937127a425c43894bf2512068c5b8960f16cd070e65081df007a05e2097d31316b6077a010c08500860cf40e1812f21ca00849e8938d27c616c40eb91db010e475c452815924ae00f4a8e81e683af16c40eb9313194240a44c341d78b62075c24281d918b60eca242cb310b162bfa1d9c1d917ce3b8ca2d821d1d65075e56487ab156d00860e18043025e16c48728085067a00849fb878f07ce056c8af90b127e2534cadf932906b60d7c0398ca1026a14f48688399027e075c1d98485122e13063678ec8890b0834302827b0cb62c0c5768cde87672f5459695e704f64b1c48b86cf176e32d436181a11c4909ee5f3860483af075c55b40218b620ecc13d91db1872021c8eb8021114a16242c7815502b2588479b81490422004401e8511022a57bc8f280d510661ee434486910a62449c76494d7098e133c2f1839b25f10ece2d8827b23b6021c45283b308a3547422243b3a1ca09ec61c81d10b62475c2c98087114a58841d9815924ae09240fd8689090a25e4228448587d2476c09a813b07c2121427289950f22212c81b8917049a2522242c3e107d22f544c685ef0fc61e4435c824d19690ece8ed813502762b8c564896315be1f3c3c38791297e249485490cf2c521fcc55e8ad70daa4b1c467427ba1ca2cdc13d848507662e1c1688afe87670f841d984c11662162e59684e58bde594a260c1d906ca3b921d9c42707260e440de8ca90eae0eca242c8272b7e0e4c1c881bd19521d5c1d98aff03b23b821d9c365166250a41bd427b956e076477081d785a22b7a097c1c3010a010c19e81d7025e4e3451b412f84f6125409785e9104e293452886bf098109ee2d48a510bde130435f86c3090a29345228a1b104e17c40ec89b71e01075e0e1808500860cf452885ef0f9e09ec51b908f1426061c0eb8495025649241d9856f24fe2494497814b2152219452690b50fe643fc51186d7148a40ac52341d7a11e284c1f38a510f9e254c4aa85a903ae23ec2428a4d0fd2249485490b5144654b40fb90af02be0e64a1f92c700fe090491384310f722d6a0ebca1b2c66075a13dca510bde130435c86bf0d8612145268a45214e09ec24a927f249113063e787e90fc6249450990a922aa1392242c6b90d7e1b0c5268a450a5a209cab7436f87d64aec89e915500fe51d213dc5a9143644c40ec83651de6209c0ebc2d11499070e021836f271a010c042836f211e0f9c19e81c303ae061c242827b166e4fc48ed85ab0f4e11a2242c4792a8a121424a812b09824a147db8bba890b11e40ad85ab220a475c091848517b22ee43e78517a5e6441c94444858f061214979886310ce23b449886ed0f5d12165dd8bab16da2c7213dc33d008602141b781c308f2092c24a827b105214b426090fd090913065ec9655175d121609585e90f06458494290f7158608d4598427b892a04ac2f4877908f233040de82f3029201f401f91fd0b3249245ec8bb10f0645846a490f684970f9cacd815b211e14f42d58e37220a248c2f891d7095e245c21888290a5a14fc26a81110e72157405191d51b8e449ca9d8aed18ce19420ebc47915c62b8456985a12492121424a94b5156d070e021808506de423c1f3833d149e2944509875d03860dec1f18925125e24b451190a92242220488e84950982075c8c386d50a2e291405886c304f6092c15881f7285e4c4c6f74517a2c6461c36a93ef148e465c52694bb25ea2cec93e940f264113060218a4f067a29443ae837b124a42a48c386d5038602141b7908f14260f8c5118517148a02c45288a450d86293c3ae83e7086220a452785c1098250bc39f922c8a2f1d741bd89252152461c36a81c3211e284c1f18a2327de291c8cb8a4d0a5a13061f384c1073242bc1ab95db0221130689382b103ee50ba1b7c08500860cf41b790e50982231424a85170b16236c2e884290f5237fc4148de7124e37e4361947317b1249e39e90fd25e9236e2c5833d008602141b790e50982231424a85170be215b421487a99bce36ac17e9281074637622c5c33d008602141b790e50982249c46284950b56162c46d87a90ada44c42e685cf23b630e48eb844502b2181c305860d042240848a887908f53010c042833d06de439426088c5092a16ac2c588db124e145c21885ab11b620a48e787a8929332d41dc82f71267182cae347a98b5624cc1f08b8b171225e45c084510f5124ce6e38de91b5a0e6417e8dda91b70fa421383930722236c59b91db1872475c22281592b01236e65481bd13de3b0469293008b170cf4021808506de439426088c5092a145c2f8856d11b623142c58494924f25dc4c78ad91325236e71b883b0be214f42138391072a0e5c53381bd026a520c09f84af183e178a462c5e9025623143c381b707c22f641d9908b23a523165c592851711145e19e8043010a0dbc87284c10162174429e85f10a2e15b421493d1274e4a04424d503278d17465dd8b8315b22ee228bc33d008602141b790e5098217c42b685170b17) (ReplayFast.packedGroup 6 0x1e46a488b0b173e0b145a0472b972a1bb65cd844117211b06a498ba507c22df2328cd791525170eaac8fee8b1726e44e08665137d121621993f515151056219898086df0dbc55c43b38c16186436542878a1e45ea0c2c5e90836237c8488867125606742e1948e810b12b4ab3918c804306141d98021010a075c0b48ab5050e10ba1d9c185067b01bc5af418583ae02140108169024a3a540a28185067a16a46dc8a4b028a458c3299465007a408c04c8e4b0282545cab385cd28a10cf60c2802103ae02141d992bf06790ece01081d7010a049474a8bdb17ba1d747fc86531b710616010816903ae02140928e95028a335c66c806f17462e942f791890f9e2e841d98b9f0d7e52fc7fa892f28ca1b3c4328f010be234f4365890d0d5606147b0825f03390ece03781251d2a0ecc0b481450b52479c5be83671f690ece585837d1f690d46230872a810b00840eb808502d22ad40378b5f08520a1e03783eb16bd02160108287010a12542cf81b3082a0a1c0eb8cf0810b0214143802103ae05a41d9882706a2292c50381b30ca21b3c2428ae315aa162c7a944858d9e12149b48f5b0c12183401e9567227919461a883b3050e209c0eb8d3d09091706a798ad686a30a1c1d98827010a008409281d703660d443678e910b77162c5ea86c117750d462d481692c325894a43932122c61ee47268e7d03b20bf41b38e6f0b762adc564824306a210a22ddc1d50b75162e35f86c3176d0ece04282870042075c0b488290b160ecc2e08037007a278c08a45c1a55205022c5c02103ae04942e0858b17b1170601081d7024a17043289189252e2ee2328cbdb177a1d743618e9313de3a422e0c021010a075c41481250a5a170419e85d19b2a044412c827301a2031473090ab1d2117065ed858b870239f21dfc037298d0216143802102d2021441381bf06de4f5c9e689fd0bde1f3ca77892521520efcab48787211e4a521dfc6d50db21b5c4e883bf13e11216a71936929ba4a02143c021024a075c0b4806f174620ac5d2882d0f9e20c45cd9555050e292c4c0858b172a02c43618df90e7a5194242458b9496555469e94e30a5a4da4242c1112502114606890aa850f0a1c726826b1b290a1e03791632c4a4a5c5ca41d783ae00840b483d1050e12540a2859f0bd2049c2288b7716ea4a148a38b730eae12141f38d330f86328c65283991cb20954735448587a20a1c24a8021024e075c2288b7702d205145ac8989156a0fac0c6929125723a6a228c02107a20a1c24a81270bd2075c0b4842716ee2dd43e7928516e6209c5b894bf124a42a4242845116b112163e790cf21e258a459c8ac10ebe2daa143c1d7004205a41438451a11e2ad2143c3d103ae00840b48ab5004205a495490d50b062ddc5ba8b59237a1f3c3c3896b22aa2dac59c86df0fe624dc84b837b25121d5c5b385f125a9075e0eb83d100420a1c24a859f0366423c20acae524922b8a143c3d103ae0f9c143843085e7156c82d428780420f440eb83e72b3605a4847828706fa0e040d9836f1d8a2b8c4b18ab70f1e16a44138adf0d7e0bcc5258451211e2b7c3c78963057e40240fb9057006e0902179c78f0b52423c0b482f322c65474b1281e70d9e3c4a179d59b057e402485781f705e60e6412095bb055d0a1e0eb83d1211e00841f3959b02d20a1c52581b306de2b9419e878f0b52209c2288adf0f1e258c1688ab7057e40240fb905700fe0902143d08f0a7a0f9c0928169187606cc5718ae5067a1e3c2d4882715be1afc16882bf1d062adc80486cf279242bc2f884148497532448641d780420f440eb84950b3e092c1b38b8d24922e2a125c02102d2075c0a283d1092a0494744842703660a1c413848515c6092c28bc7cf1061121673f818d2576121494880d30e16145c742828f169d0a1e3bc942711fa2f620ebc021050e075c1b38b1e83af075c010858b024a3a242e885c11de5174665b86530f8517061358df08b170a1c0eb802107a205a4413858b049606cc5648ae315be1e1c2f787cf0d7e53bc49290a9219e58a4ab4900915ae1b549f786cf15aa02c46f6424b849600822c5c02106df06cc558428783ae00841e883eb050e0d9c46e8431171625e44bb83eb0b5205a441392a925762e1c35f9303018a0dbc89e92c52b2e4c843679446850f0f44143909a89cb087c75f4287831a0f441f585ff03ae16a429e8021024a05a441392a9257612144b59155018a02dc38584e50a2e281cacb836f224e4df41cc83a104a642ac7a588d11956156c78e828706962cf228bce7f1d0a0a3c5a486d71689139643f82bf17ad121601081bf02d24f349eb929513fa1afc2f787cf0fd2249485490cf2c52274458789f083af00840eb83b384960cf60b481b31d8a4624571424b83662b920ebc3d103ae426a042c0850041075e1e883eb0042285c092816910524aa495d808522aa25ac0eb833d23122e2c5a6824b17890cf65c48b4b1786092e1ef86df1cfe3ee4acb872f267e32d20ebc021142e04945c68bdb17ba1e142d285ef0eba46ec953891d0d86216c5de91b70a5a4bba042c1bf1ec64f5c8c489f8808709ac66e4021808602149c68021008628bc87281d6810b00840218a2f21ca2b040c3808512e625d419e8b750f9e075c1f3815b049616c4adf90b70f1e534cae28b71024658341af853d1246)) (q (ReplayFast.packedGroup 6 0x278c4934c078476195431c8699272254dca8f90b1066a327a4f1c4ed26d226fc03789e300d301a451f85b10c7208ec0f18009007a450c9c94be789da3d6c9b4823b2aca26fc03786e30476125c01c9418972f559415a865503a24334402949d053a4eaa5a2d3171bed017632a87df00be017259acd5f20d129c68308d5c942f196ca9392469383181c3048b450419263e9a387c890cf4184a8082108f4f2794394c06f135513b627686a190ce3fd2276c4ed1e6609cc6dd4131826216f2314d567085d13b621984ec8ac3501c40044ed931e15849b484ed047e2eac55c44ed8ac2207c9b48f5b137e01bc538898f0c52233c5d587290d62193c34486a10f4e4d542a0861f17a63f549c2923517ce13b49e385f30a421b8e49689e48d431e2c7ea4629957215864df898f04261c447ad93690ac256ac350879d0d1a55bc3a0852d20921b8c084862904e63fac71d91251fbd1b8e076933f13811a862b093690e2226fc4c782130d4208fc3a4852d021218a403791a504e602c43718fea8d43263c3508246938327044dc827301623fac71d8fdf051207224e0cdf71bf2345459a8df28d43263c2b080ed0e2226fc0378213022a1cd4350827313823fc482f828b25a11a8650b81310d41270635089b904e616f47f846a19a2a16f46fd45619eb61c444df898f042615843a487410d42301c31480fd0d0918a66fb8df91b0e4c5c31488508dc71e945cb46a18ac23a22342c06f13c915864c79369047e1a3c34686850e2229c44df821313821cd42b0851f016e34144a487ef280e200405690eb1a2a37ec34f8a1703e301240f845618ac214cc6fc8d151bf6137c50b86a10dc527069b4823f0d1a27044a44e89848e263a742d3eb063539f6120898e9cdf35f42ca8f7880ab11fcae493e480a3014402a4e5983923f82725c9651c95393601c9430966b18a423f802d2541236659a88d9165d392e4858cc2933f10cc661498f931e10cc6d948d9901a2cca3dec7b50f7a23644cf4d6d8442087c6b6498f931e392c79882351e41392e4c4898f2746392a4c4c98f131234ea4c7c98f042a088410e8faf27463b8a4c7c21f131d392e75982291e4138f60248a669c6f088c7d84659aa061c2c834933f0cb138b60f081df0c1249ba713c5a90b5a411a487c5cd121d388e2e691a89c3b01bc5cf4dad82f2260240eca8b103a2aa26bcc5cf23d92dfe2fe803916fe267a55ccb9f00de2a924c9cdad1659262e4c9898a92cf35e4596481f903e2ae2409c81312cd37a60378a3f037e27926edcb4100de29ba6d9ca6300de2c2a02ec05d209536b6acc8b3281bb03745be4d79961620745984d5fa0ce4c526aec7c90b5a025a6a4c6390f8534963c595069a3b29444078a529027204c5ed880f17b1204e409881917b9329e1a38ca69787510465846598cb213fa40fc81f174220745ec481f903e2f0a66fcb531abd264e4be881d1325337666188070c99319e8ca95b097672ecc5c84765839e1d9261ecc3d18ce3ebc10b8ef899ab33547ee84811ad1335623d847d1ad9330e5988b0b10222cca660cca31da20bfc7264ca385fa0c547374c67844230f262ec20b0412181c00481e2852b37ec6dd82951b893166a5e8b9a8ecb1e2c8ec87c3232a19843b24c578412082c00993ac97672ec44088bb2969b2d049bf8b4c97cb14f45f24c3d9e623acc1188f2098771bb422094bc97cf1ac4327863917ce1c22617d3551319308e70e82891cb529c60e781d304c529965388a6515192f9e38180b703a60a9491a4bd78026002c04a4bd38ece41c24e0cb0f138123d62f888f490372a2c553881b155123160e788c4979f193c32b87c8978720645d147298e421ca47f24baf88663f525d5c7210e4a3faa5c0d4b70f852dfe3c590ac96db2e445cd95b917312d6e3c790ac96a717fcade4b5193322654408897e969345c40d841b9a57606e25a2c01304a525264a489e4963f419c26e4283a33e039a13fc2831c5a09fc713428385064522587c10501f237d246fc8df1ad603dc68e4b038486196caa04aed9d66388c77c879f1dfd2b66358865b27f52b0e01c93b095732e7c9398bd293e305941ae492793e22e52326c927161507c632681f09563411c26d4a9b8b0e17644004a93a1063412535cb5316a1299e014806c942f37ec1458dba88131024a224a15800a3042503c379151527c65de8811177527a69558aa693c734546b784bb1ad1270668a8101000526fe2198485084a2a2a4dcd5a71a29105eaaf89f8864b105c19249b78f9215fc330499f8126025c2d88bce932f08dc10f8f30931f08746ae498984663c824c3cb4f19aa2d324b3cbd32a7e2f52493c927165d254e6698cc90a8e30f24a4c9fb103627e2498c9311ada08cc7d74931846e08d46ae492d820649da493c81b16610a169658285050638f248ec43b2a1d011e23f804691bf04140798e3891bb0a7421546e38c9a1b8c9b748db83a640da467c7210e363fc2146c64f047a0a32462c6431ebd21068338706816700a404e88ab108202ca440c73b218521fe1558b7e90cf09cc6ff48658cb61ac427a88ef20ce1c3a431c63f0da1216e247904890631c9c33847f38e62470a023c02d0c5a011c94f935c818302740f6804b01811f8e0578a9a8f5f08cc7da47ab8caa45123d4cb7d168207ac58544558b3611523d3c4f5207d) (q (ReplayFast.packedGroup 6 0x1a7c398876505e2072437986a509f62714a60827e89f707c40b58b4f15d90bc65a681c903e22bb437886f3164a013c17884fb25010bc60b5863f05e24e845a64b4f8e5a091a178c1c903e22bb437886f302d61cb459282f1048a4a0403a84fb8146251407542f1964a10cc57681c902d607c439893bb0dd61a940e7863f21d643345f78541169a022c043807f09f649f4a768981018a4b145a982f1294616ca5a6caed02d607c43988114964b2bb40b581f10e62044239ac73512b52c3e8e1863f25012076037881d15492bb6219881f02d607c4352881695b340944c04acda3960c6a565ca3f06ea2df2510cba100de2a9a501c039022926de9ff90be921728849728129140507260e48bae8f832b2c4078acc8f3f1b0456746ef9fc635ac23f8fda88a311443cf41c9886607222e8c2591be90b3e7ac82591bed07260e4816b03e21cc4352933f059e4a040e7863f007249f40f18d0516a247849a886530ee216c42d68c592342281c0378a3f024e17444c042cf83e205ac396869f048e330a0e4c16b059e18fc0e781f10e62216c3528d0521a607245a6827f04a6530400591e924fa4784839865318b2281c0378a3f024e308a0e4cd0502d60b3c31f81cf03e21cc442d86a50dde072401c927d29da078a0e4c1f102d61cb468282cf039e1a94398885b0c7e434c7af87c118b21bbc13e86d1096e1a7c66194ed23d2458ca71892d24aa26844ea81291cb63a3c69181c91d191f062d487670f81216e21d843d23e90b3e0b581f10e5a090c167479f936e361a167c1f102d61cb461e8cc283e310cc0f8816b0f3e49140f8816b0f3e18fc42d82ce8f3f1e7c16788cf9a4a207a3cfc2cf03e205ac3cf80a314d51e7e3cf816b03e20b3c0e986ab056a090c2b0c6330ac1216e42d962f1f19216e35581d3119d1e7e0b581f1059e1aac0e98a6b003e028c42d8ad90c9a242c3cf95de95b330f454dc73b022129ae5e890aa90b70b3cb17885a859f10cc1678fd48f3f099c462863b1f521e7c1358aec936f03dc6fa48178dc61b2a314c9f713ca205c4fe42cf859e05ac0f886ab0c5218fc3a395dd136d26fe9f68980936f10cc4df82cf03e205ac314863f0d56074c6828b5121a629ac01c89b703cd29ae503868510cb03f443249bf83e205ac314863f0d56530491d82cf0c5205ac31f81e300721a7c6d949b7936e53b24cfc01324a118a616782430c511e7e6dd879f1b0d18a61678c3d133d13be37186d0896b13bc25a42cf83e205ac16789bf248a05ac9d186ab0e76469c3b28a6b1a0a105c92a80a30c5129ae31986ab03a61a3433b90d325ea189485f87d6937f05ac0f886ab0c661b424b2c80f16ed0b3e21982ce88a304040788e38859f0b3c7ea4327abf20c6a167cd051cfa07c44b282cf02d631fc35581d30c661cec8d390d30cee0c9c34586d108a216c48c081d321ea42ac9f79216859f0b3c3d34451822226040518450931f316c1358c1092cb1a3466147658eca04045878d6a8ecb2c3c68a41f1886607c40b592810c7e1d947ea85fd153647642e685e11219247601c898e8ecb4a044b281f1039e26fc48e94f912161d9248ed1d90bba1e2c54d803916fe08fca82876518ee468448e49bfa50225940f8816b137e29ac08493a30e8d29ae98d8039009e278c3e1865323de265a4f1c68d0d16024a4b2c96503e226266928fd492cb07c494089890d3e091c4b249bf84fe0acc5a649979bd2281a4b2ccc314c601bc4b28764931307c40b592810c7e073c346873b0cee469c8e489891985231638d87251fd91a7e6b6869e8deb525430890c283e310cc0f8881e8d4709646a3469f932e34ea14acd951be6151c6fe41f188661c440b592810c7e34143f788c504261bd44df94f913c61d1c084852d0d461b4414a82590d3e07c24f1c2130fde1c4431f81cf047e158434f82950d4609640f8cf1b1eba07c46a346a39bf636ec6e286a31a2926fe682816b250218fc0e78f8d052a39e4592831a919f43aca8348c5a50205ac42d864d0c7e078c01c881b00de58443a3914b0a5a02c45ca485b8c9a0b3c4a44295852a096442d48658206345242dcf1b05163d7239ac06f12f91bd613f82b31cf1158687585608dd329acac88b4e8dc718ecab546a193fa27dc40789fa89db3874242416b82d61a8202ec63900ba4eaa146c74f282d05ae2768f5b26d205ac371843305191b8e4678bab0476357a0b5c16b09da3d6c34c88cf08662ae234cc65b054241a2146c16b1571098e1f384dc82d710cc2768699051a1d24371816b0de6098c7ad886526d208e408542638d3205ac379828d0e9213b47ad88651d0905ae146874909da1a640b5852715b23d6a0b5c16b0dc60a343a48699137e01bc2768f5b10ca27949b48239125905ae371828d0e921a6436a89bf00de13b40e882a10dd21bd413180b704721cd415b852d2092341449391e10c8623143b390d30dda2db48f48d6902d628fa39ac4ed0dc61a64150826304720ab439a46e389da1a64371865b0de6419c10546e389da1a649a6828d0e92196c4df806f1eb60a8456c8d030a4e1b8a39ac9bf00de1b8a146c28d09da08ec9b4428d8d321cd44df806f09da4d347ad828d021e1b8a34cc9bf00de13b40e887410e8a19547ad9369047618e45cb8be70a5e14b434c885b1c96301c27693690476195431c86991766) (ReplayFast.packedGroup 6 0x7c604b81c900ce016403487df086624c44b3406983e210cc0e48067012e4d34204829f250234147ea82a919ba2d6c4988bb3064a01a427741f180ce072414f9281012e05ac31f80592726246c30a81d1055203642198601012f0724033816b05e2025c03381c9059e05aa04bc1f1012e10cc4328948812f0bd40e4823b02d618fc0f8809700ce01642198d05056a1d1c29686d10c221a9ca4e821085eb19bc0f8c16b0392019c0f882f184720b3eb099280855b108c49341f183e210cc15641f799aa1bba0f8c16b0392019c0fb868d2c261b8c219809700b2074415a874729f214b42978459084a07c416786d10b5218448f38210859f1b8c368861105e21bb449342b58392019c0b5922302290ab643284250d0a26a20fbc097039205ac20a809700ce10cc0fb9475175e457cab9898083ef07240b5823b175e07dc371925c83ef05ac37181c903a2214c462898d05e1025e03381c9053e0ab40e480670552025c0fb88651a0e279204bc1c9012e019a0fbc1c900ce0a7c15680d5016e0aa40e8816b03ee036431f946283ef0724033829f055a07dc04b8d04855b08e494041f78392019c15482ad100e025c06881f704921f0c7ea865323de26020fbc1f7053e48cc9404097855210ba033c2cf012e072415a8cff05ea019c8338d0480cf07241678097056a340c32e80530fbe33fc0338a7085eb07241678097056a340c32d8cff00ce484417a898711b20b0c20b42f59a06197402987df10ce357215ac2cf012e072417a82b508663414833823d0472550432e9506856b0b3c0e48239250205ac0e48067012e0b3c31482f5056a014c11e886703a21aac351899f21550bd6314806702d61cc417a843308a2252217ac16b0c521cc442d81c9059e08f404b82391606196c03381d123c2479c915845105ea11a41f387a68c5318a4337c433103d18a60b581c9012e0b3c20ac4150866262220ac239047a1a9432d884116050de6303869e850701bc1bc4097812e10cc40f8bd11a0906e62c088f6812f025c0e481b9050619bc20a805320c216c4af4820e882b0724033809703720a0c20a8629132d1a8e37190d3215919be0e48067012e06e41418629082a3f52314c62900a6201c3c5829d123a4a02314c05305424e7c8308ac3250110560e4828300a606e404b924f041e197448e8414850706e404b8067125a24c44e541b982d607240e88067059e0a0c31482b508661b8c11c92810d560a7486991e9037118a611c82a125010a0e0e4816b03f607442198283056a0bc47ea42838dc60a0a167c433125a0b3a211cc3b17650b3e03387a6812f019c0e4816b059e1cb439d8433012e252446f93910812341204bc16b059e1cb415a84230c66072432a806703a21a2c3148053012e4e444f18c9f00724a04355829d0c4a1d4cac1462980ce0b3c0b5873b11be10cc3d342cf82d6108c0e4865520ba18cc0e88629059e0ad48e48fd48c5307240e8816b0c661954211905d249e4e4c00c862923924e44033892d0d4118a69c980190caa417431986970b5a0744352922926b2434c9ba442380ce07240b5823d0866108c39d868d11be2522211c4330846207c15a81c9047a05ac319865500ce07448e4892d0c51108e21981c902d60b3e31982838d4a0a0a13fd0611301020e5808aa480cf0b3c13f8067039205ac33780830e8e14b421186a32502419c62b46a38c7e317436886a7293919be167827f056a019c0e481d102d6108ca50866f100a0a7494081e3001200e410792550d3f1844368466f8c0e18fc1079281002629aa277c6a31a29108e21982cf04fe019c0b584230e8e14b430092810d5613bc682460182d618fc0f1803909f724c46614423859e2a6c0b540838caa1cec041441591ba4a02167c4fb04ff019c0e4816b0cb609fc398810f1a060a8498d928084ff0724033828502d61a94940863f04fe0b3c20a828385063f5220ac65b0e12340ca6242cf961e0a1632d82a1166909fe0e4806702d61a94217865b27160aac423406780ce09fc0e4816b08660a1411c823d25021d1c355852d0da21b8c6828bd120ce55ea142c16b04fe019c388821301da043c92a873b0a5e0924824863f02fe0a1416781f1082a1e9421188690c5a1804337847f0c9235c20f8c1f11be510566f382591e9907c612c8f5480cf09fc0b5872d0d92092404381f10de62c0c033841483e305ac13f87310e5a072432d86a521b6074440b88b908663414a7691e10dc6434c8ca87c91ef21a7c91587530ece401425985830492177c0f892c4902f05ac13f873103920a8434f92808d9309fc0b581c90e621a7e11c811284ff09fc27dcbaf0866233a1f9c00b00361dc40a142f18dc6472213fcbaf039205ac352827f102e207a141c65b03a21c0c43f427f8cb61a9421582ab07e61c246278053298a1b2482c94e683e3051409041c985e207240f88aed0de21bcc13f8283250250540f8816b15da1cb41418c3d0e62114412184fa850705ac0f88aed03921bc417886f3039e1cc49dd863f0d3e1a9487582828d3f05ac31f827f0072078c0b581f115da1cc422881c9039e18fc37593bb04fe00e417886a50866079ca76894884ff2bb40b581f10e621cb43b2869f04fe091427dc2f1139509fe0b581f115da1cc40e486f3039e1a949dd863f21d60bc4378828302d618fc0f88aed0e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c340933114924d4240bca5900de2b42089c7b10a5a245c87a81792a92044a403c0d3178e164c8b547af80fe30d210bcd431a6a085c6b347a99ef21f0c199914c8f4f16c445293a502f11e1667c8ce68ec314b43a287470cee54ea3afc6d50a01101e2038759879e106a203c163080e0f3c5d2864d80de2aaa203c3cf1572058c1e78fd5080e1cac3268699151600d4553469980de1a645d0464d879e1afc2038163105a3f54326872b175a1d643e783bb1542179c3f48925215241f48788a6f053229fa3acc06f0d262494854907d21e2376c14c8b7c89c31384553472b959e01bc52b464d880e1932364cac9036628da203c3cf1572101c16a8a8a880f0f3c55c81631faa01bc0c68693124a42a43648b7d214a101c5d08b410db2461a364c693124a42a403787cf219e474cb148b4107a61d7c5cc4359a14a26020b1c35902c61b24037841112b6257c49092368d93058c20882d51571058e1e781630d921cac5d0897d12fe2482395c72b16160b445cf472b8d922e840b18b9f0f1616c463a897d0dde0afc5a046ef8f1654843b4959c82c70f3c4c0816316161bbc9a582d115711c362e785831449058e1e7816313010cc63b885a920f1058e0b183308ddf1b245d046ed9016419a1a8c76923210cc61e78a3f06622b3c0d98a8a86631b245d09065079e26043648ba10f1625f41a887690ede0cc4a9086ee86a32e8c54585ef0d922e843c5897f12fa0eec68b86e117222e7c20290c927d21b5435f86ed0cc61a2490e8b990a1e0d42377c78b2b6a43243dc8b028ddb1f1c2c18a408dc320848f046d3984a2e6a364c79d06b1106e3428ba286b30d6420d868580de2aa220dc359079e2e8a1acc41b06b22a9a328c53b0bce239a20dc41b20ea0d641e784e189c22a2a20dc41b06b219341e7894f178119361e7898088370d641e78a8a86b301bc1e78ba10d0a41d41e7806f159e0c6c0a6818700de0f3c342911916fa1b243ea85fd10162f445a086e108362e6c29e813d0b563efc328807128b62e4454987a906b2193220dc3dd0bf2054c3c2853b0b3a1b4c339841b0246476c3269511113221c447181a308be02f48e68b988dc31a14364806f079e44645be880b17a22d041ee81530f0a1b8403882b90c991b860378b95030e17bc1dd8b9b0a7616743ad86d310c219cc9798549024610fc39585af01125332369c5f910d622ec0d1845f016a02f43708b988d931a1483a83cf103e1a6234fc13d0ca11a66037814d159d1a161e7806f17420f3c037897d12fe28fc3429555272a2b3c20286d316fa2b2c3c286991016444c5cd89412576438c89e87370e5e4cfc2c192e9226233ba34cc7d524311a1603783cf0faa1fbc40f882f2aaa04b499741b98eae1d6c9b3849481b32094379925f07ee499406c85cd037119c6352918e8cdf09647bb465d8b4e428a328c5f1296506de3c281b68c531b0c70a460182d2151430044bf8eb637ac945445d8a12117445e84be8c0305143bc88fc89f740bc97944ef8f1e563a276caaf00de2ea2242cba700de2ab222cc6bd154510de40681c0884b194454644239d0e449a20ac45f16c110263b087590a76166c21b920c86db51ac1b643fd8d7e517a1c5c58509f90db6519836914750d56515836c86a729f4557836915050c9670480f91afd0bd608180f501fa3422171c0a3053e4d2215ac0fd0206344a125c53d04950a3e99f92ba850b05747a1427f8f0a453a130c3a115ed07c61f08369220507262ce875b0203179c8a340f781ee0404684416b8d7a2a22098c5e7291d03ce6868d1904c2343a04bc5e70eb61674386406980ce35cc081806900ce10cc6b9848500de025c0798f35269a3fdc0988fef046e1c64586413180ce025c03480f31e6a4d347fb8059086635cc242806f27261f7c20487af161a271c58980d5160d03ce0348067086635cc242806f043e2c2a04bc06900ce10cc6b9848500de025c0798fef046e2c3438c8ff7050a4ac2079c0671ae61ebc03380f31fd201a4219848500de05ac586871d2ba23fda079c06902d618cc04b86550d2e019c6b987af00d2019c219848500de05ac4e382cf0a564c8c958409780ce35cc71f80691e6a087c15a8fef03da21f442181c880d301a407980671fd23fbc393843309d901a604b816b00d208ecb09827e80d3019c0798fe9012e084c6b9848500de3cd403481311fed03ce04b806708661214037816b03e2488c7fb828f01e63fba147c067012e05ac0f892231fee10cc66c8cd70c661954171829f1af60bd41478fd906aa0d4c1fe8ad909150bd6033848505e301bc5a042e383e208ec13fc067241107c604b80671ae605ac79a82b51fde091495880a3264642ac25b84cd04fa396204bc067056a3fbc219848500de025c7fb80f38e322e7a04bc09704fe07c204bc067056a3fbc6b98e3f01e6084c242806f02d63cd417182890ce220c438c8fe91fee025c8e142cf80ce36e215ac16b03e21aac861427f963e1a620f8c067256107266b98dff1b7222ac4ff955880d3041414580688263019c99f92b0812f12dc2668e5880d31c7409840678392019c0b5809700d207c4167838b20a507c60e48067053e4a0404b816b263601a60e48067012e016403487df20a618543039389086607440f882b515de24c413f864c856b0724033809700b201a43ef843309f5) (ReplayFast.packedGroup 6 0x2aa2575cb8b036e2f6256cc08d28923ecc0bc4ad18cfa53aa565d64d0f912b0e3ad9442955b01dcaf54a9b97962b92549c5ef02561d8caeb4a7d96b22b041ee8b3894e327744ea81b713f129ae3e18d391c9a3ada44cc5ad113129663c685ad29bd295668e8a4c8f8306cc3e04a33946610a2524ca4907be0f8455e4a49a8e22b924b2c96516e128ee5c3880f1719238e2d888e30f861f14a9b88a4946710c41dd880b03ad145628a8ae294570eec0eb4a258afe513a50ecb7515e22dca50bc5a5154d27be5b9880d16ed24b64968b8893cf2aa4552880f1555278eaa18b88938f52b4ad1452589fe1404235906889cb020408581150a4a4ed2115c3eb06dd085e10b822b09c927163c1880d222526a639d822e932f43ac8ce49899312265a4cfd3d7141d26763c191ba932f019c010489b9ece2b921b8c37107be226c8e9497f92fe298a4c4cbdd07962dda4bfc97f154d261e1e58020817702ec553497f94ae29bc554897f1556225c49c943892ff29fc52b951114dd25ee57a8aff036e298a1b7c97b06dd253e4a78ab692f72bac4ce8a0c8107020c526494fa60a286a498cbe114fd0dbe1b78a56925b2e344068b8a924f2a9c55488191549247e5558a7f141a2aa40f8c5a503e118160ad85fd0f2e181463c4359a76604f434c85ab05d2498c9c09143066e2cac1ac93a08eb30d043ac833a923b0ca49b185648faf1dac9f447598652570a271c3e705d202948c6875909c6498c296918309aa0d644ff87d68aa315447fd490b82b6591a47ec3e72c6923963ad88e485bf029416f48f7904e48f43458f2491e324dc84b869291cb42240cb843691c7519c726817891bf0f4caad48dd8b62464c9f8815b27ee55f43c790b100360034011811f2c8e27c4468c37b0419233e2d588f12aba4bea462c13d0d3122f609e87712c2e56cc8248340917707540e783388353002400a813e80c3055c0d48061206922e60ea860f039e18843ba833891331e348ad487fa3c21a34aa0864303ce3c640048211279521e629e8bec90a316a43d395e91a3d21061e3806690731a2c15b469d880a0a3a175c2eb0d391c361fa928f0e1a4a42418c3cd00cd20460fd82a114390a3e4a0828f269d15162a2890a80bb08ec02e4085895e0212059c0ef01651f7e33e8b80818303c406041839c6a060a203c273080d0f6632483d8870b029441c427f86ea09fa1aac38506a9025e4068096839320340e4430f861e328a0ebc0a503ad011e11b80468d27203c349467b8b5a19ea3edc0a513dd1f660528b548faf02949a247a98542285a3d3c78917a51d6605290bc8dcf029491246d3814a414219fc0a5067d0cee052833a868302941a04339814a0ce219bc0a5066d0f4605283d08d83188c59146bb814a585234cc0a527fd19d605287da88c70294231413f827e050200ec01d18551126a6a844881f703ec4f345b5814a16d20c1d3f7030519462a19216844f089c950464d806e3e82270c0a5166d11763ec88d088130c5c6634407a77a36921ecc71310f10f3e10a93c086f71e3479b436b814a490a1acc0a523a10cce05293e6865f247c67942ad844221420e0c7d70fca1f1a0b1c7d9243d044e3488c6680cf202c033410daaee02963ac8163014a19340528163079e2e92052c0a5079e0434270810d02c602941e78d050d3104361e780a5021a2a9c54581132aaa0704afc8a6e83830eec1ec88e5184a2a82089c3cf021a2a2c0528aa70776044c61295f9211e2a8498f88e482270f3c33a810d079e2102086c3cf02c60294682806f17420434aaa86d307761d6c92981c0821b0f3c052806f17420eec0868c25222e2e6c1e9875b086d04368aa83cf00de0eec0b180a51a0a2e8451f85a50bde20ac3e784071bb6423c4238acb07be474c44a89370cc6425c94487e9172a1ae48f840bb98be2b82052c3cf014a0c6c1e780bb10220d64052872b02c6281c0c385ef0f621cd443287cf10162eb45cd853b0b62101c0b187a90f4e20c4340868b00fa249c1569351176602c422e86e7173102ee1e780a506360f3c3ef8847014a1cac3e7909d126e425c0b186c106b2101c1dd80bb00de484c54c95b31542179c84c875700de211c39a88650b62464c08990390412103c6ed836b14c502ee3e7909d127a21c449b909702a61cd443285f707762a2c4bd85ef030e4a241bd87e903462e5435d80b5276614b40898b9b021a376c328808901761022052c3590b620f3c39a8865222a055c0c685ff0f621f7c2038163222e57e461291cb14aa05f41c98397009e04e4199832f004a278c05287c70b0e1e243c685e30be621a6a9d8ec88fbf0d64203815b0f1e0ba41ae82990b6242c48af833300a641e434687de881310245c8486782ae54e2432c95f00de25fa423cb7d00de29fa421ca7f17c22b221acc359079e55521acc3cf06b219d4420ca8b0576376a1acc3cf2aaa0f3c4c0806f079e28fc1ac8b7d10821f3c20381630f0e202c03791551bb60f7c42187fb126e24e4339889706e22c2c8f087570ee2325462c48438daa1b7c9998b9886b30f3c1ac4841879e55541e78407130201bc51f806f214a2df40c6897f12fa17bc3e783bb22aa376c1ef91d3126e24e484b889706f6534494483710eae1ae45ca8b0b0a5a1a349f08743148245ac84a8b030722032c19781db259920c65d685b10f52)) (q (ReplayFast.packedGroup 6 0x2dc436784c08667029419944c1814a2da4a2f43cf9ac628ba061c6cf01861f620e3ca3314ad030e06187770d9e1e54764842707320e841cf860f18d63b6c17f8f890b76071a130c34504e620da0e3c60d1db63b247818e53068a188c42a8db501fa3c0c0b4827d038e0684712829f06ae3ae41e7893118722bfa0e3c41107ca228c43a81c681871ddc36780a508221f8c3ca842709820e641d0839f0c1e18346358edb05fe3e242dd8f031ca636d41a281450ab603f42f182612a06137c13e95f706de0354712809d0342030c1f288a110991f8e36787d999de183c793477790161304398c39308611b36b1895ef0351183e1cc860e8c4328a431046c194762e2a311c55b0be5188684389e28c3f09ac9fc461ba75e303a30ace6904be367a307c26b19d91836b0e8c0080872b6c7a580431bde0c2c6d445239dae3c1c1808ee8889f029459d95a924f910f69c192f6887706cc56a4439935a02b43f144218b02164424f84cd0941107670782591ee10fd601b90e68697003c39a42fb85f633020e8c1d3039e4a02007c97306960fd40e781d10486188430e81d3001e183c0ea8ec925ee108c36582fd068e0c0434687771d790d2e20e83e907ea25a40ec81d3039e07440ea8dc725ee0d2c75682591b4510764b482b912dd0fd61fa83e712ed0fd6acd8976866725945ba42778aba135205cc7870171083600881d31069082697a8f5a838b07440d48208802f005c039806502f106a68ed808700ca008c92b82110c0e538a06fcb5f016f01bc53c40658022004c0d44023848e53941204019878e0082008c0230032004430d860d0da226544af8983079a1b0c0588df9014a01946f6947d12ea079c1cc8ada8047008c05b8439087a186c30685f115cd008e432895f0032187c311860d13222654011880b103244d44c68bef2855008e4ca83cd0032264441e84950c3e18343ba80110046037c052814912ea079c88e812b2122395c0c2892b04ee16e206fc0df132a0f3400c8991107a187c30687750c363fe4412898d0d96424a06fc995079a00644c884950b3a20f430f860d0eea0044010899914560404091812712aa0ccc0f191db129602b46fe401f883a10847d84019838a186c30680190d9a037c1fa801f041a257a00fc865003e071430d860d00321b345a780112ace556c0f343f5838a186c30f86230c2a1834617420d94564da206fc8650032071430d860d0d9a02dc00f8e8b01bd00664328019016e14848d381c50c36185431180110046216c2fa90870e0d071621d80b70032113c9df88ff038a4de44b141c580324efc4cc843b016e00642278971277e23fc29385fb087a25544b193b707c625e451c899512be054c3e7818716c1019630d860d0da22d3a00cc019169a01944a8806f1299019600c8065128601bc4a34065837e00640e289568033183400c861b0d96186c00f806501bf094c5a7408f87d64b4a032c0b71d8e037c1fa92ba80332d3400c86c106dd006600f80b7087a186c21d8253003251ecb0587310a09006630d801f04a60fac5a7861b003e094c4139087169a004430a860d0fb2079c00c868d10fe4884048401992e22d3405b80110c2a0064047820d1a6e2d44291873b00c92d4600c8615041a00445a6808f234e496c67a8065845e0192398c731169f00443068f5b1d9202940f34b4d90ca43947634ae7a9aa135428f86ca883f107c0334a3992f21e1c4cc409f8342027a269c4ad20b6134a484c76f2a3a0d0241cc5ad0a5e209c34588390e8e1a9499643d591aa4244854892b0f9e45bc1ea813086bf056c63c8e4106bd23ce2d5808d0492458c2b692b7147251a424e91d711e6156c57348e587ce28ca13fc3e111c907a62da827f225e048c0f48663121205ca147c3f9051d289e51381a722792c9e5938b3496870e8c12e4b3d972a01bc54c4b3786be0e441ae4b35a00e1c743919014964f1c64393900c94f71c6c3909014945b06b41b7493584ae363c2a38dc8923b2de431993de91eb1d6c3b18a7a8cbb59247718739045a3eba29fc0a32a0640f42f1435b8e7a04520b2d163297504fe2f8853f0a5a566c29e8f2b02ca58046ba9517027e047c1ad858d0f3224d447a8b270e8619741dc4855aa06178a338c5fd049653242f086710d951c26195891c88ef27fc975415f87ce566c23b90af293e057c1cc807f0bea50fa357d1631cf519761cc87a906ad181629e85f1221a1abc38445518be25322192c325201e40048058a2d1c110d661f3959b02b658041ac85ab0a7a17f43cb86051c6a4e5c63c855129521c0c3d48855166a157c32e86cf11223b2259acfc316574b74764496d9a7a25b2592c3e314dd26264c48aaa96474e745544a0586fa0d945024b0f8366423c5714b0d87d628ca110c50922e61b7c2bb919a842b3cb410a821f04423bc46b295371f952a065868a7306fe2a02586c36506e629ea585ca2b14f12c1eac58cff2461291e2f895ce8cf72e0c5a183711639111e223867a94471dc463149f1801a008c08f89f08beb03542fa46d9830e46fa33ec7cf23a61fdc5c386d916790c4652380bd14450c3e33e94e085f739b4187831105f63922581d50104152c060da8aa495e316945784af78b5223ea578c381220502e61ef80b884eb1d8c094827493df27bc5ba4aefa54a2f32576d4ad16e643ec5e445158a2a) (q (ReplayFast.packedGroup 6 0x202c0af86e30d961aac25187df06650a5e008880b02be18545bc83b303de02941a5839b052e347c81088fd02890a5e0f7815f290e026440586e30d961a942518333076602941c889e7092a04ac14b87c324fa32940068d3305ed0a5e12f82971c9e32ec18b8e9884bf367412f8e5481330044405815f0c2a1f0c37186cb0d561a9c251833316f20ecc0f780a50696279c04c8d1f092a04ac3f18391109a56546998145194a39a42048e46909b408417b8e5f1cd2003418b927d1c8d1f8e72e87df967610f204cc01122361f0c0f780a506960e541cd818f1cba2cec3108581013200fc425814102922ab44b64621a0e254940a246158afa16343e2415f8fbe18843f18813014a0ecc96e815f1016508ca1590670faa0fb449385810b2a1a94365863d013240842b2849502560f3c30a47df82be18840ec87e31026202c35590c328562c7c42a46218fc6204c0af87df109a1aac861880b2856188458f836510ab090c574484d8fc6204c05283b325ba057c40594232856419c3ea83ed124e16042ca86a50d9618f404c90210aca125409583cf1cad026605283b90612173c0c78099029258dc0a247e39026202c31f86cb0d4a50aa3efc0a507664b747788813101607bc89386ab21861b2c775863d0e4a2dbc2f880990b02508a3e0cb9100de2a52337c3ed2502109c3c28813250219bc2d88087187214449f882a928e919be9409127084e1e141998a5506ce0f9c1f589e70f822e1a325c4270f0a449c764864b07da19bc21380a50d1a1f7c1f395408cdf02944f7956106ce0e041f38b888c97021c87e873b049114e6604826b18a113d619784090632336a260c2591b19128e0088b790d96187435291c8880f096c21c82ff080d10e61398dc083df16ec00880c30d9e02941a581ef101610e4af286430ca62824005800d007230cc25184b580220d2c1f691412896265a251cd6314a910e621c809f0d9e128c1c8835e894757040f74439802207bc40580c3014a0d2c222960d2046182c610881307da570216ec2dd12b90f964ae82af05fe13d21afc4c106be3e141868fd086bf130418c82ff1f490b7615783010fc50abe6f082591e9107be04f80c30d9e02943378427055e06547e882dd2c1a408c65b803d04263f1c4ae8ded07323e143a681ef064a10e47e0853911e62b62192c511268630e20f7cf8512ba00f481181411496045c954825306de09f42518d411e520b9c325888f10f607ba16ec1951fa23a0c1868f85073225720cac011014a0d2caf28653141237b4741800b001a00e40ca8c331ac62832157c427013e029406191630d9e12d41af82dd05fe0c046c482af0982400cb069023196e084c70a80fd04b23b2c1f28169109a3c549a193cf1b021444ae58539064921361ab8c39261e269a1f2ce1504b23b2c80b803d20460b7415784110282292c954825306de09f485784a3170e091c79e87270c962fa4807887b021222845fa8e4286bf12d4213809f01861b3c0528411109a58348118cb7007a0d7c0a08a4b023e4aa408d8fa51b123e6c6f0836f0f4609647628f492b0a094c13e84a3048e3c7c325834919362e1c43d872711423e641f28109034238ca251cf1516510d7e06184450c1600f465b80a52046583421390e510aa408408f815b06be052478a84a290ab027c3678d891f36378407e82591e92215499f93431f4630e438c843890ab37842888e33034226ec05889a2909b213418c84c1073213d2426cfa507321f8e7ba82591c2912d60088427013e030c36780a5069657943298a090016003401c8c33288e12d417f87e3209e3f0cab68a3314191f8e6f08195141912d600880c30ca6282400695e5014a0d2c0058c330072084c3219515084e458c3678c471a4e3aac74e8d9b0206399c4cd83a1073e042c08a933f096a3a942f185f30fc61d9c63488288fc7029436994171d421e7423f8719000119be7e987e30cde3aa23f1c0a50776194c2228cb7203e182c80c87c306021e8c7d3902120ce0084553466f85fe3e9c1cc866f1c2d155617f8de089eb3aac73344c19d4e39dc1808e82879f458487d42af9fa20d147d2409f8eee027a0afc0a51439027e0528b7116d2030c367809f0ca6282401c8179079d027e36780c3014a2dc404f8555014a2da47069537196e358c0bc87e2813f02945b882d705a21b3c061815f084e2da48b186630e4e1c64426895d055e38547008e071c26373c3d184c11b16027c6df8f15021647144eb409f8c96027a260d29b09ea042429888551a310abe36780c3014a2dc40af8b69109a257438c87270cc60afc213916304b2130498694051ede3dcc15784f5021214c46a88855a23e4f3c0b88a30855f00441a58e2f0216068478a8039055e058455d484d814a2dc438c86cf02be155421380a516d23804709933f073e362c0d681a1158115562aa80a516cd155605280b114f1130616b80a513a602c44d2415f814a2da470b82590e623dda035c0a52a6e329465b8d831e7e3aa41cc804902de3e9c0358555107d030e06187770982030c0528b710d9e057a41ecf0304d620da41acedb04d637820afcec907321e5421380a516d22d9c53c82d7145602c44ea88371bc20afc168834516722bd40af8b589033029457a47e3814a28ba3ecc02114f11dde19980a5210e2872306ca7301622d5a260c0c3014a) (ReplayFast.packedGroup 6 0x3d949c982148983125455f81910aea23d41f08a82897f084c97a89a8872f10cc210842885cf084c00b939285cb05542fa4117904e525c2d8843107d2045c0c08593097d045e9f1882708620e541c98391072e084ca4b88e30b62464caf4820f1d6e1a2c388807d0a2e164c2c88471216e1f1429380111d6a137c1a580ed25ee3b24893811109ee478c2ad8623022e536425b874b0a36234c44682e506ca0b9a25fc4c1097d145e413843109820fa4a4b84be8983084c413949711c616c48c995e9041e4f8c0ec8eb7189a0e441c984c11d5e3ac418082ff04663af47228d292aa61932260c21d224d12fe15c8b388843109c94093690d561cf48c0956680330be400c437787920ef4548436386c60d941bb837d146910762398696871b2e445cc850f173d0bce31d94fa85c300bc1e842b1a04e1e2c41742819faa20b40de41a5834a314c63741a585fa0c5c6574099814a1aec17994d8805f02941dd81ef07662de404c84a3084e00bcae890c30da61aac17081a51676371c197843d081252a4847802115522aac4148a570ec61efc3db83e3092a29bc2f892d7197e25b20d2c2e1005e430c35584a307661b4cae88427013207bc05283bb050252a40108829290e42c40d24281aba20294204916324fa113c158815f001a125417b80651cba0a042a2861485c300bcae8809905c225042b34389814a0eeca5487d885c302642b384a3076600bc36990c30d56026421395d10d4e0b841c4832f16f207bc50c94950abe00c21c4c3b3014a49f40068567231e0bda170c02f21861aac25183b30da65744213809916f207bc05282e122c62cec158815f097e159c1408a1900610b862138411014a449c6e392f7065e0d143a682e110ba22741c4816922550e261c4838d04261e7482e425f84b2300a101c5b10f8d019672e825f0c2900c60528aec805f00c42518427076607bc052802f25ba20a40fc806522c649f431f8b3b089e057c01c86cb092a1a949018421138e107476280830cca2b4c52181b31529019605283b3005e4b74018832f00ca271c24a40658062449c25180a50766109c017882903f21f542fe92dd16f207bc2f88065081210f48c78671073618142d5922d285e3b120fcc15d211e0bdc7e640658022029453c853d25ba0d2c5608ab5036a4b64523813b026a275403288a8805f128c04c88230ace128c4118099076607bc0528687005e458c59d844f02be069624a83bb15562aa428b8a0c805f004434384a3104600c42138b79076607bc052834b224e371c017908f1556295c1f18a6f245a298c75b8fff06fa080c5068c6529a500be00884a3084e00c46e3882316f20ecc0f780a50696102431d91791922536481b86a90be207e40d2866f005d1026893832f087a0c6418b9021098221320fcc011048655040fc80a5069617c469e85a9235e40dc42583b920421022343c4a310460264515402fa14200ba337c2131d6e35dc1054031894602640f780a5248a1aac8bc86cb0062208c69e83991456159c1848123028a16c43e388a5006e2a9424a82d105ae19bc4d8832514d119be052876329d224bc89095ed14c62b6454a45679456159a2a8c5511bde0c2c6eb455185fa0c5c6f14031894620a43559179073e49142138b79014a0e640189203295216042ca8551061204840be86e32c2619bc9c7810b237919be0088399061202941a582492a82093496291bc8aa307bc35586cb0946109c4148031240616042a8859529522504922809916f202940918145030219bc9c791e5092a02941dd80bb0d0e2dd43ef8a788d0f125405283bb0d0e2bac3efca71015a0612343c9ab05ae2a92337c495014a19ba018c399094620a435586cb0c7a45e41cf9245084e02640f7933f035a00c423484dd1d6e090c3718687148e253a371c3090dc500c601884a3073e109c1cc83a110521aac365863d22f2491404c81ef0aa21a1c18486e320821ea426e9247221a413483f910f0016133c25980908dc73adc12188188d0f0e640528495028a33ac83d92470cdd00c625184270732491404c80a50a7a00c424a84dd0cdf3adc121858d92f62cba2b3c0a514f112fe0528b38894702641d981ef014a128c96e917929b216a435586870f09128e251809903de02943c286ab073e0e841cc90c3037a1f0c5b885670be212545ba84bf16e5159e2b3858d04d6307470885e30e4e131c705458d98e23c3c2f18727098e3c222b3cc7304d6307a251c099076607bc0529163248a2cec0af8495085a096470d8e050a8e3682216cf7b1cd6151c7b541ab828e096460e4191814a125447a8b7480cb01940c8802482bf17c4b1292dd0acd026604c83b3014a5364405815f0dc6128c36586ab0d522de400889e70b5202940f785f10d5e202c1a5843107d60e543ef8d1f085a19bc2c68888834b4aec0d581a514811f7e35081b51536188656f880f15c5102600880a50696449c14b839b1a3e14e412c8ce117fd0a5e97b912705fa0bfc66d425f86320c3498540999016057c37186cb0d56128c19983b3014a02643ef8f2f0c410266052880b02be1b8c36586a50d561f0c25182970dd20fa415889e701320ccc0f79487092a04ac12f832f1b8e1d8c3f88bdc8563329415842978132202c0af911b0dc6128c19981ef014a0a5c20483091e3235f452a89e71206185612c8d908813)))) (q (q (ReplayFast.packedGroup 6 0x439424a8b8b17b22b8c5c78153022a14bc293852d17622f1422a8bba81872a9c55490891555027e039880b002e5754011856680e7003c0439547086610c405283e70351005e0118017210e01cc9e887770acd01ce008800f010e40940aa85b1155a457c452954723b606a43d79257014a077442580250652194ca6b81c104a20eda00bc00f010e551ca2a80a50d9a003ca2a80a5002e30e40178023013e021c452954723b6109c4149203018606a426e891700e5030e213800f014a005c0178087114a551c8ed815b296a07fc67580728047003c04388a52a8e476c17c80170046056ca5a88dd19d6030ca2982e103fe58c41f380728187003c01182f9296a237424a83cf08f2476c09191c12c620f9c4058a33009a2a545548aab07aa57b2011c01105f2003c04395470352008c92088a52c42005c8ed812327a20fa41dd84311016030c08a873d0e7e2574764951b007a182c8bb884b204205548ae83b923ae125451587cd0b3234fc1a940c3801e030c9e8402385f2003c00b808723b6551c01181ef005e0fa448b843100e6030e127832480e701cc0aa811d023e5714618882880e700447a880248047003c04391db05f2008c21482a90a21013600c8aa6801f003c0268222801f0fa41f383d3009a003c061899314c62ccc5968b3111e219f2026c3ed001e01340f78428809b468c411880b0bfa003c061945507da1f5405284e1005e0d2c00b835918f201342c68494809b004429e883b0be2212c76485e306e612bc173810a801f5754061800f07a60dea007c01103860854061807316661f3c2fb800f092a179c29d804d0a5a083c59788dd11ee43945318b1715ea2bfc55b859b15261e1c0c3815311aa03a485485c521da1b643fd84a5164202d43af420f901a13dc53141c3818601cc5998215092a179c026852d2ab6473ca4b83d311b22cbc0dc943b28860f5435c8549087e135a007c00f292e22e2039c07303aa073c007813d066d01ce06181c311b20134a6380730a5a044441d820f06e64a043c2842706f728cc53143738022028c3fc820c838700442d5804d292e209c9f195e92b7e1e9c0e1839310d108560618b30809b030c02695bf2ab650dc46c8a6309ee2cc2026c3d3009a12548e780c321ca575410a8a63014a0eec5988af5163a2c5c55b812b1526061c27d4215809a125406193e3165e298c1b9875b1661013610a804d041e575411183931d91088e519822285cb0e4c1c88c92842b01341078215014a556c09e8b43066d083e2d581c322ae04f43ac877303c5013611191cf0b56030c107804d02f245340be91052436164c0aa85652baa1d5c31d93a105ca556c9d983d306e72cbc5988b3306670f3421b42e58c761b4449982f725ba209c3e4873b23162bd458e8f8126e22c5a107c933044604f41729021041d0b968e088e4841f00442d5813d0696224409d89332326088c061884b05ca083c199855b08122bd2199c53d29921b4482d8af5163a02c42118c0305fa4bda107c393041d0b9600885ab232604f41a5813b109657548e7921b026a24cc1bc84292b7e10c43ed879b0e7a1cbcae781150b8e172c2e6864d077211c410685008447030c531420f885210cc210927d2046070c7ad83330a21045e6868da3044636a2061c2130186045c0e1915703c618fc31c820f05c90cce051956685cb469411a821d1b7a09cc79c42b38ffa4d82107c1170426030c214820f07ce3172107c0c327a1045e06193690186045c1098b79041e0acc75b820b1a06457ca2942b38d9e2de448e86330d2e14ac08a420f822e1b3c5bc80c3085210cc10983ef07ee20a42d89193041e3adc861891d0c66574434b861d0d56060415995e105c9030e06184270426138408b84a32c620fa41f68393160e0ccc67783650d81071614e89c083234e5c41440c38022084c27081911ffe3adc08b802f086202941a580c3002e0d642d883730f96083c0e2878d06f6245c41d8be502aa241a1b9c0110b6202941a5815b2c021e3ca6d8b8510290d66052882906e652a41ac80310f521de498443738faa522c37f820e8323045c218821309c2030c0c888290d361a542d790f90a5602242c98afc832310c441184311016045c51582d11549045e08b91c108f2056c10996312afe0f9c41381c3072e58045198a7915522a5455381d90cd60dfc3ae8eeb0da63bc208bc1912ab6084c052843308421ec48ab81e30c72240462e8d3900e6439431f86270c8627fc9ea8825022e125464380a50e22084c7ad91a529760834a8185f3278e2dec4bf84bf17160dcc5ec44bf879a1d6c6658c29055a31f20c8d5d5072e004428b819121ca0d2c08b8213239e12fc29694c7022201cc03e851b038a246c9a6939107d2031c483920b0e8e371c0aa832f1016248c51584c08a373b2428d861324163adc39c8785081227ba28dcec90426146a25fc51703223b248e7811704260de425f938f0a37543475b44bf8426042c08a891b097d145e10981c2832306441cb44f7879a00821cbc213042b070c1cb4191802243941a5811704260e4c1cc81c32baa10c400b880b0322085475b873f0222045405182e78ff243d210ac011022e43941c983990426070caea80170862202c0c885ab0a7a0d2c1738c57053e083c7ff824d0cbe0554ae941918ef228ac5408215032213047bf42158426) (ReplayFast.packedGroup 6 0xdc6088933f0e8509d60f78249072610c4187800f014a0d2c03f81c11d8a1cdc1b881f184ea2aac5068aa914f2295c0f88a7e86e307bc12483930862202c187800f014a0d2c03f81c11d8a0e64857838904ea29bc5558a0d1552295c1f18af0861f209c346963122b109fe052800f104a50ac92086e504a6292c30f91ac84eb3b241c98a3284970dec052800f14662a645068aa914f21b0c1be81d91dd90546187810f0a421c12086c097021a2aac0078f66821b025c00781512736092c492810c849742a40d9907d1499054615f8aa4821b06cc52886931499025e0118097021a2a9c0a884950be216a40a884950a7a256c55585ff211e06341f59155257629fc12581c114de14fc1ef92ed196905465548aa50d7e2aac3e789e7001e283413a8e2b14f104360118a56812f008c52b83eb2b7e2a9a011c0231016426c01180971016003c5728ae115c6284c4b087cf106217bc1e680a5158204945198393072a0f9c1f48ac9157a0d9c0868c2709f5043624a814523561d8c64790910fd5025e586862115c9008e515802315ca38ac4c440238032008c04b810d17b2525c5ba410da2aa003c27b9497021a2e245278b4b00e20dc4597409795c2525c56040239456008c8aa8ae315be1a4c49290a9012e32e456440978f9e1e1c8cc96290b81008e51580232aee2b7c15f8abc8047003c5868ae315be2b243498a4900462492039c0d702a215143e7880d012e1e0c0078073079a09fc1c384770fea10dc49b875b212e125434981b309c629322a4c2e906750e1e0a8854500e60f34007854914260e1c24a827f0f9e203404b878308ee1fd449b90970d26138c56f447791be025a1c3c127039109fe2a28073079a15240a8880d012e0294007827f14262b241ba89c5092a17c41c38ab70ac22b4c2d3847705a23ed432e8ade8ac305442a2880d0a9209fc0078a1315920dd41c38ab70b4a1f3c04b866b11be22521c3c0970f3a01c213fc54500e615240a880970f3a003c13f8071814a01c4b22427f879a20340d98a3714360f8413f8023086e1254489875723be157c52140738a9205442a287cf101a025c0078a0d14ae16940398a63070e158453f83e1230a438444a8757092a19ac2af8a948ac355fc04b40738f3a01ca2a4ce2b012d151604b80a519e2146e554800f273900460088a268a2f0044467406180220182288c01110211436008870c8a03004443344fb80222142270c0110ec1036600880d8850b004414244c18022158225fc0110d4512be0088cde894700444db44798022236a231c0110a19117e0088b4888ab00449a8443f802215a200ec011003910ee00886f88847004485c442180223d021fbc0111a3d0fd6008953a87df004486943d5802230821e7c01118650efe0088804872f0044971437380224b121acc01124690d4e00891e286870044ad243258022118a188c01122e10b9e00895ac8553004491f42518022180a111c0112909085600890de841f0044a0341ff80221f920f4c0112655070e008884a8383004489e4161802205820d4c0112439067600889208327004485f4185802243d209bc011026d05ce0088928829f0044875413f802240da098c0110c4900960088024812f025c1a581510f3a003c09f8aa914a22dd400c860110262bbc474801107d6435489e8583026104fe1a1800f101a13dc5068a79123e2bc452b83df22aa29ba04bc151001e05cc40684f7141a29e40a88173101a00643ae899d079229fc48a90970b72256435c8aa50a5a025c52b8d792165025e3ae85a5070243bc36a880d0792267448a90970b721ae44ac8aa50a5a1d0c83b85b71226025c24a8af107a61e0c2fb879d001e053c1f188e114de117ca858a9f21da2a542d3928720da157cacf83f50d0604fca094173801e2aa45288b0f17150546555800f14a62c347fe4131877e4c8208ec6bf005e3f4a06bcbbd1776047406b8bb7153210ec008880d153200645b3879d021a2e0c1ba89c5092a1c34038867a823b003c52240d78e221e74414871103de10ca061c1711f61027e2f38ac280e701c405284290866202c0078aa5141a2a9c5558a17013e1e0c1e9815100e624e492683e914dd01c6052842907a610cc405800f00e228345538aa91556285c8b789390186295c1f88a7f02a201ca061c00f141a029421483d30866202c0a78073013f0f9c53f4073912e2164476837503d101c60528429001e01c452883eb11d101c6052842912020fac052842907ce17bc1e680a5086610a41e9880b001e226c3e78023124a1fa400883cd0bde0294219880b0f9e003c21483d3004624943f387571176217c42b89130d8609cc038812306760e947628193026245bc24a8939127a21c436485b5148a284c91c8311237d01c63ab819d030e3b145098ac915aa44bc4c283750b4a05442af817315a612042968fac804742a48e986c8801f003c04388a50046005cb1095d500e224045ba89ef09ee29e2038c00f013e10a41e980731016005caea8087114a58848ed81232a8e43941f381a900e21254061811d079a06145a58bdb17122b8406b8187126e218497994c71771061600780872a8e476c0918017114a5884aea80731016027c21483d307ce06a40388495018604741e68185211202c4a638bbc823b005c00780872a8e027c21483e7035201c4aea88a52c42)) (q (ReplayFast.packedGroup 6 0x19bcb1182e11db503be3378d2b069238842a880ef0ce20c846958edb04661b3c39e873b04921f0c7c189cc8643588c0d2866f087a3b6c1cf83a1064119c61a4810a8c4b003c1e843498cde34ac119843d034a588c2a88adb2c260e7c757824107420e4c1908ed306ae0d2457d80b114b515462a886248cdf09ac2a8432da6720cb4ad0466b9faa586c5f846678cce1c74391901c8ccf404438a90128ccb199438a871f1d463e7417f8fc88ccb3f3c33282ff1d421c6475246659f361c647d143438f160d0ca7a465f88fe000232ed4b1077d18966d383011b6d188e9a390788c4312e41d8461f829e541a30ed4a91055185641083be89831cb439c84c08c1f144c5c8460d80de2e6a278c5fb09e10c862679080862f1d4ca914315862a394478383191dd10c5618a8e9f062e3a0218ac31506423f122d1c6f3071914d608585348aff08dc6304525abf213ae8aa9554871b053ca7a4373871a01bc1b9445f8ece157a20dd05b0c7a1b42164c13500490ac615892028203179c8468100812f029404b80de83af24142ee91b482d3179c83b411d8a5e4ad204bc0a50776025c164811d03de29e489581d72379047608e80a5012e2094585411d812e02941dd8a790042421c5b9811d2a7a05a4560411d814a025c1dd8a79004228a45ac82c9145e421c5b9837516ea04745b842c9814a003c4ea8a7921ca4bfa0b4c8250835025e052845f0592025c8728a2e812f1ddc22f82c9014a025ca9e89ee812f05a422f82c9014a2dd43ce91bd210e063486b908f012e4a444b5883916ee2d645b38b3916d657d45b2445f814a067c53c912b014a003c530441b833e02948e0942b2846490453c8b590daa1bc43c08a7d1672061c0a98b6b017a068c43684eb112e2d940da951113aa4dcc57a43d7a2c6136a164c0a515810a0e0e786430f72064c64e82468317117461641638d62094a06dc0ab0506058c29080d309562f1c959859308d64f6c292870703161ab486e80da82c702ac141870b01a20b24037857f1732106c5d287cf1faa28ac0fc81cf031a100448b95f92a5606bc0b1845f147e211c2c18705008200e42d1864f2aae2e42141c57f050602ac0fc82c900de2e941eb8fd51456106c1e68ff687af1b5436b8dd317310ed61eb83b48c0b18fc42942c9a2aa02ac2bf8a8b03f20b24537441b8afe106a301c7211d4917361378c1c85070a0c2bfc19f096e134e0398096876b44444234373953e143c54a4283815620b20e0cb270e3e2cd20c5c18b286902ae29680ab022104de3a187450d1a20aa055c0d1018a070485580ab0d8a18fc2f885cd0a5a073c14190fd022a00e49d1823906e6079c30180a519320ed409b872f23c210cc0d841378e8e04dc1f7856117ee15fc3308130876b029485d86e10c090a0e0e0863f0a5a4e8408a41c1815617c429694bb13fe4ad4823418980de2e8a09bd2a9105502ae0558137001a4c640c4854301a6034429681cf0bfe27fc0f184d30c0e18e43a18749076a07020b2c283140e20c45d141378a5a073c06580c514060092055c0c5019614b40e780ab026e009402084d6826f02ac29681370e8618e40b2800d03cd059606580c50156076c05281cf004a062406885ff0a8614fc7ad4137815604dc0558164876b1ff43874137814a4cfc7ad40ab818a032c0e780ab0afe160409b85a90d1a389c30681db004a180c3e1872f0a5a073c26a81150bba08e41da460d8a5a183209bc52d026e1836501927c8b6704cc8ed41378a5a43f429692b50156073c0ed80c5019600942d9813705d90ed63308bf707e902ae06880c521561b1431f80cb0a5a073c05580db0bae13242a294c700724e8c1b9808703ce02943018c990ac20ed485d86058c0a01bc7c386bc8c0b2aa4553875b15410ed605280d1076a06c2301c33529fa459a0d8c82b1a0a4ac206dc5ff253a073c3018024815714b495a852d0c0a073c0558311018a0442055c63f0a5a18142f085dd0bb217342ff80db018a02ac9e381b08c0b17742e686038082135206dc5dd0b9a073c0f3802501b6073c09b870922cd18060338cd68beb18b423d864924c11706316847f044d005e0cf8016868316a43b8875906760d0434887088b33019c7da41f9954a2f5455c83cd03f207bc5db86cf0b763d4a147c3eb038107e655c8bd50b32020c9e685c1149a06cc1e681d7051e12dc039802283af02940eb83ed2576201c8aa8941267e3e7c0fc45c19016251458645b7957216d656f8017802e020a2d3c80b1faa56d440f4599957216362b38017802e2c044fb45758aca0e1a2b4c83704e620f22b3cadf21ca2ae22b0c3ef0f8d151697586ae89c709c470644779d8a199c04144378caa32021c4cfb10f463faa1c3c49504c3098413782711c0638542a38d9a852b32641c3829504b239842a38f54870f09bc49a437b9566003c4a7430f8ca6190c9d0817884ff0d941be8a3684c30a541398e911fbe151c7f9424b80ce3fd2104ce2d041107c6764824b03e20e641c980a504c2183c13680a504c220d4187945d068a09fa187c26b1c0109fe0528b5884c33c9c76d82ff04c236d478183450c1909861308b5d0d862d5a0f8c39303de47040f842758d6204c2125c1ef1d920e4c13f81f1849609d40f787310e7e0c3c1cc8393014a0d2c007811500fe08f40e0835703e23b1213ac1ef04ea) (q (ReplayFast.packedGroup 6 0x1e7410991630ca6065402a8c3f1b2e096407b8e62832b000405280d929e21d4405986432a2a194c1b68c4301ed05be3ce82131cee39c411e89330e221a3425b80551ce9000605280d929e21d4430c94fd0166190ca8a804d00460024af282131412009c8b180970ca60bfc0e5816f000245e41e782af1f2a32b407c839f0726178c2f984b7267a0f447cd8a19092a1ee40ca806a8003194caf280a522c6008c02680d929fa53c404b800905fe072c0b7879d04261c44346800112660f3c7cd8f9501f2197a000d5e5141200e4004804d0d1a091c38880a522c6008c06c94fd29e2025c17f81cb0ea21864059879d0426002c32184b708ba0964221839f248e4d0c1fc800107e21cf428c8aca8397072c06cc04d014a458c329962507a207bc02680a522c6194c9dc83f107a216a40118009141200e400595e5012e1a3412388fb104e413c06c83e4839702cc05286432a2a008c504803929fa53c46ac8beb1a221d4412c8d4501ef0e7c1f885e2816701343ce80092bca084c5048039004e002c0529163012e194c32185cb062e072c9dc828d047a24cc34684b7098e091c07b82ff000234bc6ab8d531a2219b412c8d5b248e3512000c2ff02de1c4425b845d04b203e4221961324aa27cc09580011f263e5c718847d0165000602a800109023e4222ecddf00aa3772221cf4700aa3d1207bd5e5141200e40268653014a458c146823d0d1a091c2e581cb1266131c25b87110f3a084c00580f70e8e491c1b6840700aa398c12c8d96880f348412c8d0a86db399412c8d9881ef01340529163051a194c1b6823c800703dc6418002851b172c0e586190c26190c32980a522c60c5c02680230012282401c800b2bca025c1f283932a0642bc14682830f72491c41983f905fe3a747508d271d4a011c70f43f99f3635647ca8fa3008e38ca146d503012e073c25a83f905fe0a347d343f99d520a36af7845e81df3aa438d860281b308ec9238e6f0e8219945c38367149901360118009014a458caf28a090ca6190c7e18779051a482ca2583d101b208f43ed883b26424b0402683e708d1013604b804d06d20e0451b40d987a200e4006800b012e073c1f282532ace42bc06c83cf0aa2013441d91b3135d013604b80ef00990f3e2aa8d9a81b30364288848a80470f4401186430012194c04b80a5080e413c8b195e51f8653ecb128af70b75008e0048a09007257943298643039e0e641e7879d0726156412383d10f721a341ac81ef08ba110c4f383f9004629522acc653012e282400583990d72491caf2823b0cca0f3c1e881f9104e1d021e7ca0900160294a258253073257940048393215e003432981cf0ab2025c1e78b8906ce293a2acc0970aa30da41c083cf146d008e0d9802288bb117404b448b83de41b4822445d84e61172077c0ef2ac111766f282ff1b410d266ea825b1c2d04a60398ec480130d2409480a512ba0e64223861b07a2122c21380090c32512c22e94f1104e17c40f7448b86920f44398895c832b04ac4f3400987a202941a4895d1412002caf280390aa2091caa995670732094c857861b088e110c00680090776194c32181cf08620ad40ca880b0f72482c3bc85590a1a04540b3873f09151566005825306de43548a98583054e4c841c689eb00421b0c4cf455187a20d244ae8a090016559c221812900724d0c0858a2c896b1ad4a81814f0fd9117e6828fd50d1a091c9238740888f222c6064443941200e4209c65302f10fe60fc82d70d410d26227834887e3194c0529163047a282401c800907e2579207bcc8301ed0d2632980a522c608f45048039001257941f88348847b029411e86cf07665894a6c43f1814a0dfc1f885f1099e1de41e8868d27961d1c21883e7189d0fc605287db07a224cc1bc93cb29b258ac57b821086ff0dfc1b687da86ff02942f8877906db209c1e84349825257945048039014a458c329864303960c5c30c875112660ecc1e894c70692109ca7b824707724d0c5164349814a04a432983d1141200e40e583b31266531c3a886130c86458c18b95e5096a0c841dc83e907ce32a415a887f082d0c8639883d08253282401c800d001602948b195e50ca6173c2ef85e106420e7c0e5874f12660ecc26a94090e7a14b40529163039e025c15a8ca9079e268420b93b913e604a46c982591cbd0c861cf895c84eb193c13a423d814a512c8bc41a5888e117cacf83f682ef0ba419b416182b61e3c2d89658820b1e3c1014045808a0f44b1140fba67e0442022c0450cde588c21e8edb072656fc1704045808a19bc76f80fb001e588c18480e5084e06f43d083eb017503960bb800f05f20d2c28080e50eba145207dc66f008a0c2401b8edf05f20d2c07d81051d8a05840ae804f041a4bda082c2f90eba0e041bf836d0f46287c1ab823d1db103ee3378edf2c46109c0de87a11d8a0fe41f88a4f01df0d9c49640e5801e05dc28080ba808b19bc07780450a4634ac08282332c4610f476d810f2c264cfc7578edd051601249ab83930e3a417c769888308260b6a022c3210cde03bc2918d2b020a08cc76f8309034a588c2a8843d1db60e7c02280e51daa506c2ac841a81cb12e407d8249139101161cf80290e22041425b83d108220e844548ed50c6211f42218621115e22c426f8887108a0b6c53388ab04fa01140728e208643) (ReplayFast.packedGroup 6 0x111c21a827317fa0c6460d419b9892306c0cd8cd282d715ec2c2849f070610bc0d5857b0b0a127c31c8383085e150429e8589205211743478691028e40c43bd932304c20d5435e816b077a29da1aac53d12a62f0c1dc42d994ca0b641628a6c8357161c2c49029194a1a3c348903103de06ac2238b3706a906ae0f781cf0bb2161c9149323105e2004a0081aa886b111c622831919f910be2e8842f0a52175c2c285c90af6136c93e92f50072127c3488539005e10d22e8c42f0a52175c2e480a509b614e622e86468a474ff46668bc319a21c54526451b903e20bc680827119ad12e622e8146868f161c2c4835d183630546068c0b180a305c5fd8631068e1e8c15682d713bd117612c8257182110d6922881f105e06aa217c5850af6126c9d184988773125451e806f14150e0e01e953281af035c4c7403380661cf439c872f04b209bc04c8f5907063d72189c45d06260c646ca425f8a72095412f43b1a5ea00048f0431d955e2a0c1ba8a0e861709641378f54860f44b454c80af135507366e682571bed038e07182571bee1c646fd40e39ba21c646e640d784d23002032c06504de038a032cde704d236a2022c6cf00ca24cc35586d10e2218fc31e842f104a1cbc413873d0c76189c31980451f52099c06b83cf039a0e8c19c41cd8d9e019435586d10e2218fc31e842f104a1cbc39e863b0c4e18cc022842881af189c17c80d7075a0e8c84f865f001e0ee206bc0d7063a0c2c1358dd881af035c768826f1b4d035e0e683070e9a3bf477b8ef51b561924083847b006612e421a83b101ae19b2022c097073219bc2918107008a146c7788db71e1a3c1478b823500660e0e25c8382808b3b3c62a80448a370734180874d1b523b9c7758eef006612e423d86490cda188421a80d78eba035c36e8a00885f019439880650d561b4431d863f085e36e47d483eb00ce1f741bcc51b0a290d6e1f3946f2a8109fe1348dae813317447ab408fa27202349d0406581324a04499837901321b3c0e7863f0da204fc032957f011e4f8c21483eb04fe003c28a80bb06b605e46368653092a0e563ad8c9886b718fc0f181cf00ee02344f68009209e0ca414a93d5092909fe04c89330d9e18fc04781e308520fac368806527c6507c038836e811f1b3c04c89330c7e1b4403281cf06f204fc01c803d02f2023c19592bd08661cf413f408f807a00e40bc80990d9e10cc30d873d011e09fe08a836e80cb0f3c811927d27c60034a0b8c9908525184032409986b6025c05286cf0c9609dc13f843106f224cc1f383e907220e54204829720aa4b7404c887f160631341bd464b86b6025c05286cf12660fac84784310812209c96e427fa24e025c13b836f08620f9c1f4827f0c960dea1adc0a50d9e49f422780390cca0dbc08a8cbd06b6149c21883e927691996052927d001a18fc49986d10d4e0fac0c6908f241d197e762875d1645186e94092f1008200f430cc2950929180e03b80088beb06041b745eb87da0eba181c3032255172e3cc946d0cc117061c884308953184430384a8825304a41b745bd827a57fa2d2c277250114661c0851884ef09dc0078ec9005e209c412809707761ae44058ec500e628ac5068aa915560e042d2875d0bd61e0c953427784ee3b240178827012e0cbc1dcc5150eba02ea13bcec9005e209c39e8427012e029431d92df0ef20dfc3ed92070772177c13b82968b6f12dc2b0c00f025115661f089308aab28ac4218a5707c22aaa2a8ca2b14ae2c9455545199456283223bc477129d131e2d58500896b16042c88aad2b1a14121ebd50307e20f5a254c5a906ed0c46520913f062110ee1018828878f10ec1e383c9155110ee21d89d489471634112c6bf0a29086e1128eed04363ca2118c58d2799089611282311d721c4c75d419192160642245c63f0951117e355886288bb370c12b8de688931174137844888bb4ac45a2825925923d62224c44904ae370a224c2571b9a1e946ea40b7816e29d2221c5b12bd110ee97f8a7887f31e8c05d43f1a156002c93e43e58e764da21e7c0b7079e0cf453a43cf879e202c4128a7909ee2dd21e7c09708650e0e38b85f486ef0a4c2b0436d803627c218fc31f0ccd0d6601685c0864b067c2db4317878e0dda060c289018109d60e98274855f23141a5429391760d2a146c699069509ee0ea8753026108f6a07843a8397084c13d419585be0c920b7c0a509450546037841109da0e0c53440f983a6184430c86ab089103de4ff931909ad03be03783cd078e2d8a06cc2f9130d02ce54b806f172501ae6448c8d0fc231f202ac0fd020e3822026c8b72111009e1388e068047012483585bc8013070c1db40018ca6190c0528a090072008ca8a80b301b253c43a880010012349c5f180f7080d002632995e5014a458c011804d01b253f4a78800102de18640048213141200e4013800b012e190c0e7805522f20f3c1f280f90726094c74b90af068a2e1c0ca87b906b201ac077845f0d424cfc0a881ee832b091c923866480ab000405280d929e21864a7e804d0f3a008c00495e50426282401c9163012e194c388868d048e015425b8933079e0f9474e8ea101f24d0c1498e1e80ab0134af2868d0e2200043ce8023042602948b18653032a3a7402a8ea0832b0134af2868d0e22000405280d929e21d4405986432a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x9044198511021626d42ac89e0876f43948598a3687230e3404b8391196e0c361af8273061a36421c6c739005d0b6604b86390c6618d41c682d9211e16941cc804285b318cc31c838310160e341db86890c7218cc34082d9077226041c683b70d02560c1ff882c85b30ef4531838305b20fecac18980877b102c41643b9814a0eec2058020876f20bc1c687330c390e3631c8635071a18cc052860b20420e460218096871b18e431980970c6a0c241c1c3991d910d261e78b7086031e541a4827304de3fd4000901f012e09647bb83991f4e0c047e943498692385c1388dff012e000470d83991bca0c046f8435d86ba008217fc26d266e3c9c76d827305fe4fe2136c26b04da37b417e883486d717c435742dd92ba0b7412d8ecd08710c361868de305fe37ba186c319061a375a072c001012e03941c18eab04b60dac70a43838002039404b8ecb1b1e0dae18c895c81cb025c12c827305f23dd41b58e6729c6182c4ae83011e92408408f8391196e00f417c9597029204142d583d101ca47f21b5c3191e9d095631d814f22f2100c32e4147828e095412c8c0083170e4c1cc839f03150d962d88ad086bb1c447ea43558d564a0212ec1cf03a609721a6cb1315e62c445848b050f9e1d8cac9434784724e3a18ec3cd0d9e3f9217dc9090ddd0ae6af48130855f14b40f842759a26342c18c8d1a849f04bc19b83ce841b13b41e1820c8443074c127838c84330f3452e420d89da0f3454741df8b6211520d5c339079d066e04d89c282ef026c4d9416b813627f20a5c09b139d04be17d8e6c824b54dc3e440d7992e035a08cc5b10f1e24240ad8d7d05d205dc2778239274103e61cc827681e70fbc101409b81361fbc51589aa81371ca404d89e4816f0f8c110409b8fde02dc04d8416816f01ec4d0409b8136025c4d5883127ad026e03d87ef05f2026c05b8045135621044de812513d60fac4fd83070d8638046cd87f11c260fac0c686a1211e4aa40d688ef2b2e338c99f93cb1b7e03cc6da8219139502de04d89bd016e423c4ee40b7813626f440580b707be578c4e840b786ce026c4de87ef135606341f585ff0d4201ec405812505f20d2c27d81451cfd026e0d989aa80f7026c03d85ab0fde1a8405b878f07ce052c47d8adc816f202c03d809b276627544d5884121ca26f43f786a10b5627741f080b7139604bc1b281d91dca0e4c89340b788861e9c9d982af23c21a3443f876d1ebe1084022874080f701ec04dc7ef082d01ee4fd89ab1016203c0fc84431062029447e962b13a221fc15c89ca80d714f42a196390285001603589ff000901ae002806b014a458a035c0f9000a14f422b85d70b9201ec035824709221362035c07b00d61a44347851a80f701ac07c80050c8a073c2a085850b0e15ec25c820d248a200c330872f179e2fbc3008d050b9901ae07c853d000a115c0e785410b0a161c8b180a500d612e403d820d248a0fd491e866106d61cbc1d1842a80f700148b180a5024e01ae00280f9008214f42a1806b0232091a035c00522c6029405b85870b1203e4194835d0ca6026c347820d16f601ac03d86bf0fc2329c5c3407b800a458c052807a81f3026c29e800508ae16142bd823b047212842669163014a049c44f865303be306204dc09b014a05aa04dc09b01f2001429e93310c8a150432989ff041a1a3c25c82750a4609c403d40f98b0a15ec0cd84a10136001429e84570c8a073c2eb85410b0e17243ba87c913fe08e425c80f909b204c464886608337026c0b58335000a14f422b84cd024d05ae8b18004824f227c0d5819a8137026c093816a841b00144ff84b90cfe200a093c00505d2458a04dc16b299e0ca4002853d024e4cc424785410c8a161c4ff8d170d1e19fc05b84b910060e8c13a92030a46026c1a68419174d049e0b594cf065200142c385890af61f1c4ff94a7016e14f418e845917b208340938a50841b31243d18c4082d702c40029163067627fc020853d08ae150c2c2857b099a11740a388030cfe128408cc08d028502de658826f181901ee44f8c18800b001405b80a500f6122c058c89f0356304203dc5870af602dc002833501621f1c2c28499093e029422e8147065200f4217854303ba01ec0458239041a0d1c44f816b100502c6002803d0a7a150c2c4863903c651240a14005816e02c419580a50bb617641db8119016e00140588643085e16142c3857b033609c460c880327464e8424c823902d71fcc3304119816e001421785850af6127c24d8119033605ac0d5c271183105ae39d9322823317642ed80b701620cac05283b6816302dc052842f0b0a15ec058849f093606ac08c800502d61cec99184b882d714f424a8c1906aa2a8c0378b9c816302dc058838302d604621c1c53d1512066c00284191819066e0528a14816302dc05880a5033605ac01c863f0a7a162435e94a703c505ae002816a816302dc052842f01610d5629e83550fc2254c5da435583be12ec67487e11991077e60887e1183506ae05b811902d6001405b4119800a306a058c0b103be254c08c81ab04f2306a0efc53d176a2a8c54486c307863332058c53d033606ac24a80b1176906ae4a9811904f205ae5fe8547182902c629e806f01622e741e68c10816f14f42bd838302d600e42b581df24fa02340d5809704c215d435e80b68357) (ReplayFast.packedGroup 6 0x1cf408a81110072028c93e936d2ab503964138825096e158405d4043904a12dc039836e80670ca4488400d8e721cbc23783f4800f00cc0218007008a134400b800d03ea49143538c1309720e941c8400d81f2010c02280e5001a0ca400389ff00661ce439784cd09a207541fa80ff218e158c9678239022a08aa07fc04313fe0ca482391f9023a08aa003c043008a003407f832901ca005c24a8007052903fe2f8928281f30bbc0064033802e10a2006c043008a039400b916328ca4bd4109800d07660f3c003801719320c4c019830a801b011402180e524fa5734006946522c6005c17b861924fa00e497a826d244e0fc2072c6530ea60caca78916302bd02469b684288087005c21483eb000e169201dc01704ce3ea4007842900ca0fac1fc4021a9ee430a00bc3d1007600bc021838307a200840cf804304ee00ec213816d005e067c04b8569002e0de40d083fd0d7e20d417e8f0b1c4a1c6499f8f10808700ec07c83d1000202948b1803b005e07bc010819f084e05b404b90230122003c52380e505ba010c00b8379092a128c12987631b120644a2c8fa5068a24c2072c0a51221024601781ef064a024408f9596812302948b194e30c16181c8118001012e0b74048836b028902460cf809706f21afc6c481a10b0215f41cf84b7014a0d2c04b804306de05141fb82530ac2197ca7a933f1c85010e5258a4719d500ee1e8803b0002209c4128021033e202c02180911676003c04b83790cbe3b142b086c30a323f42048c03b000200840cf80908087025c405802107a2209400c803b0002209c0cf804301230244072409b84b60d7a021c001014a458c0918b3b033e025c1dd836f06f202ec3ae8aab039212545238a99060e18a201dc021033e010c1b7803b07a200840cf827702da0abc1b8404387a2003c01d8021033e09dc4138825084e025c405801906f202ec55580430aaa24c41b48caa80870e64052834b0776056c1ab846902fa47f40918053039215a424a8551049a04ea01dc3d10042067c13b8827104a109c052834b012e0eec40586b9008a00ec007839906f202ec00c875d0b72249455590a9287243c45378a7f06ae08140ad960107e900ee1e88045096e00840cf8827104a04a2010c3d1084e05b404b80a50776202c01d81070136057487290d5211e050467181450b0616242c9803f0492127c07f8825104e0084021873d047a28149518b2e80870f44083809b0076029421390e502ba051486a8589028200fc0b685830b26338c24f80ff04924aec847818d0bfe025c764838300860e84419855b05b208bc1578e2881ff17fc0f7802f1c4617c476494110a1a062a04dc10707a200ec091816d012e02941dd82770742052c0a2853d013617f4411882503de00bc2f8818b06f2197c76280ff02ee1afc495889306460dec121922d09ba3f3c1c083691421052e1e88427038e0f44007810704ee0e6404b8823104a43cc2b3802f06f202ec1fe836905ae26d2083c3d10076109c05291630002066c0a5811f1222565c5238106833705748729596829700ec1e8960d007a2cec00080a522c605b40a5809b104620940cd800f148e159c5718ad9157e1afc80b82d70b15066e1e8800100762cec04b82dd07420e7c0a5809b104a208c0529023084e202c0a28a4b0abe21e41b582530b0211a4a7a86d515c207e45698ac915ae1e4c509417787a2209441180971016197c4ac80fe8137026c1e8414b87a2109c083c1ef104a071a01dc03b01f103fe2da83d081f30f4401780f8807700ec07cc09701ca0e0c17f40e5812e0004072409b884e071a01dc3d1104e209404b80a51016011439e84b701fe00ec04d837f29561aec96f8f81020e03e42b0819a81f30f4405283bb101617fc0108177046645540c5409b90160f4441288270e7a03fc04b83090732449a048c3d1104a202c413873d01fe025c184809b01220dba04dc3d121ca03e201dc80b07a22094413873d01fe109c04b803b001e026c18a810721ca066a04dc0a50696025c3bc92df098e39cc083819a80770f444128045096e134c01d409187a2209441385b7008900ee40583d1104a209c39e80ff008a05b404b803b01220c54083816a8123025c052877925be41b47398091020e052c1be89a08077202c1e88825104e1cf407f8045084e025c052803b0ef24b7c9908e7308d2041c4d0809b06ce278201dc80b07a22094413873d01fe011404b830907320cbc18c827500764b6a13ac09706120e64018832e81ff011404b80a5089e000493e8039022a573451582b5077234bc13a80ff02ed0ad615a838c86330c6420383b9820605c44d043b78bf613ca1c8c8a908350e363bc89a113b24f0c4f9430d812e0294858832d266d08b66b0822d1a59096e12d8e5c85b3135c27c874283e7012483581f28593027405f413b82760b22136c739248909060a7880882db05b41e8423d822a0ad40bb41f1847610da072c0e507320c320b6c38d02da0e641c18cb701c905b621383910f720b641c6816d0da6184c3a881f08467109c938827683e302943bc95530002025c7648c6b05fe156c2ab818b03e215a404b826d1db63c9c1a28c85020608ca0f8c18b049a0e7c052834b006e01441888025023649a42cb836f091a07c4231847084673b24126839f0ad202941a58c85046605c41db837b047a)) (q (ReplayFast.packedGroup 6 0x9bc01d8f331fd64bf471d40559b1636fc7098e0d01ea1c6497e404d81ea4bf2021c017000e027c02b842900c24694a8193a307a60fac1d483ed074e0f9c035882706f201343a1804300aa003c04680bb00b6411c24a8387024642240a0405b801e00e429e85e30be24d042d593d50aca0f3c07183690d8624c4563405580d6001c00b842907d60fb4413871106de017c03883488087015c03093a300d6001c04f9503002e10a41f583a907da0e9c1f3804d0e8615f42e380550a8a4314357934101ca04f40214055a7461d0c413823900aa0dbc8048ec50212016c65940558bf6171c007808d156214ca026c379104e015c0308039002e10a41e9809f000e4cfc39b811106de02ec04680730afa171c2c784d92092151424a875b009a01544fe407386de0de48d280730a7a16ac2f185f1209215949ea80e3078e0f3c361845106d2276a039c495208e1d6c26b8b7b2a6101ae00b842907da027c1d1805700c200e49d1806b0d62058c15987070cae006c0f3833b1052080c254814280d701ac02b80612746005c21483ed03f2001c0e0809f07d6540c1b7808d0a6e12d421d406b802e10a400781f907d603e2030c01700c1015e00b805700c3001c9b4405f9d8a0dbc32f8b2324da01ca02bc0170852017c030811507d601ac02b873f28a9015e00b805f00c210a404f810b07d6028cab3860900d60a8c02b84e50d22078a035c2471a720dea02bc0572092018408a88270a62005c214810b07ce0fac00780070f6e1efc3dc8575007a01ac3d683b680af005c214809f00c2042c05195670c2218241f583a305464cfc08a8007021a4694007805f082214ac2968521010603ac9da81e303ce084c82282f9010a1e7402b838f1646227435f905f191632b459f8cfa80c3039c17a8017000e04344d0805f144a09740bc803d020e18e4a71813300c231b4091808f08520f4c28a83ed092a27f408e90890b1a209c4fc410da34a05c408689b881cf027c0479503020e18e400b8429000e0974051933f07d60fb4a05952901ce56340f3873f0bf611b404288290f6e1efc257411d857e2742086c17104e209bc68c410780be005c21482471a720fac559405f802e10a404f81070216027c00b842907d60e8c1b781790ca6017c31c8ca504760e1202fc0170852027c086829d07d60dbcb1c88490b9e041c17a805f0be227cc08383d302f2229456281230ca6145410180bb21120fb44fe410d8afa17fc2c785f4810b01ac093405f813e005c21481070216001c131805f03821d0c118405f813e005c214810705ea042c00391a5053a540c1318535104e04341f5811d2ace1844108805f0a0a14cc4fc807901090476009800b042251e4303853313f2079c0428179279e31b42a7410d802e4e32083c3e7106503fe2a985f281f30afc80440e38ca6079c1e7860b0792562458d409f802e001c7ad405b80b61b0c1bc40918e461c7c7f1403b9fd61c647f84021a81a09c412b8f74800f00ec0108017085202449b6931d07d61aac003836f01f2093c8bc80fe8123024400b92810852008402284b7000e027c0718825104e02ac2b040e3800e027c00b9281008a038c41180db07d2043480440e3a83a3b1204fc017020e0dba048c017000e041c01d802106de1e7424a8045096e005c02d8b2313ea0e52047c01727a102164d0837524f500ee01d80450be2008400b80850d56023c3658b7922f2430ca648d3d1f52099c2c190d50cbe11dc895835b2ab5023e042803b2489021601d8045002e4a0431f808524fa0dacae685a928961b2a042c045002e4a0431f8c13007617c429e802103a204741b78085022a044401c804f03862432042c045002e4a04010811d0be2133497585a9002e011425b80070bd604a201dc021002e074402284b7000e2094413873d0076041c094403b808a17c425b808509aa114c09483eb0621008601080450be2005c047856d2502024404f4021802e023c07192810d5600848bc88270ef100860228017011e038c94086ab02961344010803b0b621f1c214914d19d64db20a5c017011e038c940814b0123029c048414b811e027c071d27d28ca56a204fc017008a001c94080d7275202142f183a90851023e0ae955b07a6003c35c80e3104a023c1f583790176052c24a809f0281052e9b680a7008a14f42f885790b7a0ea42c788a8811f011407186c70e5e1cf439c801703a2001c940808f029600e49d08077047205b42f8813d0ac615e43b5914d0b2619841fa416d802e4a0439e81d1000e011482395f10011052e02286c72502023c0bc88a518da04e42458653208e091caf881d1008a1d541fa82010011038e0ae8007008a005c0a58139027a27d419c92450c7e078c0fa8c990d4e05b407181770dea130c0b781b906f105de96181cc82df003c26180ba81c7001c0ae800f0462052c09e89f50672491430280170cc6038a0b6c01703a2180a071c0e304b21c641378f5c8297005c0e88007066e05e401c92450c7e078c0fa80770295057600b81d1000e209c5bc815d066e0cec85b817902de00e4922815902950576413801702ba194c1aa917882bb04e42d88827002e07440038339248a18fc0f181f5155a052e353800882832a6c555411d802e001c083c3eb075d03fe19f830280b72094039405780ea042c02c805b00ae22b412340f9a48a) (q (ReplayFast.packedGroup 6 0x46c08f836106c50036103800c80433f543ea80010042207c7ea878b10020134152816300164da404d881f004201347ea878b10020e8c8f986b1012d00860008fd5103e56d403380210fba1e2ca928b22813735240f14097903e262c1ea40938cd6207a047c001083e4fd203cc8270636023c5548001011e01e43b887bb104e20843ab880b2aaa055c85b81230ca64a040e9850107a62a2c55081011555023e03c87710f76209c4108757101601bc306818913ca1cd45d281690bce06fc492892f147e42a489081570a0242dc1e9812322da15bc2a64079904e01e403dc3cd031101e64138a8b07862aa2039c0011efa06aa007c00f0f850116000841e807b00fcaa6400f8002003c340868d1eb64da40f19029007a0e8c19d400f800210a4007403183c640a401e8548801f1a04346802f03c640a4007803d067500be0009368801f000434082930c2a19dc34681e3205227fc01e86750682005c1d6812704c20eac17781310d6a178c017873f001d00be4ff84d70be5005e0008f5a801f31641804001811e01140008fd5008a00bc049400187a2011401780a5001e0f44000804503de01e400b809b2846421c2c0836b0061011603d800f0126000405292f524fa519403c8017012e0f4402291e12b9a01cc0188495025639a412c8d9e81373b2c12c8ec28127003c0008079012e0f44049809b002e1702049c3d1002e003c00084450c16029403c809705ba5624218407babaa0f42039c9e9011d00562bf822c801f01ec00a8079014a003c59580791d920f440078079012e029420483e700e60f42007c3d10c1601ec00a8093001e02a40b5808f13d243940da95628127023c00b91a3102501ee03c91271d92023c04b80a507a200bc02286c50d8e02a4049809f028a01ecab0837d11b1027e03c91271d92025c14b809f09e9024e1e880791d9200bc02286c70d8a097c0a38017012e024c14b839d0736027c454832f23c24b6c018409387a201e4764802f008a1b1c05486c5224e023c04b80a5028a01ecab089e906ce2394496408f87a2024c022808e815302941a5801707da0efa049c08f00f2005c0528785012600048b194652b9a1254017842d076209640188e1a813f029496f807b29f5024e052927d011f005c180404d809a207a042c72514f5020eaa8901b0e2a406203cc07907a101ee052834b002e1e9c2d482b880f30e4c039c017086101c6275898080d70d44098405f8b02480202dc0ef06b9015e31d94dc80ab091c0fd824903ba04fc0ca404fa67e4a4a00dc2191621005600b85b100aa00543c7906102b62cdc1e886552ae9005602b80a5065a18942d88017002a57a402d8055014a0f4403588fd0416015c989804f08ea006c0bc8017014a3e3c6758ab301c2085c17a805e80d7016c052805700aa0f44989804f0b62005c00a95e906961d9c3b6813f00d605e429e855b012e3b24635818a80d70fd4022406187f6560a027c05b009d017e03d89fc80b70054b158326809f005c02a80a500ae393404b804f216e055c18d843107260a5a027c5b1002e0054af480551a060294027868b14d62acc87283d0809f029401b953302ea16c400b80152bd2015468180571c9a024c027916b00b61ef45358ab280b73134559401b802e1e2c843919f0635005600a801b210e16c402a88a50302163c8af80171ef258e49bb80a500ae4c4c23a801700b6085c559405b812e279c4c986a1015a076408b401b8b622b3400ac3d1210e01540f7802f21ca029402b8e4d03f2016c00d801500f23e3c442855b2821006e052805703de0154017801b006e439472685b10696005c0498a5902762a7447e938f00be135c32084931595017e0fc802f03de125c28e8705012e0dec28a81d90d7e086c785401b803633ac4428c4a80b7015c112830c80af0f4404b80a500aa005c3e1902900ae1cc421e4057802e54943c4911b193e029481090b680ab005c02a961f07a2015c02a8001002e025c17082e50861015e02a801723dd015602a8789014a1e3c810878b002e0d9402b805b0f6a0f4400b80a508620fa478c954080b7021c00b809723c21f0c0fc823f050206f421883e90d420b2c3744057914a015602a80171ef21a242d880a5155a457c1e894e308620fa492b4055802e47a417085b1014a04941908ec8809b3f54405914080873eac5af40138d8e0efa003c0170852005c003936900ae004c9d086430c1232844ff93a30086027cab381c50146029c1328305158a4f54002804d00aa321c55940558c12559c05493c6809b005c9b489ff156617cc26b852905a21632021c0170852004c00b800704ba027c9b4805700720a3c1bd93a10c12003cab380a317ae044429782d10105004e00b842907d2015c0308039002e10a41e9809f000e010c3ab856b0ca60fac1d483ed074e0f9c026933f024e004c02a8659104e02ec1bc801700b611441e682bd14dd016e4fe83331355015600b842907d6027c1d483ed074e0f9c009873704620afc16b89d08027027c0b1801b00264cfc3589503001e04440b393530e6e17ec29087070bc603fc32b84f0809b027c00b842900ae018402180390ad6194c1d383eb0656540c003825d009a028c02792ad26be009408481210b2613f2026c01700ae01849d18239000e104402a827304e237dc6dd8d870e3e013202ac05501fa) (ReplayFast.packedGroup 6 0x477a40a980023312052c0011fc5027e0008d14813b00046c3409b8002351a04bc0011bfd02560008fe8810b00047f7408380023cd2036c0011ae5019e0008e3e80bb09bc1398006804f0174000802704e637d2013c279004d0176003826f1c0d014e00080b0809702140414049800209cc6fb404780de2e6201ec001250100ee000934e805700046dc4023800230f200fc1ad0635001e000824b000e000400f802b00462792018c09d00960a2447c81ec80570004015402da67e005a015c0fd1bf100a60008066804700049b4800100463ccc0158001008e00a401d93a3007900a600080291c76011c7f8829b20be220c14880ed003e0b6a011c02d0002011c7f88023199a333c38d803b1fea07c411d86390f5616b43dc87b700624dda023c001005e011c79980231eb6196c1509041186e51fa023c0010092011c04b8d6e809f18d413d404980023d6c0008feb000200a471d81ed10fa213c144804b004603b46fc809d018202fc26f81a11fae0a9438587fd0495011e031803d821600a60008f5b267e000401e81091ade37e40148f5b26d2008c0768ccd199e3fc4016803b00923ccc061804680930a7c02e4047843e01241458876807b00040238095000e3f9412e802303f21c743938ff11fd6193c31b804f0d2e0dcc06480cf01a6027c8ed813b0079013e000804e808f0004023804f9fca00b43938feb0e3a3fc404a8007004620bc0008691269a3ec4799821d1b65011e0008fe5005a0254003801f0c1e135c5ca402d83f2008e029802d021e00b40298023008e4d340368742805b00040168fdf00a635bc023852f009e3fac23f8237162d00b6000802c80db00047ad9565021d014e000802300a6011c036852f009e092c9b480070072581c04d830f1fe6188c0528389174101b6000806d0e86025e9d1936880db00040118053008e4dac1508f5a804700040118fdf005b011c4ff936880470004799802d00023fac0118d6f00da38ec08483711eb501b6000862d0e2203b4025828903da4bf4156887d0822213c0338df9025a0b22016c00126d200047998023274635ba015c21d1f61008e0008e370002011c04b802b004611cc0168fdf20924da2016c0010e2203b41ac847d1fd6013c7f2402b800200b40158fdf13fe3bea011c0010092011c38880ed00da211447580231fd60d64317822703e63f7c77d862b00823fcc5fc952e80470004076824b00021ccc0118ff0808f00bc00080a9008e3faa054c001015235bc7ad8df90426025c076868f047641247998fdf009e3f94087847d267e38f47f8963b107d013e000873f0495011e00080a91ade3d6c04b8663048e02ac71d810f0a5e092c824804f008d02ae99f88330e86423c29382e2815300047ad871101da08e411f8f331fd6029497e8e3b267e04243a140479fbe011c7f840a58002007a04bc00126d2025c4ff94ba812f0004052824b0a5a33346678f5b297635e40279255008219143a1949b2a9a17c429f8221012e04da052c0ab014a021c04f40a5807214b407b409f812e260204dc039068e08e430381e2812f001c04ac00104950196000869c80c300049b48739059d0076923865b0039017e000809b26210036006801b800e0004219400d8002194c94086ab0c761b448bc80d72752074404f8db90e7a1ce402f847311ae57c404a85570ab6018461684d504aa177c41587b30ece1dc41fb806500360f3c935800d205a025a04ac00100be11cc46b865325021aac8bc809f1b721cbc39c873d0c761b449d480a904a6088441587b30f76006c01b80a5012a542c0a294d90292184c328401b80020194133824903ee08d420c801a8153000432992810d5618ec3689179013e36e439e873900be11cc46b806504ce028c6758095049207dc11a9255003601e41e1815080c315742ad917c80bf000432992810d5645e404f8db90e5e1ce439e863b0da2035c9d481d100be235caf880610ab630b426a917d0442177c41587b30ece1dc41fb8065079e49ac006813b06c608141fd85ca80c3000402f865325021aac8bc809f1b721ce4133806500c20254124823514be01bc58240958002194c04f8db900be4a0435591790e5e1ce439e863b01ae4ea40e88037014a02549178110812b0934110882b0f661eec0c9805124d600943d8809480c30004329809f1b72019402f80b325021aac8bc873904ce1cbc31d86d12752048c35c83cf028a1de4b1794d919d60bcc7c787b30c26094c03080a9014a1934a8584708153092411a8b19069a2c541e08af880bf0004054865325021aac8bc809f1b721ce41338065046a017a054c0010ca64a043559179013e36e439c873d0c761b4406b93a903a215742ad95f1093a30b412a80a5034a20aa02fc0010ca64a043559179013e36e439c805f014a09246d940a58002194c940831b031a074401b83112aaa10049178ac480bf000432992810d5645e404f8db90e5e18ec06b93a903a2017c01b8089263a050c0a282530236088441588990325017e000865325021aac8bc872f0e721cf431d86d12752074492a849d00be584c917803f0992134406681e9284a085204fc0010ca64a04355863b22f2019c40581d1062e0f3c032809f21560294682820d0c3e1e94ae88266814b077c1f9409f8002202c0e882a902c9026e134826f1b61025e30b80250276)))) (q (q (ReplayFast.packedGroup 6 0xf4053818d075630b40c7831b028e0614111803f0261003600e86c50c7a133408d916313fe00343468e2702860fbc0be872f0ee2064c823846717e608e4330400d803601044ff9163003a1b1408d800d000a17842ea85db0b9e0484053818d185a063c0e183a7028e01dc00780550d1e411a00ec01b001a00146bc802f0a5a14a48b186450082116c00e882b1a0a0c0200ec01b27665552006c11b001a27fc017811b001a27fc002863d0d8a007401e400f82b2145a006c01b001a1b14372949b000a17842ef86b7014e17542ed85cf031a4f1c0c788090b2a00bc8b190470a2e2602006c00d0d8e1914017400d800a007400b800d008200f2006c0050bc2053c007880117de0efc1d290cb003a1304006805302520532007c005001e00762f085d50bb6173c2d18c2c801f053c00285e1002e00f426684c10e5e0104404800f048e019404981470222016405081e926b6448c8e6400f80ca024c0438146800b006c077800f099a18f4362801d0e72046c00f800500f2458c713817d0ee2064c823817701162fca00fc00f01ae01cc01e401d801e007400f80058036458c00286751151007e06b801d801e18f4266801d012a006c08d803d00561d1c061818b1a09007600d800f09a218f426680ef039e007400f94ff0d1a19e410784790241007e00d81cf0ba6062c00f9047009203ec0904049839e389c8f095e902e5007e00d808b021e4cfc0898120803b003c268863d099a03bc00f904700361a3c0e785d30d8a12fc3a3818b02420074123808d01c5007e8b1800f09a21334077801b039e174c2ec80490ee21dac1fa814d0cf24b9c094922f1092007a024c01b0ac65552007c01b005e458c0248529208e03bc29684cb000a19d426285e30302073c322800f060206243a0815103171ffc1df41898036083c68241818c8a458c39f80170d66060471381768303006c03cc7d51055012602480ef00f255bc03c802f01de006c00b83010e921d1499f8949047e000a03cc01b0636006c03c8065105501e600d802f0c8a458c077868d1c4e01e40be87c7095a164426c85f1208e54d4aaa40ef93fe03bc266802e81df27fc0c080d781de00bc06b88a8812b00f44878739018602520c0c9ff007a01cc487417d8d1a0dda0bbc07906ed001629e8005208d049e014812682eb006c395417180362e920b7c01b172905b6044811c82d7006c5d140df8036037a0b3c3c3000d059624e811c82c7006c417810106024914015415f8f9e054c90687870829057600d948882a3006c682414d803628820a2c1270e7a0002023c01b008e2a1a092c01b147d047600d87c0822f006c417806881fb1e2c3fe86f70dfa052a07cc19d009d01b639c873b00d9039623f80e081bb006c5a04073875a01cc09840c38036030c08f802a8187006c01786c703a61f445f7882109c24d9418d409580361f54682882b005501c600d807081070aac041406d818601b423e8094809f0d2c06e88210f160f3cb17962d0dd61b948ee87c50d1a1cb4027842301ca051408e80fc81cb00bc0f2812502f1038e00d955481bb4d2c2d8814681671e2c17d409d803636ca024c02f0092005a02bc01b1679012608a93a306e1010e00d85248077006c0a6400b8036008402186530c86002c9d08049020220b401d8dac8093008402480570601012600d80430c86002c0f0882f105a1e4408d86ee808700f402b802e8017006c329800b0656076c0218049002e45e4417882d0fa6014a049c01b0635014e00d811b007600248fb89808093006c021800b0cea024c024882f105a49143d98053109203e40b192028093006c00580430656173c417882d248a1ee407286e70ffa012400d826f016612141e6809c816709c470987191c19027600d848507862a32024c01b105a1fbc417879d248a084c003804904e602cc1ec82910516027441980e28127006c021800b0c86046c41786ef1059010e321802102025374180400b8ca6458c021800b0be21abc2b683d70b06013600d89be8017194c8b18043003615ac0058643004249143be8a9d0ef20c04309878904a60a0c41682a129e9010e00b83b302be5362010c01b103e006c04980431faa1e2c40581510292045ca8384852ba2013401040938036010c0a88149022e3554242804d8ede0132021c01b00520c5c021404d8036202c7ea878b02ba541c04985a701ba05440a48757009a0f4c4c580290e562e8c1e580430ed21dc40d48b9b173202f436c886b10de19cc4668c950efe0b1451f8b912b0e259a0aec01b0dda3f520a8c01b1039052e0c995248293006c54540438036010c1a4414780362602007c771001d01ce006807282871f0c3e4878d032503ce0ff80f2800300040fb4091800202420a0c001097104fe00085988277000418e4137800205da099c00104b904c6000824e81af000406b409980020262097c001182504ae00083e482530004224400980020022093c0010b85048600081b0823f00040b2411d8002082208dc00103a1045e000883080d30004034410d8002263a083c0010ec9040600092b081ff000412840fd800204ba07cc001208503d600093f481df00049d440e78002099a072c0012201038e0008dba81c300046fb40d3800237ca061c0011fc103060008f54817f00047f340bb80023fb2059c0011bf502c60008ff68157) (q (ReplayFast.packedGroup 6 0x7e3f7802100de043c0088029015216c43c783e30fde01bc04a815b001a17ec0c3801b04fa4c9403c85e9009e016403588d500c21d5c64f81050e7e1a3433b86810e66008c00f838a80d71f3c2fc80210142149c0494061802202a4037802902b64c9403c85e92bb21532027c06f005202a4008932500f217a43f781f900b2012483e8c9f126e1d5c339854d02460462014c01b028d0036006800a804759640569570803f1774258806a801b003400ac01b01250036006814d002a0042006c011211e0034008827d028e16c49f880c2801b0084037800d004600fc01d801f0299008e5df8010803f013c0a3400d801a04742308021002209f40378171003600fc0c3803b028e05340ad85b127e242c43c7915f013a00dc02c87cf016e46c40b78507079a03dc08680610396008a00dd08f0021005601d908f02e9003602c806f02e20034057802100221f3c06c83cf002a007c0a6801b2899007e3458330802b004486c8146801b0084008806f01d60034345801f0b3e049406c815b011240c408283cf066a005200fc68b0b5a1f3c010801111820f3c83c8757003e5204852806f007d007e2f78021126e19cc84b854d032e05a2006c6df00420534029859d0eb61e0ca26800d12721ae447691c7056d0036406800c802302f40938021003e036c037809502ea040c0b883df01de24e44768011013a0b0c0a78029029a0b9c08b4029a3be00a2008c0db017a05d40ab806f012a049c010809b011a053cb02808722d642540a680cb087e01e40db83cf0b66530c008408d803e0084093806f020605c41ef80ef1276233404d80db04fa02e42748057023a14a4046868f1b0a40cc1234103817a05d483a80da817b061c07d80210136036c037801f07ba02f40a981a310e624fc0778171009e02a2077c6df0db5026e08181f8803f040c0fc809b023a041c00580db03fa027401085af04fa049c0f5812f003e03bc672805308ca0f14049412f81b607f404e811b072e0b0c0a7410781b6026c08e800b020e41d40ba412780de0072083c1d7015300ec0a6409b815203ac083802101b6040c037803f012a07e407c809a823f021c0a740a98152002a08bc4f700b102a608181f90152036c08d8397057a053a054c1750fde09f400f8021020607e423980db00de03ec05485a10b36053403c88bd021f016406c8054815301bc1f181870042043c0b7851f095601641e680a902bd043e04985ed07c6061c01085f70a4e01643e780a1124a4a2206dc02101b6051c083c06f00ca05c206dc059028e01bc083814f0fde00741ef87cf23a6006e49b90970bde006c94487e900ae1ae406d802e820f01bc0df812481df0f7c1ee80ee820703ec010806f020605c48678937212e01bc0b8869300b1040e032871104fa01640a380930186021c076c3cd000103ae0378170812302440034003800603a6087814e8133026413782571b95039639c80e1804200aa06bcd4d08f612046a540d39eda3da423e8d4e815702ac137827e8157034c13580aa818307e4285816e80bb017427180e0815f01bc03c40ad85d2007a01dc0210075013e410878b009e03e4a828f7924ea073c90a809c814303a485487f70fea1b542bb85730346492c2e2404591a20db2014c54b02390086022802100520f3406b406981da024a010c11f00d2008408f811b01f10116022816a802b092404e8015046a31841148d30813f4e642d891930049026e01d814c80e71424005406d800a57c2034c065028d00b602480688017011c0378a9e800300040038145001600b408e807300520c0403682730e7e0394069406d8002001c0fc86bf00b31a140b5402d80b20454000800700b214bc29585ba80170004003801700b2002c039852f091e07e40be933f0215002e000802f2092411c2f8800522c601640058563028e019406d4001800200f4039809f19ee027c08e8001013604dc016847f00d9027e03980590a5e027a04dc07300b21cec04d809f8a561b3a04dc0730e76000401e863f028204bc02c811b0d9e574486183b30dea133c29086a720b601a402487b70f7e50b408580a1034e0d3ca9080ea80e7045402c406d813e096404d402d81a609640604001800200b4036800b00e6012408b878b00ca080c0a3406d80021b3a016c069000301cc02c8001005a14bc093811d005200ac824806c805b043c99f8746800301cc02c873d00020014016407380b20454355888080b3053c0818107013e051416982d7015a02bc003807300b2049e266873b0e7a14a4093811c82fb1c5438f80ba828b09cc04f402d821e00b431e817e8217042c0a2417796520a7c0a2c2f5029d01b6036814480031274000811c82e714bc08e414f8e52053a0b3c6bf02cd01ee153803c805b00b43a1401b803601ea0acc01b1fa9016e00d805a82a3006c3cf414f803627920a1c01b05e104c600d83b4825b006c15841218036048208fc01b023d04a600d833c8227006c6ed40fb8036211a077c01b102d038e00d842481af006c40d40c380361e42053c01b0259025600d897c80f3006c5cd4077803620ba039c01b1509016600d8a8c80ab006c5af4053803620aa024c01b105900fe00d8ace803f006c207401d80362df2007c22f048a0272006c7830eb6179c3e793dd2331001600d80050b9e176c2ea85e10236007426686c5001a) (ReplayFast.packedGroup 6 0x454c0008019002a002c0038057022601643e791eb001a523200ac0c90165004e00c817529720164009811f0029004e00c82cd0139003e87480c2801b02f403040098002026402f845f004d000e41081f88003000c0008005808601a2001c001057a0b4c06e4001800200dc05381f9000a027433480030012039a002c00d000a000401080a7001e005c0b1400f800a003405c8147023e001400680030002029c007801300ee2462007c055001d005e08d80170216023403d8013028d005e08f807f0ae2051a002c00d0006000405381f90042012408d8005005a021404b809b023e01fc38c8067028e02c40cf82850062020a002c001014e012401080a1000a00ac0108016800b0084002401784de3862006c001014e0032009c78b0006047c2098202801304dc922805c800b03d40234003809e01bc01740018006004c000815903f20124002831f00b600fa002c001002601240ac802a8007135c009800102b2006c01e804902010006009811b0036000c0368023000a135c00b800100c600e47c5931b00ea02cc043922f004a04841768a230066002200bc00509ae008400194f701ca04049d180288027046c00b806d000a135c36386c50082004c397824080831014020404580fa051a020c023002d00f635592452186526403140238036000c002802309ae53dc0318079000303a49178000804700840a380e102020c040118029a45e03a2011c11f2746010200dc003002e001426b801b007a48bc059401b802e001426b86c50d8e0084001801b020253dc01480af004603da00dd22f00c2530200bc003001b07e416a82bf01b9000600082570035000e02c8017001a001426b8003008a008c0388062808b4c6c073805f015611ec02280ad0099003602c80cb03f2000c048800d0c0a017c39380e680e301c408f931a80f34c6c08f814680831d2498d80e08007000c02c804100df18cc07294dd0079013e02c8041a746005e00a8018800704cc48784d7005e005c9d191630082000c027808b05460b7c012402b86021814015406380be02ac23d80e6807f53740804029805200fc0b24061804603a202dc63d0c6e031a02ac1770079003600687270e3a02ea027c0170146000a00dc16501ae034a003c0070035011e00380e28077001c550401f800e283200cc007029100460038aaa801b029438c80be800f001c02c800d01a205d40da80ad01d9001e00f859b00b20034027802100de001c05a801100d6024c045803b029a0254023805101be2a4c460801911aa16fc0fc88c7050d01469cc8025027201f40bc403b809e001c008808d003b00ec0ba401180a2013a003c04f008601bc003816f02ea06d400881f9014e02ca008c175007605340da806f012a001c0b78059001a013c0108711003a011c25580a1002245fc99a84ff01b2012437d8591029604a200ec05901da1184287871102ea00ec0a681b500de025400f859b00b20034027802100c6047c04e8669090e22cc45a84e70ce605c4549878b025202cc00e82030ede1bba00ed3a3005e2de40624007896e0164006801f009e008403780d102ea00ec0a685b1003a05c4b1681f90b76001c28981990b7e230c0918060803b00340ba803b029a06d40c3801f0b3601642f4853b009e008403787cf2492066409481f905321f3c3f785f9004200740a890f1241a24dc23088e7008e129404f815e80a306d4066400d801a01bc092401f801a01bc092806f00f2033c02d801f0faa01bc02a85fd0b5614f402780590796001c41d80c10f160354a438135080603fc028800081ab01bc04a8343009d030602d801f00de015402c83cb009e053403b815d003a0da409f400780de015402c83cb0b761b3c003401f80b204f402d85ab00de025402784030fae04b438190c1008e1a7c3b980c10b76159409d937b003d016e068817500b601245d680a880b7016c0fc40d18086013a067c06f00f2013c06893b3019d0346037804f00aa0064067c14d0076033602181748033013c010962d003100360df81b302ea01bc006808d036605d403791530019012e025874103f101162c1859300890036089800d0291032e1e683c30291032604f81f8818f07043a181f8818b00bc09586330839030e01094cb00b102e604680b9081a45d2057c0af02c902f605781f88173103404681ae816f04540a740b38222053a01bc037029d00a6014814e815f05cc0a740238046053a056c16d029d029e296814e814314840a7409f8a4e053a04dc109029d01fe03f814e812703540a7408d81a2053a03ac075029d022e066814e8113033c0a74087818a053a03ec07d029d0206064814e80d7031c0a74061851a02ca018c0f10061013e0068142808b126408e403f8896047201bc52b023900a6040811c8047022c08e401f889a047200dc131029100561e18000802311ac380400d803601bc01f8015001a01bc00f81710052008400880a703060532006c01b012601bc03c8011003e05c43cb80950052056c006802104fa029c0a685b101f242c48af95c5232643e40fc812300c600dc04e811d0cd212240b78521008a4e6404f83530a0612cc2c28022808b42c42d880452af9008e0ad85b117be1e5c2fd86f701fa064c1758161264e03ca00fc06f002200a40ad801b0152007c011932500f2166c08e90f90125008e3f78021022d))) (q (ReplayFast.packedGroup 3 0x204012915d0076457c028805901f60f041a4400b8002015c005807308c21b7c00740178002002400a801300320044006817507b6046c02b8007016a024c035808b001601cc01284a708c22d1c0aa915d001e2324465803b0daa22fc33988a70bca166c93c8441024612f4241817b0d72198c2d8805300950026000801300ae001c04d80170226024c0398008802f005c08f809d0582006200bc00d028d005600680450002004c00c8011001a05d402b8007016a02dc064800b168e233449d81bb003e016401a8c7b029a457c07d4013817a00340ba8019297202b405b400d800e006404682bb0225001e00880210026) (q (ReplayFast.packedGroup 1 0xe00380090016000c00e814c8017023c00c400980ca001e0068147001a05d40548009002a001c00c8011001a05d41ed8013002e044c00580890236) (ReplayFast.packedGroup 0 0x1900b20004001963d02cd000e00c8005058e000a002c113000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35129 : (runProg 6 (evenMask 217) (s35129,get4 s35129 0) p35129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h48 h70 h78 h88 h92 h93 h112 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3258,Z7821,(R u1 Z3 1)⟩,⟨Z972,(R Z4903 u126 126),Z972,Z972⟩,⟨(R u93 Z1612 93),(R Z6042 u70 70),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u49 Z2490 49),(R Z7012 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z180,Z3531,Z180,Z180⟩,⟨(R u24 Z1150 24),(R Z5135 u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1856,Z6370,Z1856,Z1856⟩,⟨Z2665,(R Z7251 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u24 Z369 24),Z3818,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1311,Z5360,Z1311,Z1311⟩,⟨Z2046,Z6698,Z2046,Z2046⟩,⟨Z2832,Z7460,Z2832,Z2832⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4604 u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1429,(R (R Z5675 u48 48) u112 112),Z1429,Z1429⟩,⟨(R u107 Z2229 107),Z6879,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R Z7691 u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3295,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z996 24),Z4966,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u24 (R u16 Z1642 16) 24),Z6110,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u113 Z2519 113),Z7071,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3610,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1187,(R (R (R Z5178 u48 48) u78 78) u112 112),Z1187,Z1187⟩,⟨Z1888,Z6434,Z1888,Z1888⟩,⟨(R u49 Z2682 49),Z7283,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨Z1327,(R (R Z5398 u48 48) u112 112),Z1327,Z1327⟩,⟨Z2079,Z6751,Z2079,Z2079⟩,⟨(R u24 Z2855 24),(R Z7522 u92 92),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4746 u48 48) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1501 93),(R (R Z5780 u48 48) u112 112),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u43 Z2250 43),(R Z6916 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3065,Z7726,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5018,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1742,Z6214,Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z7167,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z323,Z3674,Z323,Z323⟩,⟨(R u24 Z1206 24),(R (R Z5242 u48 48) u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1967,(R Z6562 u92 92),Z1967,Z1967⟩,⟨(R u22 Z2750 22),Z7412,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z506 u78 78),Z3976,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1359 u92 92),(R (R Z5546 u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6801,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2888 u88 88),Z7565,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z789 16),Z4781,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1532,(R (R Z5843 u48 48) u112 112),Z1532,Z1532⟩,⟨(R u45 Z2310 45),(R Z6960 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3099,(R Z7754 u92 92),Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z139,Z3452,Z139,Z139⟩,⟨(R u22 Z1102 22),(R Z5082 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u43 Z1789 43),Z6322,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,Z7218,Z2626,Z2626⟩⟩,⟨⟨Z347,Z3716,Z347,Z347⟩,⟨(R Z1276 u29 29),(R (R Z5304 u48 48) u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2006,Z6622,Z2006,Z2006⟩,⟨Z2809,Z7443,Z2809,Z2809⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4234 u48 48) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,Z5614,Z1412,Z1412⟩,⟨Z2203,(R Z6843 u92 92),Z2203,Z2203⟩,⟨Z2963,Z7604,Z2963,Z2963⟩⟩,⟨⟨(R Z931 u86 86),Z4848,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1591,(R Z5872 u126 126),Z1591,Z1591⟩,⟨(R u109 Z2327 109),(R Z6988 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3176,Z7781,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,Z7834,(R u65 Z19 65)⟩,⟨Z983,(R Z4913 u78 78),Z983,Z983⟩,⟨Z1616,(R Z6052 u70 70),Z1616,Z1616⟩,⟨(R u113 Z2507 113),(R Z7025 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3553,Z185,Z185⟩,⟨(R u24 Z1154 24),(R Z5151 u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1863,Z6386,Z1863,Z1863⟩,⟨Z2669,(R Z7256 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z386,Z3829,Z386,Z386⟩,⟨Z1315,Z5376,Z1315,Z1315⟩,⟨Z2050,(R Z6713 u70 70),Z2050,Z2050⟩,⟨Z2836,Z7478,Z2836,Z2836⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4676 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1434,(R (R Z5699 u48 48) u112 112),Z1434,Z1434⟩,⟨(R u107 Z2234 107),(R Z6895 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),(R Z7696 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3311 u112 112) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1000 24),Z4979,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z6134,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2523 49),Z7091,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,(R (R (R (R Z5185 u48 48) u78 78) u112 112) u126 126),Z1191,Z1191⟩,⟨Z1913,Z6502,Z1913,Z1913⟩,⟨(R u113 Z2713 113),Z7289,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨Z1341,Z5405,Z1341,Z1341⟩,⟨Z2087,Z6779,Z2087,Z2087⟩,⟨(R u24 Z2860 24),(R Z7527 u92 92),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4758 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1507 93),(R Z5786 u126 126),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2271 107),(R (R Z6936 u70 70) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3074,Z7732,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5042 u48 48) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1769,Z6226,Z1769,Z1769⟩,⟨(R u49 Z2576 49),Z7191,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z330,Z3682,Z330,Z330⟩,⟨(R u24 Z1210 24),(R (R Z5253 u48 48) u112 112),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1975,Z6574,Z1975,Z1975⟩,⟨(R Z2781 u126 126),Z7419,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4030 u48 48) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1365,(R (R Z5577 u48 48) u112 112),Z1365,Z1365⟩,⟨Z2176,Z6810,Z2176,Z2176⟩,⟨(R Z2892 u88 88),Z7584,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4791,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u22 Z1537 22),(R (R Z5854 u48 48) u112 112),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2314 109),(R Z6964 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3103 u92 92),(R Z7760 u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z161,Z3460,Z161,Z161⟩,⟨(R u24 (R u22 Z1106 22) 24),(R (R Z5086 u78 78) u126 126),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨(R u107 Z1819 107),Z6334,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,Z7225,Z2647,Z2647⟩⟩,⟨⟨Z351,Z3722,Z351,Z351⟩,⟨(R u93 Z1281 93),Z5328,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2021,Z6646,Z2021,Z2021⟩,⟨Z2817,(R Z7447 u92 92),Z2817,Z2817⟩⟩,⟨⟨Z565,(R (R Z4294 u48 48) u112 112),Z565,Z565⟩,⟨Z1417,(R Z5630 u126 126),Z1417,Z1417⟩,⟨(R u43 Z2210 43),Z6849,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2976,Z7613,Z2976,Z2976⟩⟩,⟨⟨Z936,(R (R Z4871 u48 48) u112 112),Z936,Z936⟩,⟨(R u93 Z1600 93),Z5978,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u45 Z2336 45),(R (R Z6993 u70 70) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3182,Z7786,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3268,Z7839,(R u65 Z23 65)⟩,⟨Z988,Z4925,Z988,Z988⟩,⟨Z1625,(R Z6066 u70 70),Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R Z7030 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z189,Z3564,Z189,Z189⟩,⟨(R u24 Z1158 24),(R (R Z5155 u78 78) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1876,Z6406,Z1876,Z1876⟩,⟨Z2674,Z7261,Z2674,Z2674⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3854,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1319,(R Z5380 u126 126),Z1319,Z1319⟩,⟨Z2056,(R Z6720 u70 70),Z2056,Z2056⟩,⟨Z2840,Z7483,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4700 u48 48) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5756 u48 48) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2238 107),(R Z6906 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),Z7712,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,Z4988,Z1004,Z1004⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z6166,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2530 49),Z7123,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3641,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1196 u88 88),Z5194,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1930 109),(R Z6534 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z7401 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,⟨Z1351,(R (R (R Z5410 u48 48) u112 112) u126 126),Z1351,Z1351⟩,⟨(R Z2096 u112 112),Z6788,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2869,Z7534,Z2869,Z2869⟩⟩,⟨⟨Z776,(R (R Z4766 u78 78) u126 126),Z776,Z776⟩,⟨(R u93 Z1514 93),(R (R (R Z5809 u48 48) u112 112) u126 126),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u107 Z2278 107),(R Z6940 u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3078,(R Z7737 u92 92),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5049 u48 48) u112 112) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1774,Z6300,Z1774,Z1774⟩,⟨(R u113 Z2603 113),Z7196,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z334,Z3690,Z334,Z334⟩,⟨(R u24 (R u22 Z1214 22) 24),Z5276,(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z1986,Z6590,Z1986,Z1986⟩,⟨(R (R Z2785 u86 86) u126 126),Z7435,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4084,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1397,(R Z5582 u126 126),Z1397,Z1397⟩,⟨Z2180,Z6814,Z2180,Z2180⟩,⟨(R u113 Z2924 113),(R Z7595 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4821 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R Z5858 u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2319 109),(R Z6968 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3143 109),(R Z7764 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z167,Z3465,Z167,Z167⟩,⟨(R u24 (R u22 Z1110 22) 24),(R Z5111 u78 78),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1833,Z6346,Z1833,Z1833⟩,⟨Z2651,Z7241,Z2651,Z2651⟩⟩,⟨⟨(R u24 Z356 24),Z3763,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1290,Z5339,Z1290,Z1290⟩,⟨Z2028,Z6680,Z2028,Z2028⟩,⟨Z2821,(R Z7451 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4404 u48 48) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1421,(R (R Z5643 u48 48) u112 112),Z1421,Z1421⟩,⟨(R u43 Z2216 43),Z6853,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2988,Z7625,Z2988,Z2988⟩⟩,⟨⟨Z959,(R (R Z4884 u48 48) u112 112),Z959,Z959⟩,⟨Z1604,Z5994,Z1604,Z1604⟩,⟨(R u109 Z2360 109),(R (R Z7000 u70 70) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3220,Z7791,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3275,Z7845,(R u65 Z27 65)⟩,⟨Z992,Z4946,Z992,Z992⟩,⟨(R u24 Z1636 24),(R Z6086 u70 70),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2515 113),(R Z7035 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z193,Z3578,Z193,Z193⟩,⟨Z1165,(R (R (R Z5167 u48 48) u78 78) u112 112),Z1165,Z1165⟩,⟨Z1884,Z6416,Z1884,Z1884⟩,⟨Z2678,Z7270,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1323,Z5389,Z1323,Z1323⟩,⟨Z2072,(R Z6727 u70 70),Z2072,Z2072⟩,⟨(R u24 Z2847 24),Z7488,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4708 u48 48) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1497 93),(R (R Z5769 u48 48) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,(R Z6912 u70 70),Z2242,Z2242⟩,⟨(R u107 Z3045 107),Z7719,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z4999,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6194 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z7139,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z310,Z3656,Z310,Z310⟩,⟨(R u24 (R u22 Z1202 22) 24),Z5207,(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z1956,(R Z6552 u92 92),Z1956,Z1956⟩,⟨Z2734,Z7407,Z2734,Z2734⟩⟩,⟨⟨Z499,Z3883,Z499,Z499⟩,⟨(R Z1355 u92 92),(R (R Z5516 u48 48) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2101 u112 112),(R Z6796 u92 92),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2877,Z7557,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z782 16),Z4775,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1518 93),(R (R Z5829 u48 48) u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2300 45),(R Z6945 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3089,(R Z7745 u92 92),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u22 Z1098 22) 24),(R Z5072 u78 78),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z1780,(R Z6312 u92 92),Z1780,Z1780⟩,⟨(R u113 Z2613 113),Z7201,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z341,Z3710,Z341,Z341⟩,⟨(R u24 Z1219 24),(R (R Z5298 u48 48) u112 112),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z1993 u70 70),Z6600,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2796,Z7439,Z2796,Z2796⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4169 u48 48) u78 78) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1408 u92 92),(R (R Z5593 u48 48) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2199,Z6835,Z2199,Z2199⟩,⟨Z2952,Z7600,Z2952,Z2952⟩⟩,⟨⟨(R u22 Z894 22),(R Z4836 u126 126),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1581,(R (R (R Z5866 u48 48) u112 112) u126 126),Z1581,Z1581⟩,⟨(R u109 Z2323 109),(R Z6983 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7775,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z176,Z3500,Z176,Z176⟩,⟨(R u22 Z1115 22),(R (R (R Z5122 u48 48) u78 78) u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1847,(R Z6362 u92 92),Z1847,Z1847⟩,⟨Z2661,Z7246,Z2661,Z2661⟩⟩,⟨⟨(R u24 Z365 24),Z3794,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1307,Z5354,Z1307,Z1307⟩,⟨Z2038,Z6690,Z2038,Z2038⟩,⟨Z2828,Z7456,Z2828,Z2828⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4496 u48 48) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1425,Z5647,Z1425,Z1425⟩,⟨(R u43 Z2225 43),Z6867,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2995 u126 126),Z7630,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z968,(R (R Z4895 u48 48) u112 112),Z968,Z968⟩,⟨Z1608,Z6014,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7005 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3236,Z7796,Z3236,Z3236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3260,Z7828,(R u1 Z8 1)⟩,⟨Z979,(R Z4907 u78 78),Z979,Z979⟩,⟨(R u93 Z1613 93),(R Z6044 u70 70),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u49 Z2496 49),(R Z7018 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z181,Z3545,Z181,Z181⟩,⟨(R u24 Z1151 24),(R (R Z5136 u78 78) u126 126),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1858,Z6374,Z1858,Z1858⟩,⟨Z2666,(R Z7253 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3823,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1312,Z5362,Z1312,Z1312⟩,⟨Z2047,Z6700,Z2047,Z2047⟩,⟨Z2833,Z7464,Z2833,Z2833⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4632 u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1431,(R (R Z5682 u48 48) u112 112),Z1431,Z1431⟩,⟨(R u107 Z2230 107),Z6880,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R Z7692 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3297,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,(R (R Z4974 u48 48) u112 112),Z997,Z997⟩,⟨(R u24 Z1643 24),Z6114,(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u113 Z2520 113),Z7073,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3611,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1188,(R (R Z5181 u78 78) u126 126),Z1188,Z1188⟩,⟨Z1889,Z6442,Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z7284,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1333,Z5402,Z1333,Z1333⟩,⟨Z2081,Z6755,Z2081,Z2081⟩,⟨(R u24 Z2856 24),(R Z7523 u92 92),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z750,(R Z4751 u78 78),Z750,Z750⟩,⟨(R u93 Z1503 93),(R (R (R Z5781 u48 48) u112 112) u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2251 43),(R Z6932 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3067,Z7727,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3357,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5024 u48 48) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1754,Z6216,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7168,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z324,Z3675,Z324,Z324⟩,⟨(R u24 Z1207 24),Z5244,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1969,(R Z6568 u92 92),Z1969,Z1969⟩,⟨(R u22 Z2754 22),(R Z7413 u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R Z507 u78 78),(R Z3980 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,(R (R Z5561 u48 48) u112 112),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6805,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2889 u88 88),(R Z7578 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z791 16),Z4783,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u22 Z1534 22),(R (R Z5844 u48 48) u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2311 45),(R (R Z6961 u70 70) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3100 u92 92),(R Z7755 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨Z141,Z3454,Z141,Z141⟩,⟨(R u22 Z1103 22),(R (R (R Z5083 u48 48) u78 78) u112 112),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u43 Z1792 43),Z6326,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2628,Z7220,Z2628,Z2628⟩⟩,⟨⟨Z348,Z3718,Z348,Z348⟩,⟨Z1278,(R (R (R Z5305 u48 48) u112 112) u126 126),Z1278,Z1278⟩,⟨Z2017,Z6626,Z2017,Z2017⟩,⟨Z2810,(R Z7444 u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4236 u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1414,(R Z5615 u126 126),Z1414,Z1414⟩,⟨Z2204,(R Z6844 u92 92),Z2204,Z2204⟩,⟨Z2965,Z7608,Z2965,Z2965⟩⟩,⟨⟨(R Z932 u86 86),Z4860,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1592,Z5964,Z1592,Z1592⟩,⟨(R u109 Z2328 109),(R Z6990 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3179,Z7782,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,Z7835,(R u65 Z20 65)⟩,⟨Z984,(R Z4915 u78 78),Z984,Z984⟩,⟨Z1617,(R Z6058 u70 70),Z1617,Z1617⟩,⟨(R u113 Z2508 113),(R Z7026 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z186,Z3555,Z186,Z186⟩,⟨(R u24 Z1155 24),(R (R (R Z5152 u48 48) u78 78) u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1869,Z6388,Z1869,Z1869⟩,⟨Z2671,Z7257,Z2671,Z2671⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3830,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1316,(R (R Z5377 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2052,(R Z6714 u70 70),Z2052,Z2052⟩,⟨Z2837,Z7479,Z2837,Z2837⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4694 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1435,(R (R (R Z5700 u48 48) u112 112) u126 126),Z1435,Z1435⟩,⟨(R u107 Z2235 107),(R Z6897 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3031 107),Z7701,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3313 u112 112) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1001 24),Z4981,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1673 u88 88) u92 92),Z6138,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u49 Z2524 49),Z7092,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3633,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1192,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1192,Z1192⟩,⟨(R u109 Z1918 109),Z6518,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),Z7292,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨Z1342,Z5407,Z1342,Z1342⟩,⟨Z2088,Z6782,Z2088,Z2088⟩,⟨Z2861,(R Z7528 u92 92),Z2861,Z2861⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4763 u48 48) u78 78) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1509 93),(R (R Z5791 u48 48) u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u107 Z2272 107),(R Z6937 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3075,(R Z7733 u92 92),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,Z5044,Z1042,Z1042⟩,⟨Z1770,Z6294,Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R Z7192 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z3683,Z331,Z331⟩,⟨(R u24 Z1211 24),(R Z5256 u126 126),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1980,Z6582,Z1980,Z1980⟩,⟨(R (R Z2782 u86 86) u126 126),Z7421,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4032 u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1371,(R (R Z5578 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,⟨Z2893,Z7586,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4794 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1538,(R (R (R Z5855 u48 48) u112 112) u126 126),Z1538,Z1538⟩,⟨(R u109 Z2315 109),(R Z6965 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3104 u92 92),(R Z7761 u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z162,Z3462,Z162,Z162⟩,⟨(R u24 (R u22 Z1107 22) 24),(R Z5102 u78 78),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨(R u107 Z1827 107),Z6336,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,Z7226,Z2648,Z2648⟩⟩,⟨⟨Z352,Z3733,Z352,Z352⟩,⟨Z1284,Z5333,Z1284,Z1284⟩,⟨Z2022,Z6658,Z2022,Z2022⟩,⟨Z2818,(R Z7448 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4296 u48 48) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1418,(R (R Z5633 u48 48) u112 112),Z1418,Z1418⟩,⟨(R u43 Z2211 43),Z6850,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2982,Z7617,Z2982,Z2982⟩⟩,⟨⟨Z941,(R (R Z4878 u48 48) u112 112),Z941,Z941⟩,⟨(R u93 Z1601 93),Z5988,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2337 45),(R (R Z6996 u70 70) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,Z7787,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3269,Z7841,(R u65 Z24 65)⟩,⟨Z989,(R (R Z4932 u48 48) u112 112),Z989,Z989⟩,⟨(R u24 Z1630 24),(R Z6068 u70 70),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2512 113),(R Z7031 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3566,Z190,Z190⟩,⟨Z1160,(R Z5156 u78 78),Z1160,Z1160⟩,⟨Z1879,(R Z6410 u92 92),Z1879,Z1879⟩,⟨Z2675,Z7263,Z2675,Z2675⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3858,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1320,Z5381,Z1320,Z1320⟩,⟨Z2061,(R (R Z6721 u70 70) u92 92),Z2061,Z2061⟩,⟨Z2841,Z7484,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z672 16),(R (R (R Z4702 u48 48) u112 112) u126 126),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u93 Z1494 93),(R Z5759 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2239 107),(R (R Z6907 u70 70) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),Z7713,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1006 24),(R Z4989 u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z6174,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2549 113),Z7124,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z269,Z3652,Z269,Z269⟩,⟨(R Z1197 u88 88),Z5196,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1931 109),(R Z6536 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),Z7402,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z488,Z3880,Z488,Z488⟩,⟨Z1352,(R (R Z5411 u48 48) u112 112),Z1352,Z1352⟩,⟨(R Z2097 u112 112),Z6789,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2871,Z7535,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z778 16),(R Z4767 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1515 93),(R (R Z5810 u48 48) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R Z2294 u112 112),(R Z6941 u70 70),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3079,(R Z7739 u92 92),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3415,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1091 u86 86),(R (R Z5050 u48 48) u112 112),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1775,Z6306,Z1775,Z1775⟩,⟨(R u113 Z2604 113),Z7198,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z335,Z3691,Z335,Z335⟩,⟨(R u24 (R u22 Z1215 22) 24),(R (R Z5280 u48 48) u112 112),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨Z1990,Z6594,Z1990,Z1990⟩,⟨(R (R Z2786 u86 86) u126 126),Z7436,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4102 u48 48) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1403,Z5583,Z1403,Z1403⟩,⟨Z2193,Z6832,Z2193,Z2193⟩,⟨(R u113 Z2928 113),(R Z7596 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4830,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,(R (R Z5863 u48 48) u112 112),Z1572,Z1572⟩,⟨(R u109 Z2320 109),(R Z6969 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3145 109),(R Z7765 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z172,Z3467,Z172,Z172⟩,⟨(R u24 (R u22 Z1111 22) 24),(R Z5115 u78 78),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z1837,Z6348,Z1837,Z1837⟩,⟨Z2653,Z7242,Z2653,Z2653⟩⟩,⟨⟨(R u24 Z359 24),Z3769,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1292 93),Z5342,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2029,Z6682,Z2029,Z2029⟩,⟨Z2822,(R Z7452 u92 92),Z2822,Z2822⟩⟩,⟨⟨Z589,(R (R Z4450 u48 48) u112 112),Z589,Z589⟩,⟨Z1422,(R (R Z5644 u48 48) u112 112),Z1422,Z1422⟩,⟨(R u43 Z2217 43),Z6855,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2992,Z7627,Z2992,Z2992⟩⟩,⟨⟨Z960,(R (R Z4889 u48 48) u112 112),Z960,Z960⟩,⟨Z1605,Z6006,Z1605,Z1605⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7002 u70 70),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3232,Z7792,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3277,Z7847,(R u65 Z28 65)⟩,⟨Z993,(R (R Z4947 u48 48) u112 112),Z993,Z993⟩,⟨(R u16 Z1637 16),(R Z6094 u70 70),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2516 113),(R Z7036 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3579,Z194,Z194⟩,⟨Z1167,(R Z5168 u78 78),Z1167,Z1167⟩,⟨Z1885,Z6422,Z1885,Z1885⟩,⟨Z2679,Z7271,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z434 65),Z3862,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1324,Z5391,Z1324,Z1324⟩,⟨(R Z2073 u48 48),(R Z6729 u70 70),(R Z2073 u48 48),(R Z2073 u48 48)⟩,⟨(R u24 Z2849 24),Z7492,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z688,(R Z4733 u78 78),Z688,Z688⟩,⟨(R u93 Z1498 93),(R (R Z5774 u48 48) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u43 Z2244 43),(R Z6913 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3047,Z7723,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,(R Z5000 u126 126),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6196 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z7141,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z314,Z3665,Z314,Z314⟩,⟨(R u24 (R u22 Z1203 22) 24),Z5222,(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z1962,(R Z6554 u92 92),Z1962,Z1962⟩,⟨(R u22 Z2743 22),Z7408,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z500,Z3884,Z500,Z500⟩,⟨(R Z1356 u92 92),Z5522,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6797,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,Z7561,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z783 16),Z4776,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1519,(R (R (R Z5830 u48 48) u112 112) u126 126),Z1519,Z1519⟩,⟨(R u45 Z2306 45),(R Z6950 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3090,(R Z7746 u92 92),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u22 Z1099 22) 24),(R Z5076 u78 78),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z1781,Z6314,Z1781,Z1781⟩,⟨(R u113 Z2614 113),Z7206,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z3712,Z343,Z343⟩,⟨(R u24 Z1226 24),Z5300,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R Z1994 u70 70),Z6610,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2797,Z7440,Z2797,Z2797⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4170 u48 48) u78 78) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1409 u92 92),Z5595,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2200,Z6836,Z2200,Z2200⟩,⟨Z2958,Z7601,Z2958,Z2958⟩⟩,⟨⟨Z923,Z4841,Z923,Z923⟩,⟨Z1582,(R (R Z5867 u48 48) u112 112),Z1582,Z1582⟩,⟨(R u109 Z2324 109),(R Z6984 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3169,Z7776,Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z177,Z3503,Z177,Z177⟩,⟨(R u22 Z1120 22),(R Z5124 u78 78),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1849,(R Z6364 u92 92),Z1849,Z1849⟩,⟨Z2662,Z7247,Z2662,Z2662⟩⟩,⟨⟨Z366,Z3795,Z366,Z366⟩,⟨Z1308,Z5355,Z1308,Z1308⟩,⟨Z2041,Z6692,Z2041,Z2041⟩,⟨Z2829,Z7457,Z2829,Z2829⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4569 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1426,(R Z5648 u126 126),Z1426,Z1426⟩,⟨(R u107 Z2226 107),Z6870,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2996,Z7632,Z2996,Z2996⟩⟩,⟨⟨Z969,(R (R (R Z4896 u48 48) u112 112) u126 126),Z969,Z969⟩,⟨(R u93 Z1609 93),(R Z6030 u70 70),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7006 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3237,Z7807,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3261,Z7832,(R u1 Z9 1)⟩,⟨Z980,(R Z4909 u78 78),Z980,Z980⟩,⟨(R u93 Z1614 93),(R Z6046 u70 70),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2505 49),(R Z7021 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3547,Z182,Z182⟩,⟨(R u24 Z1152 24),(R Z5149 u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1859,Z6382,Z1859,Z1859⟩,⟨Z2667,(R Z7254 u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u24 Z372 24),Z3825,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1313,Z5373,Z1313,Z1313⟩,⟨Z2048,Z6710,Z2048,Z2048⟩,⟨Z2834,Z7472,Z2834,Z2834⟩⟩,⟨⟨Z618,(R (R Z4656 u48 48) u112 112),Z618,Z618⟩,⟨Z1432,(R (R Z5693 u48 48) u112 112),Z1432,Z1432⟩,⟨(R u107 Z2232 107),Z6883,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),(R Z7693 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3299,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,Z4975,Z998,Z998⟩,⟨(R u24 (R u16 Z1645 16) 24),(R Z6130 u92 92),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R u113 Z2521 113),Z7078,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1189,(R (R (R Z5183 u48 48) u78 78) u112 112),Z1189,Z1189⟩,⟨Z1890,(R Z6494 u92 92),Z1890,Z1890⟩,⟨(R u113 Z2708 113),Z7287,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨Z1338,(R (R Z5403 u48 48) u112 112),Z1338,Z1338⟩,⟨Z2082,Z6758,Z2082,Z2082⟩,⟨(R u24 Z2858 24),(R Z7525 u92 92),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z761,(R Z4755 u78 78),Z761,Z761⟩,⟨(R u93 Z1504 93),(R (R Z5782 u48 48) u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u43 Z2252 43),(R Z6933 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3070,Z7728,Z3070,Z3070⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z88,Z88⟩,⟨(R Z1038 u88 88),(R (R Z5031 u48 48) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1756,Z6218,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z7188,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z3677,Z328,Z328⟩,⟨(R u24 Z1208 24),(R Z5245 u126 126),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1970,Z6569,Z1970,Z1970⟩,⟨Z2763,Z7414,Z2763,Z2763⟩⟩,⟨⟨(R Z508 u78 78),Z3988,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1361,(R (R Z5567 u48 48) u112 112),Z1361,Z1361⟩,⟨Z2155,Z6807,Z2155,Z2155⟩,⟨(R Z2890 u88 88),Z7581,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z794 16),Z4785,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1535,(R (R (R Z5845 u48 48) u112 112) u126 126),Z1535,Z1535⟩,⟨(R u45 Z2312 45),(R Z6962 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3101 u92 92),(R Z7757 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨Z158,Z3456,Z158,Z158⟩,⟨(R u22 Z1104 22),(R Z5084 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u107 Z1815 107),Z6330,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,Z7222,Z2645,Z2645⟩⟩,⟨⟨Z349,Z3719,Z349,Z349⟩,⟨(R Z1279 u29 29),(R (R Z5306 u48 48) u112 112),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2018,Z6628,Z2018,Z2018⟩,⟨Z2815,(R Z7445 u92 92),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z558 107),Z4276,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1415,(R (R Z5620 u48 48) u112 112),Z1415,Z1415⟩,⟨Z2205,(R Z6846 u92 92),Z2205,Z2205⟩,⟨Z2970,Z7610,Z2970,Z2970⟩⟩,⟨⟨Z933,(R (R Z4863 u48 48) u112 112),Z933,Z933⟩,⟨(R Z1593 u29 29),Z5970,(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u45 Z2334 45),(R Z6991 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3180,Z7783,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3265,Z7837,(R u65 Z21 65)⟩,⟨Z985,(R (R (R Z4916 u48 48) u78 78) u112 112),Z985,Z985⟩,⟨Z1618,(R (R Z6062 u70 70) u92 92),Z1618,Z1618⟩,⟨(R u113 Z2509 113),(R Z7027 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z187,Z3557,Z187,Z187⟩,⟨(R u24 Z1156 24),(R Z5153 u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1873,Z6394,Z1873,Z1873⟩,⟨Z2672,Z7258,Z2672,Z2672⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3831,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1317,Z5378,Z1317,Z1317⟩,⟨Z2053,(R Z6716 u70 70),Z2053,Z2053⟩,⟨Z2838,Z7481,Z2838,Z2838⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4696 u48 48) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1436,(R (R Z5701 u48 48) u112 112),Z1436,Z1436⟩,⟨(R u107 Z2236 107),(R Z6902 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),Z7703,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3314 u112 112) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1002 24),Z4982,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1674 u80 80) u92 92),Z6154,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),Z7098,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3637,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1193,(R (R Z5188 u78 78) u126 126),Z1193,Z1193⟩,⟨(R u109 Z1924 109),Z6520,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z7398,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z480,Z3877,Z480,Z480⟩,⟨Z1343,(R (R Z5408 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2091,(R Z6783 u92 92),Z2091,Z2091⟩,⟨Z2867,(R Z7529 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R Z774 u80 80),(R Z4764 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1510 93),(R (R Z5802 u48 48) u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2276 107),(R Z6938 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3076,(R Z7735 u92 92),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3386,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z5047 u48 48) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1771,Z6296,Z1771,Z1771⟩,⟨(R u49 Z2588 49),Z7193,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z3684,Z332,Z332⟩,⟨(R u24 (R u22 Z1212 22) 24),Z5257,(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z1981,Z6586,Z1981,Z1981⟩,⟨(R Z2783 u86 86),Z7422,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z512,(R Z4052 u78 78),Z512,Z512⟩,⟨Z1383,(R (R (R Z5579 u48 48) u112 112) u126 126),Z1383,Z1383⟩,⟨Z2178,Z6812,Z2178,Z2178⟩,⟨(R u49 Z2902 49),(R Z7588 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4796,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u22 Z1539 22),(R (R Z5856 u48 48) u112 112),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2316 109),(R Z6966 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R Z7762 u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z164,Z3463,Z164,Z164⟩,⟨(R u24 (R u22 Z1108 22) 24),(R Z5105 u78 78),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u107 Z1828 107),Z6338,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2649,(R Z7238 u92 92),Z2649,Z2649⟩⟩,⟨⟨Z353,Z3735,Z353,Z353⟩,⟨(R u93 Z1286 93),(R (R Z5335 u48 48) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2025,Z6662,Z2025,Z2025⟩,⟨Z2819,(R Z7449 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z577 16),Z4375,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1419,(R (R Z5638 u48 48) u112 112),Z1419,Z1419⟩,⟨(R u43 Z2212 43),Z6851,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2986,Z7618,Z2986,Z2986⟩⟩,⟨⟨Z957,Z4879,Z957,Z957⟩,⟨(R u93 Z1602 93),(R Z5990 u92 92),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2338 45),(R (R Z6997 u70 70) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3184,Z7788,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3271,Z7843,(R u65 Z25 65)⟩,⟨(R u24 Z990 24),Z4940,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z6074 u70 70),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u113 Z2513 113),(R Z7032 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z191,Z3572,Z191,Z191⟩,⟨Z1161,(R (R (R Z5160 u48 48) u78 78) u112 112),Z1161,Z1161⟩,⟨Z1880,(R Z6412 u92 92),Z1880,Z1880⟩,⟨Z2676,Z7264,Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3859,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1321,Z5384,Z1321,Z1321⟩,⟨Z2062,(R Z6722 u70 70),Z2062,Z2062⟩,⟨(R u24 Z2844 24),Z7485,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z4704 u48 48) u112 112) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1495 93),(R (R Z5763 u48 48) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2240 107),(R Z6908 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),Z7714,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1007 24),Z4992,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6178,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),Z7125,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3653,Z300,Z300⟩,⟨(R Z1198 u88 88),Z5201,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1939,(R Z6538 u92 92),Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z7405,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z489,Z3881,Z489,Z489⟩,⟨Z1353,(R Z5417 u126 126),Z1353,Z1353⟩,⟨(R Z2099 u112 112),Z6792,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2872,Z7538,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z779 16),Z4772,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1516 93),(R (R Z5823 u48 48) u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2297 45),(R Z6942 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3080,(R Z7740 u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u22 Z1096 22) 24),(R Z5063 u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z1778,Z6308,Z1778,Z1778⟩,⟨(R u113 Z2605 113),Z7199,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z336,Z3707,Z336,Z336⟩,⟨(R u24 (R u22 Z1216 22) 24),(R (R Z5287 u48 48) u112 112),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨(R Z1991 u70 70),Z6596,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2787,Z7437,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4104 u48 48) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1404,Z5588,Z1404,Z1404⟩,⟨Z2195,Z6833,Z2195,Z2195⟩,⟨Z2942,Z7598,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4833 u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1578,(R (R (R Z5864 u48 48) u112 112) u126 126),Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R Z6970 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7768 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z173,Z3473,Z173,Z173⟩,⟨(R u22 Z1112 22),(R Z5117 u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1840,Z6350,Z1840,Z1840⟩,⟨Z2654,Z7243,Z2654,Z2654⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3773,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u93 Z1293 93),(R (R Z5347 u48 48) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2032,Z6686,Z2032,Z2032⟩,⟨Z2823,Z7454,Z2823,Z2823⟩⟩,⟨⟨Z593,(R (R Z4452 u48 48) u112 112),Z593,Z593⟩,⟨Z1423,(R (R (R Z5645 u48 48) u112 112) u126 126),Z1423,Z1423⟩,⟨(R u43 Z2222 43),Z6857,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2993 u126 126),Z7628,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z962,Z4891,Z962,Z962⟩,⟨Z1606,Z6008,Z1606,Z1606⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7003 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3234,Z7793,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3279,Z7850,(R u65 Z29 65)⟩,⟨(R u24 Z994 24),Z4949,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u24 (R u16 Z1639 16) 24),(R Z6098 u70 70),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u113 Z2517 113),Z7044,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3581,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1185,(R Z5169 u78 78),Z1185,Z1185⟩,⟨Z1886,Z6426,Z1886,Z1886⟩,⟨Z2680,Z7274,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z437 65),Z3863,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1325,(R (R Z5392 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2076,Z6739,Z2076,Z2076⟩,⟨(R u24 Z2850 24),(R Z7512 u92 92),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z696,Z4737,Z696,Z696⟩,⟨(R u93 Z1499 93),(R Z5777 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u43 Z2245 43),(R Z6914 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3052,Z7724,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z5015,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6198,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z7142,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,Z3671,Z320,Z320⟩,⟨(R u24 (R u22 Z1204 22) 24),(R (R Z5230 u48 48) u112 112),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨Z1964,(R Z6556 u92 92),Z1964,Z1964⟩,⟨Z2748,Z7409,Z2748,Z2748⟩⟩,⟨⟨Z501,Z3885,Z501,Z501⟩,⟨(R Z1357 u92 92),(R (R Z5527 u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6798,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2880,Z7562,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4779 u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u22 Z1530 22),(R (R Z5831 u48 48) u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2307 45),(R Z6954 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3092,(R Z7747 u92 92),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3439,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1100 22),(R Z5078 u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1782,Z6316,Z1782,Z1782⟩,⟨(R u113 Z2616 113),Z7216,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z344,Z3713,Z344,Z344⟩,⟨Z1254,(R Z5301 u126 126),Z1254,Z1254⟩,⟨(R Z1995 u70 70),Z6614,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2801,Z7441,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4171 u48 48) u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1410 u92 92),(R Z5596 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2201,(R Z6839 u92 92),Z2201,Z2201⟩,⟨Z2959,Z7602,Z2959,Z2959⟩⟩,⟨⟨Z924,(R (R Z4844 u48 48) u112 112),Z924,Z924⟩,⟨Z1589,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1589,Z1589⟩,⟨(R u109 Z2325 109),(R Z6985 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3171,Z7777,Z3171,Z3171⟩⟩⟩,⟨⟨⟨Z178,Z3505,Z178,Z178⟩,⟨Z1148,(R (R Z5125 u78 78) u126 126),Z1148,Z1148⟩,⟨Z1850,Z6366,Z1850,Z1850⟩,⟨Z2663,(R Z7248 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z3799,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1309,Z5356,Z1309,Z1309⟩,⟨Z2043,Z6694,Z2043,Z2043⟩,⟨Z2830,Z7458,Z2830,Z2830⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4570 u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1427,(R (R Z5667 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u107 Z2227 107),Z6871,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2997 u126 126),(R Z7688 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z970,(R (R Z4897 u48 48) u112 112),Z970,Z970⟩,⟨(R u93 Z1610 93),(R Z6034 u70 70),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7007 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3246,Z7813,Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3262,Z7833,(R u1 Z18 1)⟩,⟨Z981,(R Z4911 u78 78),Z981,Z981⟩,⟨Z1615,(R Z6050 u70 70),Z1615,Z1615⟩,⟨(R u113 Z2506 113),(R Z7023 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z184,Z3550,Z184,Z184⟩,⟨(R u24 Z1153 24),(R Z5150 u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1862,Z6384,Z1862,Z1862⟩,⟨Z2668,(R Z7255 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3827,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1314,Z5375,Z1314,Z1314⟩,⟨Z2049,Z6712,Z2049,Z2049⟩,⟨Z2835,Z7477,Z2835,Z2835⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4674 u48 48) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1433,(R (R Z5698 u48 48) u112 112),Z1433,Z1433⟩,⟨(R u107 Z2233 107),(R Z6892 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),(R Z7695 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z35,Z3308,Z35,Z35⟩,⟨Z999,Z4976,Z999,Z999⟩,⟨Z1655,(R Z6132 u92 92),Z1655,Z1655⟩,⟨Z2522,Z7086,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z237 65),Z3620,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1190,(R (R (R Z5184 u48 48) u78 78) u112 112),Z1190,Z1190⟩,⟨(R u45 Z1892 45),Z6498,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),Z7288,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨Z1340,Z5404,Z1340,Z1340⟩,⟨Z2085,Z6760,Z2085,Z2085⟩,⟨(R u24 Z2859 24),(R Z7526 u92 92),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z764,(R Z4756 u78 78),Z764,Z764⟩,⟨(R u93 Z1506 93),(R Z5784 u126 126),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 Z2270 107),(R Z6935 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3073,Z7729,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5037 u48 48) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1768,Z6220,Z1768,Z1768⟩,⟨Z2575,Z7189,Z2575,Z2575⟩⟩,⟨⟨Z329,Z3680,Z329,Z329⟩,⟨(R u24 Z1209 24),Z5250,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1972,Z6570,Z1972,Z1972⟩,⟨Z2772,Z7415,Z2772,Z2772⟩⟩,⟨⟨Z509,Z4012,Z509,Z509⟩,⟨Z1362,(R (R Z5572 u48 48) u112 112),Z1362,Z1362⟩,⟨Z2175,Z6809,Z2175,Z2175⟩,⟨(R Z2891 u88 88),Z7583,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R u16 Z802 16) u48 48),Z4789,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R u22 Z1536 22),(R (R Z5853 u48 48) u112 112),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 Z2313 109),(R Z6963 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3102 u92 92),(R Z7759 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z159,Z3458,Z159,Z159⟩,⟨(R u22 Z1105 22),(R Z5085 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u107 Z1818 107),Z6332,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2646,Z7223,Z2646,Z2646⟩⟩,⟨⟨Z350,Z3721,Z350,Z350⟩,⟨(R Z1280 u29 29),(R Z5310 u126 126),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2020,Z6638,Z2020,Z2020⟩,⟨Z2816,(R Z7446 u92 92),Z2816,Z2816⟩⟩,⟨⟨Z559,Z4280,Z559,Z559⟩,⟨Z1416,(R (R Z5627 u48 48) u112 112),Z1416,Z1416⟩,⟨Z2206,(R Z6847 u92 92),Z2206,Z2206⟩,⟨Z2975,Z7612,Z2975,Z2975⟩⟩,⟨⟨(R Z934 u86 86),Z4868,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u93 Z1599 93),Z5972,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2335 45),(R (R Z6992 u70 70) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3181,Z7784,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3266,Z7838,(R u65 Z22 65)⟩,⟨Z986,(R (R Z4919 u78 78) u126 126),Z986,Z986⟩,⟨Z1623,(R (R Z6064 u70 70) u92 92),Z1623,Z1623⟩,⟨(R u113 Z2510 113),(R Z7029 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z188,Z3559,Z188,Z188⟩,⟨(R u24 Z1157 24),(R Z5154 u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1875,Z6398,Z1875,Z1875⟩,⟨Z2673,Z7260,Z2673,Z2673⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3847,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1318,Z5379,Z1318,Z1318⟩,⟨Z2055,(R Z6718 u70 70),Z2055,Z2055⟩,⟨Z2839,Z7482,Z2839,Z2839⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4698 u48 48) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1439,(R Z5707 u126 126),Z1439,Z1439⟩,⟨(R u107 Z2237 107),(R Z6904 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3035 107),Z7708,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3316 u112 112) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R (R Z4986 u48 48) u112 112),Z1003,Z1003⟩,⟨(R (R Z1675 u80 80) u88 88),Z6160,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z7103,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3639,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1195 u88 88),(R (R Z5190 u78 78) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1925 109),Z6526,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z7400,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z483,Z3878,Z483,Z483⟩,⟨Z1350,(R (R Z5409 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2094,Z6787,Z2094,Z2094⟩,⟨Z2868,(R Z7530 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R Z775 u80 80),(R Z4765 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1513 93),(R (R Z5808 u48 48) u112 112),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u107 Z2277 107),(R Z6939 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3077,(R Z7736 u92 92),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z5048 u48 48) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1772,Z6298,Z1772,Z1772⟩,⟨(R u113 Z2602 113),Z7194,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z333,Z3686,Z333,Z333⟩,⟨(R u24 (R u22 Z1213 22) 24),(R (R Z5272 u48 48) u112 112),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z1983,Z6588,Z1983,Z1983⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7434 u92 92),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4060,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1385,(R (R Z5580 u48 48) u112 112),Z1385,Z1385⟩,⟨Z2179,Z6813,Z2179,Z2179⟩,⟨(R u113 Z2921 113),(R Z7593 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4798,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1546 93),Z5857,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2317 109),(R Z6967 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3108 45),(R Z7763 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z166,Z3464,Z166,Z166⟩,⟨(R u24 (R u22 Z1109 22) 24),(R (R (R Z5110 u48 48) u78 78) u112 112),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨(R u107 Z1830 107),Z6342,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2650,Z7239,Z2650,Z2650⟩⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,⟨(R u93 Z1287 93),Z5336,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2026,Z6674,Z2026,Z2026⟩,⟨Z2820,(R Z7450 u92 92),Z2820,Z2820⟩⟩,⟨⟨Z579,(R (R Z4402 u48 48) u112 112),Z579,Z579⟩,⟨Z1420,Z5639,Z1420,Z1420⟩,⟨(R u43 Z2213 43),Z6852,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2987,Z7619,Z2987,Z2987⟩⟩,⟨⟨Z958,Z4880,Z958,Z958⟩,⟨Z1603,(R Z5992 u92 92),Z1603,Z1603⟩,⟨(R u45 Z2339 45),(R (R Z6999 u70 70) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,Z7790,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3273,Z7844,(R u65 Z26 65)⟩,⟨Z991,Z4942,Z991,Z991⟩,⟨(R u24 Z1634 24),(R Z6082 u70 70),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨(R u113 Z2514 113),(R Z7033 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z192,Z3575,Z192,Z192⟩,⟨Z1163,(R (R Z5163 u78 78) u126 126),Z1163,Z1163⟩,⟨Z1882,Z6414,Z1882,Z1882⟩,⟨Z2677,Z7268,Z2677,Z2677⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨Z1322,(R (R Z5385 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2065,(R Z6725 u70 70),Z2065,Z2065⟩,⟨Z2846,Z7486,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4706 u48 48) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1496 93),Z5765,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2241 107),(R Z6910 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3044 107),Z7718,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),(R (R Z4997 u48 48) u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6182,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7134 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,Z3654,Z309,Z309⟩,⟨(R Z1199 u88 88),(R (R Z5203 u48 48) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,(R Z6550 u92 92),Z1943,Z1943⟩,⟨Z2731,Z7406,Z2731,Z2731⟩⟩,⟨⟨Z495,Z3882,Z495,Z495⟩,⟨(R Z1354 u92 92),Z5515,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2100 u112 112),Z6793,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2874,Z7545,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z780 16),Z4774,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1517 93),(R (R Z5828 u48 48) u112 112),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2298 45),(R Z6944 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3083,(R Z7744 u92 92),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3432,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u22 Z1097 22) 24),(R (R (R Z5068 u48 48) u78 78) u112 112),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z1779,(R Z6310 u92 92),Z1779,Z1779⟩,⟨(R u113 Z2612 113),Z7200,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z3708,Z340,Z340⟩,⟨(R u24 (R u22 Z1217 22) 24),(R (R Z5293 u48 48) u112 112),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨(R Z1992 u70 70),Z6598,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2795,Z7438,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z545 107),(R Z4152 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1407 u92 92),Z5590,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2197,Z6834,Z2197,Z2197⟩,⟨Z2946,Z7599,Z2946,Z2946⟩⟩,⟨⟨Z883,Z4835,Z883,Z883⟩,⟨Z1579,(R (R Z5865 u48 48) u112 112),Z1579,Z1579⟩,⟨(R u109 Z2322 109),(R (R Z6982 u70 70) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7772,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z175,Z3498,Z175,Z175⟩,⟨(R u22 Z1114 22),(R Z5121 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1841,Z6358,Z1841,Z1841⟩,⟨Z2659,Z7244,Z2659,Z2659⟩⟩,⟨⟨(R u24 Z363 24),Z3793,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1304,Z5353,Z1304,Z1304⟩,⟨Z2035,Z6688,Z2035,Z2035⟩,⟨Z2827,Z7455,Z2827,Z2827⟩⟩,⟨⟨Z606,(R (R Z4494 u48 48) u112 112),Z606,Z606⟩,⟨Z1424,(R (R Z5646 u48 48) u112 112),Z1424,Z1424⟩,⟨(R u43 Z2224 43),Z6863,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2994 u126 126),Z7629,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z967,(R (R Z4894 u48 48) u112 112),Z967,Z967⟩,⟨Z1607,Z6010,Z1607,Z1607⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7004 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3235,Z7795,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3282,Z7851,(R u65 Z30 65)⟩,⟨(R u24 Z995 24),(R Z4950 u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u16 Z1641 16),(R Z6100 u70 70),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2518 113),Z7049,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3585,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1186,(R (R (R Z5173 u48 48) u78 78) u112 112),Z1186,Z1186⟩,⟨Z1887,Z6430,Z1887,Z1887⟩,⟨Z2681,Z7281,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),Z3864,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1326,Z5397,Z1326,Z1326⟩,⟨Z2078,Z6742,Z2078,Z2078⟩,⟨(R u24 Z2853 24),Z7518,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z724,Z4743,Z724,Z724⟩,⟨(R u93 Z1500 93),(R (R Z5779 u48 48) u112 112),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u43 Z2246 43),(R Z6915 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3063,Z7725,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R (R Z5016 u48 48) u112 112),Z1031,Z1031⟩,⟨Z1731,Z6208,Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z7144,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z321,Z3672,Z321,Z321⟩,⟨(R u24 (R u22 Z1205 22) 24),Z5241,(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z1965,(R Z6560 u92 92),Z1965,Z1965⟩,⟨(R u22 Z2749 22),Z7410,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z505,Z3886,Z505,Z505⟩,⟨Z1358,Z5529,Z1358,Z1358⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6800,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2883,Z7563,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z788 16),Z4780,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1531,(R (R Z5838 u48 48) u112 112),Z1531,Z1531⟩,⟨(R u45 Z2309 45),(R Z6955 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3095,(R Z7752 u92 92),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3451,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1101 22),(R Z5079 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1784,Z6318,Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z7217 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z346,Z3715,Z346,Z346⟩,⟨(R Z1275 u29 29),(R (R Z5303 u48 48) u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z1996,Z6620,Z1996,Z1996⟩,⟨Z2807,Z7442,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1411 u92 92),(R (R Z5612 u48 48) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2202,(R Z6842 u92 92),Z2202,Z2202⟩,⟨Z2962,Z7603,Z2962,Z2962⟩⟩,⟨⟨(R Z930 u86 86),Z4846,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1590,(R Z5869 u126 126),Z1590,Z1590⟩,⟨(R u109 Z2326 109),(R Z6987 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3173,Z7778,Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z179,Z3506,Z179,Z179⟩,⟨(R u24 Z1149 24),(R (R (R Z5133 u48 48) u78 78) u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1853,Z6368,Z1853,Z1853⟩,⟨Z2664,(R Z7249 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u16 Z368 16),Z3800,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1310,(R (R Z5358 u48 48) u112 112),Z1310,Z1310⟩,⟨Z2044,Z6696,Z2044,Z2044⟩,⟨Z2831,Z7459,Z2831,Z2831⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4572 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1428,Z5669,Z1428,Z1428⟩,⟨(R u107 Z2228 107),Z6872,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2998 u126 126),(R Z7689 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z971,(R Z4901 u126 126),Z971,Z971⟩,⟨(R u93 Z1611 93),(R Z6036 u70 70),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7008 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3252,Z7815,Z3252,Z3252⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35129 ok35129)
