import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s33709 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205077) (lf 8316179847344176) (lf 3589)) (node (lf 7663276581) (lf 17480969944128) (lf 7663276581) (lf 7663276581)) (node (lf 34410426544) (lf 8739493169369146) (lf 34410426544) (lf 34410426544)) (node (lf 62245573) (lf 6485625580573708) (lf 62245573) (lf 62245573))) (node (node (lf 22720877189) (lf 214357) (lf 8601373194116200) (lf 22720877189)) (node (lf 46485135) (lf 15415749165096) (lf 46485135) (lf 46485135)) (node (lf 62235333) (lf 28357195790) (lf 62235333) (lf 62235333)) (node (lf 8812479994762410) (lf 31986867236) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7400970914441363) (lf 20438861336) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 93751) (lf 8738251655375896) (lf 93751) (lf 93751)) (node (lf 16796599297172) (lf 16383601597488) (lf 16796599297172) (lf 16796599297172)) (node (lf 65922739) (lf 32798992446) (lf 65922739) (lf 65922739))) (node (node (lf 41760403) (lf 13422887981086) (lf 41760403) (lf 41760403)) (node (lf 25145726619) (lf 7471616398224424) (lf 25145726619) (lf 25145726619)) (node (lf 128715) (lf 8596275067897864) (lf 128715) (lf 128715)) (node (lf 66975467) (lf 8317827504185380) (lf 66975467) (lf 66975467)))) (node (node (node (lf 99987) (lf 197927) (lf 17624981366832) (lf 99987)) (node (lf 24874667657) (lf 14596229081166) (lf 24874667657) (lf 24874667657)) (node (lf 28641168005) (lf 8739906291539008) (lf 28641168005) (lf 28641168005)) (node (lf 64868007) (lf 8386543760207884) (lf 64868007) (lf 64868007))) (node (node (lf 44898955) (lf 218465) (lf 44898955) (lf 44898955)) (node (lf 16380783056014) (lf 14593531357242) (lf 16380783056014) (lf 16380783056014)) (node (lf 6020685853485730830) (lf 58555454) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288819943) (lf 23935345706) (lf 34288819943) (lf 34288819943))) (node (node (lf 40184453) (lf 25007300666) (lf 40184453) (lf 40184453)) (node (lf 8668436978558102) (lf 7472851201331224) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111255) (lf 27939086396) (lf 111255) (lf 111255)) (node (lf 33354359) (lf 32811051116) (lf 33354359) (lf 33354359))) (node (node (lf 10069198377856014) (lf 17068644167710) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8740695583) (lf 8458015774642216) (lf 8740695583) (lf 8740695583)) (node (lf 12391577405141072) (lf 12112897269768) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 13449173917023294) (lf 12666679619622) (lf 13449173917023294) (lf 13449173917023294)))) (node (node (node (lf 43326085) (lf 210231) (lf 8319479455993912) (lf 43326085)) (node (lf 8175442375035016) (lf 17484863044704) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 14112034313) (lf 8458844703336520) (lf 14112034313) (lf 14112034313)) (node (lf 32407670441) (lf 5992632319232014) (lf 32407670441) (lf 32407670441))) (node (node (lf 18564731638790) (lf 215409) (lf 18564731638790) (lf 18564731638790)) (node (lf 32392958609) (lf 17069311586376) (lf 32392958609) (lf 32392958609)) (node (lf 54894225) (lf 29973575716) (lf 54894225) (lf 54894225)) (node (lf 15195230801) (lf 27963465776) (lf 15195230801) (lf 15195230801))) (node (node (lf 48050839) (lf 30115962976) (lf 48050839) (lf 48050839)) (node (lf 10985778093510680) (lf 7048440515153950) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 25473609) (lf 16248990390376) (lf 25473609) (lf 25473609)) (node (lf 64868023) (lf 7330053738222628) (lf 64868023) (lf 64868023))) (node (node (lf 10766853) (lf 13218609922102) (lf 10766853) (lf 10766853)) (node (lf 34276212383) (lf 8949636793922614) (lf 34276212383) (lf 34276212383)) (node (lf 6381115388755739682) (lf 17617723096072) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560930497) (lf 6697148158074922) (lf 34560930497) (lf 34560930497)))) (node (node (node (lf 43851399) (lf 198981) (lf 16248963387452) (lf 43851399)) (node (lf 28595725) (lf 11566116261918) (lf 28595725) (lf 28595725)) (node (lf 31327621769) (lf 15346759126024) (lf 31327621769) (lf 31327621769)) (node (lf 8741766846058664) (lf 11289874155540) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 19499129481) (lf 211325) (lf 19499129481) (lf 19499129481)) (node (lf 8527424342803602) (lf 6766277536267288) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 43603) (lf 34418281510) (lf 43603) (lf 43603)) (node (lf 34557254353) (lf 31186800696) (lf 34557254353) (lf 34557254353))) (node (node (lf 24870464137) (lf 13426107645976) (lf 24870464137) (lf 24870464137)) (node (lf 25952604825) (lf 7261196016713758) (lf 25952604825) (lf 25952604825)) (node (lf 8741146621743256) (lf 22047377416) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 34559349433) (lf 7331015810904100) (lf 34559349433) (lf 34559349433))) (node (node (lf 31048683143) (lf 14182433463354) (lf 31048683143) (lf 31048683143)) (node (lf 8740172337) (lf 8458842287417398) (lf 8740172337) (lf 8740172337)) (node (lf 8530729332999330) (lf 31712139276) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 201987) (lf 16240641865770) (lf 201987) (lf 201987))))) (node (node (node (node (lf 34323) (lf 214297) (lf 14317294483504) (lf 34323)) (node (lf 14107824677) (lf 14595415386184) (lf 14107824677) (lf 14107824677)) (node (lf 38467) (lf 7895892866672698) (lf 38467) (lf 38467)) (node (lf 60132005) (lf 8315212942824460) (lf 60132005) (lf 60132005))) (node (node (lf 27022140041) (lf 210263) (lf 27022140041) (lf 27022140041)) (node (lf 62743183) (lf 12806288077878) (lf 62743183) (lf 62743183)) (node (lf 31730013380) (lf 16246155302932) (lf 31730013380) (lf 31730013380)) (node (lf 57965) (lf 23665860646) (lf 57965) (lf 57965))) (node (node (lf 18969802318852) (lf 21244167710) (lf 18969802318852) (lf 18969802318852)) (node (lf 8470687271) (lf 7260782894543896) (lf 8470687271) (lf 8470687271)) (node (lf 45639) (lf 28366633010) (lf 45639) (lf 45639)) (node (lf 31779413) (lf 31726819396) (lf 31779413) (lf 31779413))) (node (node (lf 49100427) (lf 13216058474526) (lf 49100427) (lf 49100427)) (node (lf 17205419664538) (lf 8949360036965416) (lf 17205419664538) (lf 17205419664538)) (node (lf 25475669) (lf 11425702497288) (lf 25475669) (lf 25475669)) (node (lf 17488499299514) (lf 17623367602212) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 9703941) (lf 207143) (lf 13081412925496) (lf 9703941)) (node (lf 31319216805) (lf 17482447125582) (lf 31319216805) (lf 31319216805)) (node (lf 8036632260609156) (lf 8740318608402496) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16270021193) (lf 16786373244940) (lf 16270021193) (lf 16270021193))) (node (node (lf 53288587) (lf 200035) (lf 53288587) (lf 53288587)) (node (lf 17064489) (lf 17479749401658) (lf 17064489) (lf 17064489)) (node (lf 8389164252632206) (lf 60931688) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 63299279) (lf 26351274026) (lf 63299279) (lf 63299279))) (node (node (lf 55913093) (lf 25812607040) (lf 55913093) (lf 55913093)) (node (lf 94777) (lf 7473263518194712) (lf 94777) (lf 94777)) (node (lf 114375) (lf 31730751548) (lf 114375) (lf 114375)) (node (lf 31254071) (lf 5992772710976548) (lf 31254071) (lf 31254071))) (node (node (lf 15281266963598) (lf 13425306530856) (lf 15281266963598) (lf 15281266963598)) (node (lf 17062196791) (lf 8458840408369192) (lf 17062196791) (lf 17062196791)) (node (lf 24202299617360) (lf 17615844040712) (lf 24202299617360) (lf 24202299617360)) (node (lf 34560931519) (lf 13078997006374) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 51726981) (lf 201017) (lf 13494536666172) (lf 51726981)) (node (lf 61699755) (lf 10878116183064) (lf 61699755) (lf 61699755)) (node (lf 14114132489) (lf 8952250549977160) (lf 14114132489) (lf 14114132489)) (node (lf 32407669449) (lf 8315213211259918) (lf 32407669449) (lf 32407669449))) (node (node (lf 21378702983) (lf 199029) (lf 21378702983) (lf 21378702983)) (node (lf 10770410849977362) (lf 17070116892750) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 32401366673) (lf 16385209064484) (lf 32401366673) (lf 32401366673)) (node (lf 12955629021876304) (lf 32795322416) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 48053911) (lf 33328799864) (lf 48053911) (lf 48053911)) (node (lf 65368759) (lf 6556821374921758) (lf 65368759) (lf 65368759)) (node (lf 23368217) (lf 16799283079276) (lf 23368217) (lf 23368217)) (node (lf 13237654830239832) (lf 17615046071332) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 60115589) (lf 14182432414774) (lf 60115589) (lf 60115589)) (node (lf 50165407) (lf 7894517940256822) (lf 50165407) (lf 50165407)) (node (lf 117443) (lf 8600947992350728) (lf 117443) (lf 117443)) (node (lf 34559353569) (lf 8385998030921770) (lf 34559353569) (lf 34559353569)))) (node (node (node (lf 6977933276680327) (lf 206149) (lf 16386939738172) (lf 6977933276680327)) (node (lf 16015885) (lf 13765139533854) (lf 16015885) (lf 16015885)) (node (lf 8177644761352328) (lf 16246152157192) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29153899) (lf 16787446986772) (lf 29153899) (lf 29153899))) (node (node (lf 28097979021) (lf 219517) (lf 28097979021) (lf 28097979021)) (node (lf 47008405) (lf 6415121007530008) (lf 47008405) (lf 47008405)) (node (lf 124627) (lf 15352405205034) (lf 124627) (lf 124627)) (node (lf 34557252273) (lf 67203128) (lf 34557252273) (lf 34557252273))) (node (node (lf 14868143221908) (lf 14590446446616) (lf 14868143221908) (lf 14868143221908)) (node (lf 8738943295639704) (lf 7261745772531742) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 47643) (lf 27952979976) (lf 47643) (lf 47643)) (node (lf 9024343486091448) (lf 13078728570916) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 8104935117636742) (lf 16518895689786) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 21998972991536) (lf 8953347645694006) (lf 21998972991536) (lf 21998972991536)) (node (lf 27576901) (lf 6485213263710220) (lf 27576901) (lf 27576901)) (node (lf 206083) (lf 17617732009002) (lf 206083) (lf 206083))))) (node (node (node (node (lf 75397) (lf 213279) (lf 16791205083184) (lf 75397)) (node (lf 14107824649) (lf 15420057501768) (lf 14107824649) (lf 14107824649)) (node (lf 100933) (lf 8952248670928954) (lf 100933) (lf 100933)) (node (lf 27577895) (lf 8315625259687948) (lf 27577895) (lf 27577895))) (node (node (lf 7048438653193348) (lf 212315) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 50157199) (lf 14592994486326) (lf 50157199) (lf 50157199)) (node (lf 31730010252) (lf 55399466) (lf 31730010252) (lf 31730010252)) (node (lf 122479) (lf 25544916006) (lf 122479) (lf 122479))) (node (node (lf 18977856170500) (lf 22591381544) (lf 18977856170500) (lf 18977856170500)) (node (lf 5588619561984091174) (lf 8949632767390744) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 48663) (lf 28368205880) (lf 48663) (lf 48663)) (node (lf 64349909) (lf 31998401616) (lf 64349909) (lf 64349909))) (node (node (lf 78988) (lf 13765120656926) (lf 78988) (lf 78988)) (node (lf 17070651) (lf 8457053701960744) (lf 17070651) (lf 17070651)) (node (lf 48719) (lf 17614501858312) (lf 48719) (lf 48719)) (node (lf 26129806186588) (lf 6204154091426854) (lf 26129806186588) (lf 26129806186588)))) (node (node (node (lf 9710085) (lf 203051) (lf 16242520913976) (lf 9710085)) (node (lf 24876765833) (lf 17070935568468) (lf 24876765833) (lf 24876765833)) (node (lf 60658375) (lf 8742242753765440) (lf 60658375) (lf 60658375)) (node (lf 6489413298765219912) (lf 22048950286) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 38083211) (lf 201065) (lf 38083211) (lf 38083211)) (node (lf 20905770115624) (lf 15418970390592) (lf 20905770115624) (lf 20905770115624)) (node (lf 13040393801) (lf 64077428) (lf 13040393801) (lf 13040393801)) (node (lf 8953355324476622) (lf 31988440106) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 8139287) (lf 26894737480) (lf 8139287) (lf 8139287)) (node (lf 7664849433) (lf 8951419473799192) (lf 7664849433) (lf 7664849433)) (node (lf 102039) (lf 67151420) (lf 102039) (lf 102039)) (node (lf 65400563) (lf 8174203796737060) (lf 65400563) (lf 65400563))) (node (node (lf 20003) (lf 13770111881256) (lf 20003) (lf 20003)) (node (lf 50691771) (lf 8952246255009832) (lf 50691771) (lf 50691771)) (node (lf 34418834648) (lf 8316174478635016) (lf 34418834648) (lf 34418834648)) (node (lf 34291441343) (lf 8316590822030374) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 10228231) (lf 219451) (lf 16380765699132) (lf 10228231)) (node (lf 16015915) (lf 13214578409496) (lf 16015915) (lf 16015915)) (node (lf 27030030985) (lf 8459670142369870) (lf 27030030985) (lf 27030030985)) (node (lf 31332864681) (lf 8316587600804878) (lf 31332864681) (lf 31332864681))) (node (node (lf 54338191) (lf 213369) (lf 54338191) (lf 54338191)) (node (lf 5516420955310408722) (lf 17483239062612) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 63292113) (lf 14523475451942) (lf 63292113) (lf 63292113)) (node (lf 12955628752379952) (lf 25548061746) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 7656974857) (lf 34129116227) (lf 7656974857) (lf 7656974857)) (node (lf 33468804777) (lf 7893827524258846) (lf 33468804777) (lf 33468804777)) (node (lf 65385173) (lf 34423809652) (lf 65385173) (lf 65385173)) (node (lf 13237654827085880) (lf 7330466055086116) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 10351220159693830) (lf 16517144830006) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 66944695) (lf 7261748993757238) (lf 66944695) (lf 66944695)) (node (lf 118467) (lf 22048425996) (lf 118467) (lf 118467)) (node (lf 17695061958880) (lf 7331016616210474) (lf 17695061958880) (lf 17695061958880)))) (node (node (node (lf 4758337233296296964) (lf 221513) (lf 8317830993846334) (lf 4758337233296296964)) (node (lf 28604965) (lf 17063674441758) (lf 28604965) (lf 28604965)) (node (lf 106187) (lf 14523468636172) (lf 106187) (lf 106187)) (node (lf 65919723) (lf 23665336356) (lf 65919723) (lf 65919723))) (node (node (lf 14317311563912) (lf 213375) (lf 14317311563912) (lf 14317311563912)) (node (lf 64320165) (lf 7470652178059288) (lf 64320165) (lf 64320165)) (node (lf 6128983214411523140) (lf 14523746509872) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 9023792654438576) (lf 60870716) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 79387) (lf 15419375140888) (lf 79387) (lf 79387)) (node (lf 8202774059) (lf 8739489411272734) (lf 8202774059) (lf 8202774059)) (node (lf 63003) (lf 5851894024521736) (lf 63003) (lf 63003)) (node (lf 9024343214502072) (lf 16239836559396) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 5513169417) (lf 13769707917376) (lf 5513169417) (lf 5513169417)) (node (lf 34544647865) (lf 7894518477127738) (lf 34544647865) (lf 34544647865)) (node (lf 28625445) (lf 8314800625960972) (lf 28625445) (lf 28625445)) (node (lf 222127) (lf 17623369175082) (lf 222127) (lf 222127))))) (node (node (node (node (lf 83591) (lf 220447) (lf 17618538891312) (lf 83591)) (node (lf 31317118629) (lf 17481623703587) (lf 31317118629) (lf 31317118629)) (node (lf 5840189336398889988) (lf 8458018995867712) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62771943) (lf 6908800121466892) (lf 62771943) (lf 62771943))) (node (node (lf 11279883) (lf 211297) (lf 11279883) (lf 11279883)) (node (lf 62738063) (lf 17479212530742) (lf 62738063) (lf 62738063)) (node (lf 14918915599) (lf 58549298) (lf 14918915599) (lf 14918915599)) (node (lf 12886153900119142) (lf 31987391526) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 55913107) (lf 24470429750) (lf 55913107) (lf 55913107)) (node (lf 24878337687) (lf 8457463871340568) (lf 24878337687) (lf 24878337687)) (node (lf 111315) (lf 16385214307384) (lf 111315) (lf 111315)) (node (lf 64342741) (lf 32004693096) (lf 64342741) (lf 64342741))) (node (node (lf 8463857167) (lf 14594742986782) (lf 8463857167) (lf 8463857167)) (node (lf 97855) (lf 8950047231737896) (lf 97855) (lf 97855)) (node (lf 114383) (lf 8174474916549640) (lf 114383) (lf 114383)) (node (lf 26128998774844) (lf 17615046595622) (lf 26128998774844) (lf 26128998774844)))) (node (node (node (lf 39129733) (lf 199987) (lf 8317005554812984) (lf 39129733)) (node (lf 8175442375036068) (lf 16522768597059) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 8106588688450694) (lf 8458432386473032) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 6489413298765205544) (lf 27954552846) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 72325) (lf 205711) (lf 72325) (lf 72325)) (node (lf 50684561) (lf 14183093541960) (lf 50684561) (lf 50684561)) (node (lf 23104797842504) (lf 15347303339044) (lf 23104797842504) (lf 23104797842504)) (node (lf 15195757105) (lf 24742228016) (lf 15195757105) (lf 15195757105))) (node (node (lf 14433815) (lf 28496961620) (lf 14433815) (lf 14433815)) (node (lf 16257413673) (lf 8953343619162136) (lf 16257413673) (lf 16257413673)) (node (lf 25473621) (lf 16247776925758) (lf 25473621) (lf 25473621)) (node (lf 66973427) (lf 6204153822991396) (lf 66973427) (lf 66973427))) (node (node (lf 85667) (lf 15419379335208) (lf 85667) (lf 85667)) (node (lf 25954184863) (lf 7049680686969910) (lf 25954184863) (lf 25954184863)) (node (lf 54887) (lf 15961199507464) (lf 54887) (lf 54887)) (node (lf 9024755801373886) (lf 8389845784776742) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 39654023) (lf 215361) (lf 15970863194172) (lf 39654023)) (node (lf 11291149) (lf 15413601681432) (lf 11291149) (lf 11291149)) (node (lf 29178038921) (lf 8742247048732768) (lf 29178038921) (lf 29178038921)) (node (lf 33481396905) (lf 38828052) (lf 33481396905) (lf 33481396905))) (node (node (lf 27824823943) (lf 219513) (lf 27824823943) (lf 27824823943)) (node (lf 49112723) (lf 17074680295536) (lf 49112723) (lf 49112723)) (node (lf 30253879953) (lf 15972892725286) (lf 30253879953) (lf 30253879953)) (node (lf 32409244337) (lf 48265272) (lf 32409244337) (lf 32409244337))) (node (node (lf 5047131659050690568) (lf 13422886408216) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 65372857) (lf 7049677465744414) (lf 65372857) (lf 65372857)) (node (lf 59093657) (lf 5780013451320328) (lf 59093657) (lf 59093657)) (node (lf 33485083321) (lf 8597103459721252) (lf 33485083321) (lf 33485083321))) (node (node (lf 44387975) (lf 13219146793018) (lf 44387975) (lf 44387975)) (node (lf 98881) (lf 8739492632498230) (lf 98881) (lf 98881)) (node (lf 120483) (lf 24732790796) (lf 120483) (lf 120483)) (node (lf 9059871722946752) (lf 17616926699562) (lf 9059871722946752) (lf 9059871722946752)))) (node (node (node (lf 22722974343) (lf 218447) (lf 17623912863812) (lf 22722974343)) (node (lf 50160299) (lf 13216725893160) (lf 50160299) (lf 50160299)) (node (lf 54892173) (lf 16795909023756) (lf 54892173) (lf 54892173)) (node (lf 62772939) (lf 26349701156) (lf 62772939) (lf 62772939))) (node (node (lf 40708755) (lf 221567) (lf 40708755) (lf 40708755)) (node (lf 32797451428) (lf 7049401782529048) (lf 32797451428) (lf 32797451428)) (node (lf 29181184661) (lf 15349990849584) (lf 29181184661) (lf 29181184661)) (node (lf 9023792384942256) (lf 131132) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 81563) (lf 17475181233688) (lf 81563) (lf 81563)) (node (lf 25684698795) (lf 6556822717099048) (lf 25684698795) (lf 25684698795)) (node (lf 114331) (lf 11288263542792) (lf 114331) (lf 114331)) (node (lf 63083) (lf 8316590553594916) (lf 63083) (lf 63083))) (node (node (lf 14105727527) (lf 16518487007296) (lf 14105727527) (lf 14105727527)) (node (lf 17618139967664) (lf 7261749530628154) (lf 17618139967664) (lf 17618139967664)) (node (lf 64344805) (lf 6485350702664716) (lf 64344805) (lf 64344805)) (node (lf 208137) (lf 12255704933424) (lf 208137) (lf 208137)))))) (node (node (node (node (node (lf 5639) (lf 206101) (lf 17616928272432) (lf 5639)) (node (lf 6587435529) (lf 14183098522696) (lf 6587435529) (lf 6587435529)) (node (lf 99907) (lf 8950599403475002) (lf 99907) (lf 99907)) (node (lf 62245541) (lf 11701117277196) (lf 62245541) (lf 62245541))) (node (node (lf 22722974341) (lf 217429) (lf 17624996046952) (lf 22722974341)) (node (lf 62743207) (lf 16515260801064) (lf 62743207) (lf 62743207)) (node (lf 54889101) (lf 29967808526) (lf 54889101) (lf 54889101)) (node (lf 121453) (lf 32792176676) (lf 121453) (lf 121453))) (node (node (lf 76309) (lf 21917409304) (lf 76309) (lf 76309)) (node (lf 8470687283) (lf 8949357889481752) (lf 8470687283) (lf 8470687283)) (node (lf 8599858840176788) (lf 16795918460976) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 8813030826419378) (lf 67206206) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 41760395) (lf 12528863702046) (lf 41760395) (lf 41760395)) (node (lf 33737762475) (lf 7893828866436136) (lf 33737762475) (lf 33737762475)) (node (lf 104091) (lf 17614233421832) (lf 104091) (lf 104091)) (node (lf 66975419) (lf 17620146364452) (lf 66975419) (lf 66975419)))) (node (node (node (lf 6836920372497540) (lf 200999) (lf 8316180115779634) (lf 6836920372497540)) (node (lf 31321313959) (lf 15420862808142) (lf 31321313959) (lf 31321313959)) (node (lf 60140229) (lf 8951012525644864) (lf 60140229) (lf 60140229)) (node (lf 60657319) (lf 14312462645260) (lf 60657319) (lf 60657319))) (node (node (lf 53287563) (lf 220075) (lf 53287563) (lf 53287563)) (node (lf 16380783053966) (lf 15418165084218) (lf 16380783053966) (lf 16380783053966)) (node (lf 6020685853350202382) (lf 51422788) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 63299303) (lf 24740655146) (lf 63299303) (lf 63299303))) (node (node (lf 28628560517) (lf 25002280506) (lf 28628560517) (lf 28628560517)) (node (lf 8668024526163094) (lf 7895063669542936) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 108231) (lf 31165818428) (lf 108231) (lf 108231)) (node (lf 31780455) (lf 67229804) (lf 31780455) (lf 31780455))) (node (node (lf 5155429569463331854) (lf 17480961031198) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062723127) (lf 8950596987555880) (lf 17062723127) (lf 17062723127)) (node (lf 12391577405141072) (lf 6697143594672136) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 13449173914926142) (lf 8175441015762982) (lf 13449173914926142) (lf 13449173914926142)))) (node (node (node (lf 51714693) (lf 214327) (lf 17623372845112) (lf 51714693)) (node (lf 87595) (lf 17074693664880) (lf 87595) (lf 87595)) (node (lf 14114132549) (lf 8951425916250184) (lf 14114132549) (lf 14114132549)) (node (lf 33481412265) (lf 11289068849166) (lf 33481412265) (lf 33481412265))) (node (node (lf 21378702987) (lf 216433) (lf 21378702987) (lf 21378702987)) (node (lf 32397157009) (lf 17481628449864) (lf 32397157009) (lf 32397157009)) (node (lf 28105872017) (lf 15349987703844) (lf 28105872017) (lf 28105872017)) (node (lf 15195230769) (lf 31184703536) (lf 15195230769) (lf 15195230769))) (node (node (lf 41758355) (lf 32255058032) (lf 41758355) (lf 41758355)) (node (lf 50688695) (lf 8455815409192990) (lf 50688695) (lf 50688695)) (node (lf 31769177) (lf 16386432490600) (lf 31769177) (lf 31769177)) (node (lf 8953906156129462) (lf 8174478674646052) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 10280713976038404) (lf 13426115510326) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 50165431) (lf 7050093003833398) (lf 50165431) (lf 50165431)) (node (lf 118501) (lf 8177086256685064) (lf 118501) (lf 118501)) (node (lf 34560926433) (lf 7330466860392490) (lf 34560926433) (lf 34560926433)))) (node (node (node (lf 52240007) (lf 200005) (lf 16386402865212) (lf 52240007)) (node (lf 16015909) (lf 12528188943390) (lf 16015909) (lf 16015909)) (node (lf 8177645701663940) (lf 28355622920) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8742248285573288) (lf 17614236567572) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 28089589389) (lf 212349) (lf 28089589389) (lf 28089589389)) (node (lf 48588453) (lf 7047752515075096) (lf 48588453) (lf 48588453)) (node (lf 42563) (lf 15348110221354) (lf 42563) (lf 42563)) (node (lf 34557254321) (lf 31723673656) (lf 34557254321) (lf 34557254321))) (node (node (lf 29165431433) (lf 13765812719640) (lf 29165431433) (lf 29165431433)) (node (lf 33470902953) (lf 7472302250819614) (lf 33470902953) (lf 33470902953)) (node (lf 48733) (lf 22852686856) (lf 48733) (lf 48733)) (node (lf 34559341241) (lf 8175440747327524) (lf 34559341241) (lf 34559341241))) (node (node (lf 48057991) (lf 14593515615267) (lf 48057991) (lf 48057991)) (node (lf 11263474171670576) (lf 8459666921144374) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 117349) (lf 67180556) (lf 117349) (lf 117349)) (node (lf 203659) (lf 16378081343530) (lf 203659) (lf 203659))))) (node (node (node (node (lf 4650039322884967428) (lf 218393) (lf 15966568216624) (lf 4650039322884967428)) (node (lf 14103628297) (lf 14595394670659) (lf 14103628297) (lf 14103628297)) (node (lf 101059) (lf 8458842824288314) (lf 101059) (lf 101059)) (node (lf 8601235784829092) (lf 17615039779852) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 27022144137) (lf 214359) (lf 27022144137) (lf 27022144137)) (node (lf 50157223) (lf 13218604941366) (lf 50157223) (lf 50157223)) (node (lf 27970341004) (lf 55396388) (lf 27970341004) (lf 27970341004)) (node (lf 63298283) (lf 23934297126) (lf 63298283) (lf 63298283))) (node (node (lf 18977856170514) (lf 21918982174) (lf 18977856170514) (lf 18977856170514)) (node (lf 15988453943) (lf 7471889128649752) (lf 15988453943) (lf 15988453943)) (node (lf 61017) (lf 15966836663858) (lf 61017) (lf 61017)) (node (lf 30722645) (lf 67209284) (lf 30722645) (lf 30722645))) (node (node (lf 40708749) (lf 13426109218846) (lf 40708749) (lf 40708749)) (node (lf 17205419660442) (lf 6768203829113896) (lf 17205419660442) (lf 17205419660442)) (node (lf 49757) (lf 8174200038640648) (lf 49757) (lf 49757)) (node (lf 32303725) (lf 8390120394250276) (lf 32303725) (lf 32303725)))) (node (node (node (lf 18092549) (lf 208167) (lf 13493731358776) (lf 18092549)) (node (lf 24874666633) (lf 15421659725908) (lf 24874666633) (lf 24874666633)) (node (lf 20746823) (lf 8951424842508352) (lf 20746823) (lf 20746823)) (node (lf 16270021161) (lf 34396469260) (lf 16270021161) (lf 16270021161))) (node (node (lf 44906123) (lf 207203) (lf 44906123) (lf 44906123)) (node (lf 29647401) (lf 13769702936640) (lf 29647401) (lf 29647401)) (node (lf 8389164252630158) (lf 61974124) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 66969323) (lf 27961892906) (lf 66969323) (lf 66969323))) (node (node (lf 109205) (lf 25807586880) (lf 109205) (lf 109205)) (node (lf 8739122729) (lf 7895888303269912) (lf 8739122729) (lf 8739122729)) (node (lf 126687) (lf 31999188028) (lf 126687) (lf 126687)) (node (lf 33353319) (lf 6203878945082404) (lf 33353319) (lf 33353319))) (node (node (lf 15281266961550) (lf 13216730873896) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062196767) (lf 8740315387177000) (lf 17062196767) (lf 17062196767)) (node (lf 34553049809) (lf 12662653087752) (lf 34553049809) (lf 34553049809)) (node (lf 34560929519) (lf 14315952306214) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 6907426824589445) (lf 205113) (lf 14319173532732) (lf 6907426824589445)) (node (lf 61691531) (lf 11565310955544) (lf 61691531) (lf 61691531)) (node (lf 5912387943877872708) (lf 8742243827507272) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32407669417) (lf 17616919359502) (lf 32407669417) (lf 32407669417))) (node (node (lf 38084231) (lf 205173) (lf 38084231) (lf 38084231)) (node (lf 10774259678340642) (lf 15421654745172) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 59089609) (lf 16795915315236) (lf 59089609) (lf 59089609)) (node (lf 12955629021876272) (lf 67199024) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 48049799) (lf 33323806787) (lf 48049799) (lf 48049799)) (node (lf 25952611993) (lf 6767927609027614) (lf 25952611993) (lf 25952611993)) (node (lf 31765017) (lf 34421712492) (lf 31765017) (lf 31765017)) (node (lf 13237654830239800) (lf 6486041118662692) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 15690632610948) (lf 14594749278262) (lf 15690632610948) (lf 15690632610948)) (node (lf 66944699) (lf 8457467897872438) (lf 66944699) (lf 66944699)) (node (lf 117411) (lf 17623360262152) (lf 117411) (lf 117411)) (node (lf 34559353537) (lf 17615852953642) (lf 34559353537) (lf 34559353537)))) (node (node (node (lf 70153) (lf 211273) (lf 34421659708) (lf 70153)) (node (lf 28604977) (lf 14589773260830) (lf 28604977) (lf 28604977)) (node (lf 8177645701663880) (lf 16385201724424) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 28628523) (lf 17623900280852) (lf 28628523) (lf 28628523))) (node (node (lf 12114126772360) (lf 221565) (lf 12114126772360) (lf 12114126772360)) (node (lf 64317093) (lf 6555858496933912) (lf 64317093) (lf 64317093)) (node (lf 108179) (lf 16246161070122) (lf 108179) (lf 108179)) (node (lf 32407659185) (lf 49839164) (lf 32407659185) (lf 32407659185))) (node (node (lf 7612489329617032) (lf 14594741413912) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 95803) (lf 7472852006637598) (lf 95803) (lf 95803)) (node (lf 42523) (lf 31174217736) (lf 42523) (lf 42523)) (node (lf 9024343486083256) (lf 13491047004196) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 86569) (lf 17068651507770) (lf 86569) (lf 86569)) (node (lf 21998972989488) (lf 7050093540704314) (lf 21998972989488) (lf 21998972989488)) (node (lf 27576869) (lf 11288800413708) (lf 27576869) (lf 27576869)) (node (lf 207763) (lf 17618537318442) (lf 207763) (lf 207763))))) (node (node (node (node (lf 99973) (lf 215327) (lf 34405906480) (lf 99973)) (node (lf 23800925861) (lf 16519569137736) (lf 23800925861) (lf 23800925861)) (node (lf 13578310213) (lf 7261750335934528) (lf 13578310213) (lf 13578310213)) (node (lf 29150759) (lf 8597100238495756) (lf 29150759) (lf 29150759))) (node (node (lf 7048439726935172) (lf 215387) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 62750379) (lf 15417628213302) (lf 62750379) (lf 62750379)) (node (lf 106063) (lf 58545194) (lf 106063) (lf 106063)) (node (lf 17075330639) (lf 27960844326) (lf 17075330639) (lf 17075330639))) (node (node (lf 40184467) (lf 22586361384) (lf 40184467) (lf 40184467)) (node (lf 5588619561984091158) (lf 7050088977301528) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 60999) (lf 15971286831160) (lf 60999) (lf 60999)) (node (lf 33484557013) (lf 32803711056) (lf 33484557013) (lf 33484557013))) (node (node (lf 40446092) (lf 13770109259806) (lf 40446092) (lf 40446092)) (node (lf 17070651) (lf 8949634914874408) (lf 17070651) (lf 17070651)) (node (lf 65119) (lf 6204150064894984) (lf 65119) (lf 65119)) (node (lf 26129806186556) (lf 11704606938150) (lf 26129806186556) (lf 26129806186556)))) (node (node (node (lf 18098693) (lf 198961) (lf 16792278825016) (lf 18098693)) (node (lf 31321318057) (lf 17483252431956) (lf 31321318057) (lf 31321318057)) (node (lf 52792967) (lf 8953348987871296) (lf 52792967) (lf 52792967)) (node (lf 6489413298765219880) (lf 23659569166) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 72331) (lf 207209) (lf 72331) (lf 72331)) (node (lf 50684585) (lf 16518482026560) (lf 50684585) (lf 50684585)) (node (lf 15187877449) (lf 131295) (lf 15187877449) (lf 15187877449)) (node (lf 123505) (lf 32793749546) (lf 123505) (lf 123505))) (node (node (lf 14430743) (lf 27691655246) (lf 14430743) (lf 14430743)) (node (lf 16255315497) (lf 8459662894612504) (lf 16255315497) (lf 16255315497)) (node (lf 126615) (lf 67216956) (lf 126615) (lf 126615)) (node (lf 66974455) (lf 8314941286140964) (lf 66974455) (lf 66974455))) (node (node (lf 22051) (lf 14178803555368) (lf 22051) (lf 22051)) (node (lf 25954186911) (lf 8742239532539944) (lf 25954186911) (lf 25954186911)) (node (lf 34418834640) (lf 17616917786632) (lf 34418834640) (lf 34418834640)) (node (lf 9024756340350174) (lf 8177090283216934) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 10231303) (lf 209815) (lf 34409577532) (lf 10231303)) (node (lf 12867085) (lf 13764334227480) (lf 12867085) (lf 12867085)) (node (lf 28104298121) (lf 8459670947676244) (lf 28104298121) (lf 28104298121)) (node (lf 33483510473) (lf 17623898707982) (lf 33483510473) (lf 33483510473))) (node (node (lf 41754251) (lf 214393) (lf 41754251) (lf 41754251)) (node (lf 49114803) (lf 16522776993888) (lf 49114803) (lf 49114803)) (node (lf 59089553) (lf 15348109172774) (lf 59089553) (lf 59089553)) (node (lf 32409246441) (lf 31185227826) (lf 32409246441) (lf 32409246441))) (node (node (lf 9855475836790792) (lf 34142494846) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 33468804761) (lf 8456777481874462) (lf 33468804761) (lf 33468804761)) (node (lf 56994457) (lf 34423815796) (lf 56994457) (lf 56994457)) (node (lf 13237654558650424) (lf 8174890991509540) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 5299825683971458054) (lf 16518894641206) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34275683999) (lf 7472855227863094) (lf 34275683999) (lf 34275683999)) (node (lf 118435) (lf 22316862476) (lf 118435) (lf 118435)) (node (lf 17695061958848) (lf 8175441552633898) (lf 17695061958848) (lf 17695061958848)))) (node (node (node (lf 20573393543) (lf 210255) (lf 8390123883911230) (lf 20573393543)) (node (lf 28592653) (lf 17475991305246) (lf 28592653) (lf 28592653)) (node (lf 120523) (lf 14524542382092) (lf 120523) (lf 120523)) (node (lf 62248651) (lf 24739082276) (lf 62248651) (lf 62248651))) (node (node (lf 6040083) (lf 215423) (lf 6040083) (lf 6040083)) (node (lf 64320149) (lf 8737289582694424) (lf 64320149) (lf 64320149)) (node (lf 6128138514200037396) (lf 14524551819312) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8495820645179568) (lf 61921340) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 8140307) (lf 16514591809560) (lf 8140307) (lf 8140307)) (node (lf 8471209515) (lf 8950595645378590) (lf 8471209515) (lf 8471209515)) (node (lf 6237280849675981850) (lf 5992631513925640) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 128635) (lf 16377276037156) (lf 128635) (lf 128635))) (node (node (lf 14103629349) (lf 13770118172736) (lf 14103629349) (lf 14103629349)) (node (lf 34544647857) (lf 8457468434743354) (lf 34544647857) (lf 34544647857)) (node (lf 30722629) (lf 8596275604768780) (lf 30722629) (lf 30722629)) (node (lf 198921) (lf 8390121199556650) (lf 198921) (lf 198921))))) (node (node (node (node (lf 99975) (lf 198949) (lf 17620149510192) (lf 99975)) (node (lf 24876765863) (lf 17481633430600) (lf 24876765863) (lf 24876765863)) (node (lf 11406619796866052) (lf 8739493974675520) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 64869095) (lf 7331012589678604) (lf 64869095) (lf 64869095))) (node (node (lf 19668491) (lf 213345) (lf 19668491) (lf 19668491)) (node (lf 62750351) (lf 13219141812282) (lf 62750351) (lf 62750351)) (node (lf 6020685853485732934) (lf 58552376) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12885191691914318) (lf 32792700966) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 40184453) (lf 24465409590) (lf 40184453) (lf 40184453)) (node (lf 33200369319) (lf 8738938850148376) (lf 33200369319) (lf 33200369319)) (node (lf 114393) (lf 34418290744) (lf 114393) (lf 114393)) (node (lf 17075377129684) (lf 32810002536) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 10069194215795726) (lf 15419376713758) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8740697655) (lf 7261747114709032) (lf 8740697655) (lf 8740697655)) (node (lf 130783) (lf 8315212405953544) (lf 130783) (lf 130783)) (node (lf 130687) (lf 12116923801638) (lf 130687) (lf 130687)))) (node (node (node (lf 43324037) (lf 202035) (lf 17618540988472) (lf 43324037)) (node (lf 8174891678910600) (lf 16522790363232) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 102985) (lf 8739907365280840) (lf 102985) (lf 102985)) (node (lf 6489413298764681256) (lf 31712663566) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 73231) (lf 209263) (lf 73231) (lf 73231)) (node (lf 63275697) (lf 14595410405448) (lf 63275697) (lf 63275697)) (node (lf 54894281) (lf 14523474927652) (lf 54894281) (lf 54894281)) (node (lf 15195755089) (lf 46168112) (lf 15195755089) (lf 15195755089))) (node (node (lf 40185491) (lf 28505350228) (lf 40185491) (lf 40185491)) (node (lf 16257413657) (lf 6415121812836382) (lf 16257413657) (lf 16257413657)) (node (lf 23374409) (lf 34418293822) (lf 23374409) (lf 23374409)) (node (lf 64874167) (lf 6485628801799204) (lf 64874167) (lf 64874167))) (node (node (lf 87715) (lf 16518890971176) (lf 87715) (lf 87715)) (node (lf 34276212407) (lf 7471893155181622) (lf 34276212407) (lf 34276212407)) (node (lf 58983) (lf 16236078462984) (lf 58983) (lf 58983)) (node (lf 8989227831901374) (lf 17623904999462) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 43848327) (lf 219457) (lf 16245742149692) (lf 43848327)) (node (lf 28595749) (lf 16513113317400) (lf 28595749) (lf 28595749)) (node (lf 31325522569) (lf 8953353282838624) (lf 31325522569) (lf 31325522569)) (node (lf 8742248285587656) (lf 31177363476) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 54337159) (lf 221561) (lf 54337159) (lf 54337159)) (node (lf 63796915) (lf 17486997159024) (lf 63796915) (lf 63796915)) (node (lf 32401363601) (lf 16246160021542) (lf 32401363601) (lf 32401363601)) (node (lf 34557255345) (lf 25549634616) (lf 34557255345) (lf 34557255345))) (node (node (lf 9857679021583368) (lf 13424765463576) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 48583321) (lf 7260783699850270) (lf 48583321) (lf 48583321)) (node (lf 65385161) (lf 5850382196022280) (lf 65385161) (lf 65385161)) (node (lf 34559355625) (lf 17615851380772) (lf 34559355625) (lf 34559355625))) (node (node (lf 60641959) (lf 13426116558906) (lf 60641959) (lf 60641959)) (node (lf 8740698681) (lf 8950598866604086) (lf 8740698681) (lf 8740698681)) (node (lf 124611) (lf 36730892) (lf 124611) (lf 124611)) (node (lf 17694254547136) (lf 13079533877290) (lf 17694254547136) (lf 17694254547136)))) (node (node (node (lf 27017941639) (lf 203089) (lf 8389851421921360) (lf 27017941639)) (node (lf 46487183) (lf 13766481711144) (lf 46487183) (lf 46487183)) (node (lf 62232261) (lf 34415122444) (lf 62232261) (lf 62232261)) (node (lf 62772907) (lf 27960320036) (lf 62772907) (lf 62772907))) (node (node (lf 47000211) (lf 51191843) (lf 47000211) (lf 47000211)) (node (lf 32797451412) (lf 7471614250740760) (lf 32797451412) (lf 32797451412)) (node (lf 32939281045) (lf 14527773057072) (lf 32939281045) (lf 32939281045)) (node (lf 30729779) (lf 27967135806) (lf 30729779) (lf 30729779))) (node (node (lf 79507) (lf 17475181250072) (lf 79507) (lf 79507)) (node (lf 33738815155) (lf 6767928951204904) (lf 33738815155) (lf 33738815155)) (node (lf 108235) (lf 8174062599686152) (lf 108235) (lf 108235)) (node (lf 63035) (lf 17617730436132) (lf 63035) (lf 63035))) (node (node (lf 7661178377) (lf 16518897262656) (lf 7661178377) (lf 7661178377)) (node (lf 34410429624) (lf 7472855764734010) (lf 34410429624) (lf 34410429624)) (node (lf 61196997) (lf 8314938064915468) (lf 61196997) (lf 61196997)) (node (lf 200975) (lf 17616122962992) (lf 200975) (lf 200975)))))) (node (node (node (node (node (lf 34311) (lf 211225) (lf 13080339183664) (lf 34311)) (node (lf 14105727525) (lf 14183106911304) (lf 14105727525) (lf 14105727525)) (node (lf 35395) (lf 7473268081597498) (lf 35395) (lf 35395)) (node (lf 64342725) (lf 7330050516997132) (lf 64342725) (lf 64342725))) (node (node (lf 22722978441) (lf 218453) (lf 17624997095532) (lf 22722978441)) (node (lf 50160271) (lf 17065016619048) (lf 50160271) (lf 50160271)) (node (lf 62235277) (lf 58533908) (lf 62235277) (lf 62235277)) (node (lf 29678187) (lf 67192868) (lf 29678187) (lf 29678187))) (node (node (lf 11415071251) (lf 20438877720) (lf 11415071251) (lf 11415071251)) (node (lf 7664854567) (lf 6768201681630232) (lf 7664854567) (lf 7664854567)) (node (lf 16796195850388) (lf 34415140912) (lf 16796195850388) (lf 16796195850388)) (node (lf 125557) (lf 27968708676) (lf 125557) (lf 125557))) (node (node (lf 49102491) (lf 13424767036446) (lf 49102491) (lf 49102491)) (node (lf 13081846043802) (lf 8456778824051752) (lf 13081846043802) (lf 13081846043802)) (node (lf 128667) (lf 5992768952880136) (lf 128667) (lf 128667)) (node (lf 65922747) (lf 8319476771639332) (lf 65922747) (lf 65922747)))) (node (node (node (lf 68101) (lf 202023) (lf 16791473518642) (lf 68101)) (node (lf 24876765861) (lf 16520374444110) (lf 24876765861) (lf 24876765861)) (node (lf 55937669) (lf 7895893671979072) (lf 55937669) (lf 55937669)) (node (lf 8671741968485542) (lf 15961736378380) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 40705675) (lf 221537) (lf 40705675) (lf 40705675)) (node (lf 16380781481102) (lf 16517676720186) (lf 16380781481102) (lf 16380781481102)) (node (lf 8389164252632262) (lf 58558532) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288819919) (lf 44595242) (lf 34288819919) (lf 34288819919))) (node (node (lf 55915157) (lf 26221289530) (lf 55915157) (lf 55915157)) (node (lf 8668436978551958) (lf 8739488605966360) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126675) (lf 31193878588) (lf 126675) (lf 126675)) (node (lf 31780407) (lf 67230830) (lf 31780407) (lf 31780407))) (node (node (lf 15277104901262) (lf 12529536101416) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062723103) (lf 8739903070313512) (lf 17062723103) (lf 17062723103)) (node (lf 24202299619416) (lf 8174887233413128) (lf 24202299619416) (lf 24202299619416)) (node (lf 13449173378055230) (lf 8316178505166886) (lf 13449173378055230) (lf 13449173378055230)))) (node (node (node (lf 43330181) (lf 219447) (lf 17623909718072) (lf 43330181)) (node (lf 10492234942923786) (lf 17487010528368) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 10890807817) (lf 8459669337063496) (lf 10890807817) (lf 10890807817)) (node (lf 31333388969) (lf 8314800894396430) (lf 31333388969) (lf 31333388969))) (node (node (lf 38084235) (lf 218023) (lf 38084235) (lf 38084235)) (node (lf 16518490706064) (lf 14596215711822) (lf 16518490706064) (lf 16518490706064)) (node (lf 32405562063) (lf 15972892200996) (lf 32405562063) (lf 32405562063)) (node (lf 15195218481) (lf 31721576496) (lf 15195218481) (lf 15195218481))) (node (node (lf 48049811) (lf 32250060867) (lf 48049811) (lf 48049811)) (node (lf 48590505) (lf 8737290388000798) (lf 48590505) (lf 48590505)) (node (lf 25473561) (lf 34420670056) (lf 25473561) (lf 25473561)) (node (lf 127609) (lf 8315216164049956) (lf 127609) (lf 127609))) (node (node (lf 44386949) (lf 13768365740086) (lf 44386949) (lf 44386949)) (node (lf 25684700831) (lf 7261199237939254) (lf 25684700831) (lf 25684700831)) (node (lf 120549) (lf 8319473013542920) (lf 120549) (lf 120549)) (node (lf 34560926401) (lf 8174891796815914) (lf 34560926401) (lf 34560926401)))) (node (node (node (lf 43855495) (lf 202053) (lf 16798721298492) (lf 43855495)) (node (lf 12864013) (lf 12803066852382) (lf 12864013) (lf 12864013)) (node (lf 7614145052117128) (lf 29966235656) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8742248285049000) (lf 12114507882516) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 23794621065) (lf 213919) (lf 23794621065) (lf 23794621065)) (node (lf 48588437) (lf 8455127409114136) (lf 48588437) (lf 48588437)) (node (lf 109267) (lf 29975148586) (lf 109267) (lf 109267)) (node (lf 32408707761) (lf 31992110136) (lf 32408707761) (lf 32408707761))) (node (node (lf 12664958429320) (lf 13770107686936) (lf 12664958429320) (lf 12664958429320)) (node (lf 33470902937) (lf 8457464676646942) (lf 33470902937) (lf 33470902937)) (node (lf 47691) (lf 23657996296) (lf 47691) (lf 47691)) (node (lf 33481405113) (lf 8316178236731428) (lf 33481405113) (lf 33481405113))) (node (node (lf 60649127) (lf 14594750326842) (lf 60649127) (lf 60649127)) (node (lf 11263474171670576) (lf 8952248134058038) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 28627557) (lf 5992632050796556) (lf 28627557) (lf 28627557)) (node (lf 204035) (lf 34404333610) (lf 204035) (lf 204035))))) (node (node (node (node (lf 69253) (lf 220441) (lf 16241447172144) (lf 69253)) (node (lf 14107828777) (lf 14595423774792) (lf 14107828777) (lf 14107828777)) (node (lf 102083) (lf 8951424037201978) (lf 102083) (lf 102083)) (node (lf 118375) (lf 6486037897437196) (lf 118375) (lf 118375))) (node (node (lf 5921439234722948) (lf 218455) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 44912271) (lf 13768360759350) (lf 44912271) (lf 44912271)) (node (lf 31730013324) (lf 58542116) (lf 31730013324) (lf 31730013324)) (node (lf 63298277) (lf 24739606566) (lf 63298277) (lf 63298277))) (node (node (lf 9716662359303172) (lf 21244184094) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8470160935) (lf 7894101596861464) (lf 8470160935) (lf 8470160935)) (node (lf 45591) (lf 16246163167282) (lf 45591) (lf 45591)) (node (lf 13096848487663700) (lf 31193092176) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 40446092) (lf 13765120640542) (lf 40446092) (lf 40446092)) (node (lf 17205014647962) (lf 7049678807921704) (lf 17205014647962) (lf 17205014647962)) (node (lf 47701) (lf 8314937528044552) (lf 47701) (lf 47701)) (node (lf 32303677) (lf 17623904475172) (lf 32303677) (lf 32303677)))) (node (node (node (lf 5511685) (lf 197931) (lf 14318368225336) (lf 5511685)) (node (lf 31321313957) (lf 15421668114516) (lf 31321313957) (lf 31321313957)) (node (lf 27041351) (lf 8459668263321664) (lf 27041351) (lf 27041351)) (node (lf 15194165801) (lf 8319473550413836) (lf 15194165801) (lf 15194165801))) (node (node (lf 53302923) (lf 209251) (lf 53302923) (lf 53302923)) (node (lf 29655601) (lf 14182019800128) (lf 29655601) (lf 29655601)) (node (lf 8389164117101710) (lf 61980268) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66969319) (lf 31183130666) (lf 66969319) (lf 66969319))) (node (node (lf 55913093) (lf 26222862400) (lf 55913093) (lf 55913093)) (node (lf 8739122713) (lf 8458838260885528) (lf 8739122713) (lf 8739122713)) (node (lf 114327) (lf 32804497468) (lf 114327) (lf 114327)) (node (lf 33353271) (lf 6485353923890212) (lf 33353271) (lf 33353271))) (node (node (lf 7824008685366414) (lf 13426111840296) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062194719) (lf 8951421621282856) (lf 17062194719) (lf 17062194719)) (node (lf 17622443339984) (lf 6908799584595976) (lf 17622443339984) (lf 17622443339984)) (node (lf 34560929471) (lf 15965226039334) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 69127) (lf 210235) (lf 15968447265852) (lf 69127)) (node (lf 16105366963338) (lf 12527383637016) (lf 16105366963338) (lf 16105366963338)) (node (lf 5911824443228325896) (lf 8953350061613128) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33481411273) (lf 16236883769358) (lf 33481411273) (lf 33481411273))) (node (node (lf 27821153927) (lf 203659) (lf 27821153927) (lf 27821153927)) (node (lf 10774259140674578) (lf 16521166381140) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 63283913) (lf 34415134756) (lf 63283913) (lf 63283913)) (node (lf 12955629021863984) (lf 24742752306) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 6414433838244998) (lf 33337188472) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 33470902967) (lf 7049402587835422) (lf 33470902967) (lf 33470902967)) (node (lf 59093717) (lf 34421718636) (lf 59093717) (lf 59093717)) (node (lf 13237654830231608) (lf 12116655366180) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 10347921624810502) (lf 15417633194038) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 34275686047) (lf 8738942876680246) (lf 34275686047) (lf 34275686047)) (node (lf 120551) (lf 17623897135112) (lf 120551) (lf 120551)) (node (lf 34559345345) (lf 12667216490538) (lf 34559345345) (lf 34559345345)))) (node (node (node (lf 9808654857) (lf 214345) (lf 34422185020) (lf 9808654857)) (node (lf 28598797) (lf 15414406987806) (lf 28598797) (lf 28598797)) (node (lf 8177645701662856) (lf 34418266120) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29152811) (lf 22323153956) (lf 29152811) (lf 29152811))) (node (node (lf 14313150027912) (lf 210303) (lf 14313150027912) (lf 14313150027912)) (node (lf 64317077) (lf 6766964731039768) (lf 64317077) (lf 64317077)) (node (lf 109141) (lf 16385210637354) (lf 109141) (lf 109141)) (node (lf 34557239985) (lf 51415100) (lf 34557239985) (lf 34557239985))) (node (node (lf 14868143221896) (lf 15413589067288) (lf 14868143221896) (lf 14868143221896)) (node (lf 8471737907) (lf 7895064474849310) (lf 8471737907) (lf 8471737907)) (node (lf 63051) (lf 31711090696) (lf 63051) (lf 63051)) (node (lf 8777846451450040) (lf 14315683870756) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 6587436581) (lf 17479754382394) (lf 6587436581) (lf 6587436581)) (node (lf 21998972465200) (lf 7261199774810170) (lf 21998972465200) (lf 21998972465200)) (node (lf 30726757) (lf 7329638200133644) (lf 30726757) (lf 30726757)) (node (lf 209815) (lf 8317828309491754) (lf 209815) (lf 209815))))) (node (node (node (node (lf 71303) (lf 217375) (lf 8316592164207664) (lf 71303)) (node (lf 24874667685) (lf 17069316567112) (lf 24874667685) (lf 24874667685)) (node (lf 11427678725) (lf 7472856570040384) (lf 11427678725) (lf 11427678725)) (node (lf 31247911) (lf 17615845089292) (lf 31247911) (lf 31247911))) (node (node (lf 7048439728771718) (lf 218459) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 62740111) (lf 16517139849270) (lf 62740111) (lf 62740111)) (node (lf 14919441935) (lf 55402544) (lf 14919441935) (lf 14919441935)) (node (lf 17074804303) (lf 31182082086) (lf 17074804303) (lf 17074804303))) (node (node (lf 40184467) (lf 26216570920) (lf 40184467) (lf 40184467)) (node (lf 5588619149531696150) (lf 7472301445513240) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 60951) (lf 16246164740152) (lf 60951) (lf 60951)) (node (lf 65399525) (lf 67215440) (lf 65399525) (lf 65399525))) (node (node (lf 75916) (lf 14178131155998) (lf 75916) (lf 75916)) (node (lf 31291) (lf 7472303592996904) (lf 31291) (lf 31291)) (node (lf 48671) (lf 6485625043702792) (lf 48671) (lf 48671)) (node (lf 26129806178364) (lf 8174478943081510) (lf 26129806178364) (lf 26129806178364)))) (node (node (node (lf 18106885) (lf 203057) (lf 34408003640) (lf 18106885)) (node (lf 31319216777) (lf 16522768597027) (lf 31319216777) (lf 31319216777)) (node (lf 54365831) (lf 7473269960645704) (lf 54365831) (lf 54365831)) (node (lf 6489131342348980264) (lf 24733315086) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 38083205) (lf 209257) (lf 38083205) (lf 38083205)) (node (lf 46486161) (lf 17068237844544) (lf 46486161) (lf 46486161)) (node (lf 15192072783) (lf 15346766466084) (lf 15192072783) (lf 15192072783)) (node (lf 15195757161) (lf 67195946) (lf 15195757161) (lf 15195757161))) (node (node (lf 8138259) (lf 27686640707) (lf 8138259) (lf 8138259)) (node (lf 16255315481) (lf 8952244107526168) (lf 16255315481) (lf 16255315481)) (node (lf 8670640303869078) (lf 67223100) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65400551) (lf 8385310030842916) (lf 65400551) (lf 65400551))) (node (node (lf 26147) (lf 14182428744744) (lf 26147) (lf 26147)) (node (lf 34276212411) (lf 8953895522463784) (lf 34276212411) (lf 34276212411)) (node (lf 17622443339984) (lf 13074970474504) (lf 17622443339984) (lf 17622443339984)) (node (lf 9024756340341950) (lf 8317827772620838) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 18619911) (lf 211265) (lf 15969252575292) (lf 18619911)) (node (lf 28598827) (lf 14176651090968) (lf 28598827) (lf 28598827)) (node (lf 31327621829) (lf 8741145926484052) (lf 31327621829) (lf 31327621829)) (node (lf 33483510441) (lf 22855832596) (lf 33483510441) (lf 33483510441))) (node (node (lf 27824823947) (lf 215971) (lf 27824823947) (lf 27824823947)) (node (lf 48064147) (lf 17072532811872) (lf 48064147) (lf 48064147)) (node (lf 63283857) (lf 28363487270) (lf 63283857) (lf 63283857)) (node (lf 34557255405) (lf 31722100786) (lf 34557255405) (lf 34557255405))) (node (node (lf 9857674860046344) (lf 13421544225816) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50688681) (lf 8949358694788126) (lf 50688681) (lf 50688681)) (node (lf 59093705) (lf 5779876012365832) (lf 59093705) (lf 59093705)) (node (lf 34559356649) (lf 8315628480913444) (lf 34559356649) (lf 34559356649))) (node (node (lf 10351222038742022) (lf 17068650459190) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 66944671) (lf 7895067696074806) (lf 66944671) (lf 66944671)) (node (lf 124651) (lf 22853735436) (lf 124651) (lf 124651)) (node (lf 17695061950656) (lf 8316179042037802) (lf 17695061950656) (lf 17695061950656)))) (node (node (node (lf 22720877191) (lf 215375) (lf 17623911290942) (lf 22720877191)) (node (lf 28604941) (lf 12529531120680) (lf 28604941) (lf 28604941)) (node (lf 104075) (lf 28356671500) (lf 104075) (lf 104075)) (node (lf 62248619) (lf 43022372) (lf 62248619) (lf 62248619))) (node (node (lf 13380115) (lf 217471) (lf 13380115) (lf 13380115)) (node (lf 64309909) (lf 6556820569615384) (lf 64309909) (lf 64309909)) (node (lf 6128983214411523092) (lf 28366108720) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 9023792654426288) (lf 62446652) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 8140299) (lf 16518886776856) (lf 8140299) (lf 8140299)) (node (lf 5660817894048293914) (lf 8459663699918878) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114379) (lf 6203737748031496) (lf 114379) (lf 114379)) (node (lf 65147) (lf 16789594470436) (lf 65147) (lf 65147))) (node (node (lf 7663276583) (lf 14182435036224) (lf 7663276583) (lf 7663276583)) (node (lf 34544644785) (lf 8738943413551162) (lf 34544644785) (lf 34544644785)) (node (lf 26511909) (lf 17614234470412) (lf 26511909) (lf 26511909)) (node (lf 200969) (lf 17623906048042) (lf 200969) (lf 200969))))) (node (node (node (node (lf 83595) (lf 199973) (lf 17623907620912) (lf 83595)) (node (lf 23800925833) (lf 17481623703619) (lf 23800925833) (lf 23800925833)) (node (lf 55939781) (lf 8950600208781376) (lf 55939781) (lf 55939781)) (node (lf 61197991) (lf 8175437526102028) (lf 61197991) (lf 61197991))) (node (node (lf 37558923) (lf 215393) (lf 37558923) (lf 37558923)) (node (lf 16380783056038) (lf 13768897630266) (lf 16380783056038) (lf 16380783056038)) (node (lf 6020121941324106766) (lf 108092) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288819947) (lf 67193894) (lf 34288819947) (lf 34288819947))) (node (node (lf 78485) (lf 26220240950) (lf 78485) (lf 78485)) (node (lf 6697699689188502) (lf 8950045084254232) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111303) (lf 25523158076) (lf 111303) (lf 111303)) (node (lf 126583) (lf 67227752) (lf 126583) (lf 126583))) (node (node (lf 10069198377858070) (lf 16514593382430) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8740697631) (lf 7472853348814888) (lf 8740697631) (lf 8740697631)) (node (lf 114335) (lf 8385581150655496) (lf 114335) (lf 114335)) (node (lf 17076903487) (lf 8174891259944998) (lf 17076903487) (lf 17076903487)))) (node (node (node (lf 51712645) (lf 205107) (lf 8317830188539960) (lf 51712645)) (node (lf 8175441434724488) (lf 17072546181216) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 14112034373) (lf 8951013599386696) (lf 14112034373) (lf 14112034373)) (node (lf 33483510503) (lf 31981100046) (lf 33483510503) (lf 33483510503))) (node (node (lf 10611334667) (lf 211313) (lf 10611334667) (lf 10611334667)) (node (lf 63267473) (lf 15420044132424) (lf 63267473) (lf 63267473)) (node (lf 59089615) (lf 15348108648484) (lf 59089615) (lf 59089615)) (node (lf 15195755057) (lf 25547537456) (lf 15195755057) (lf 15195755057))) (node (node (lf 41759383) (lf 30107574368) (lf 41759383) (lf 41759383)) (node (lf 16255308313) (lf 6555859302240286) (lf 16255308313) (lf 16255308313)) (node (lf 31765077) (lf 16246171031632) (lf 31765077) (lf 31765077)) (node (lf 66973415) (lf 11704338502692) (lf 66973415) (lf 66973415))) (node (node (lf 91811) (lf 12806293058614) (lf 91811) (lf 91811)) (node (lf 50691743) (lf 7894105623393334) (lf 50691743) (lf 50691743)) (node (lf 54851) (lf 34395420680) (lf 54851) (lf 54851)) (node (lf 34560930545) (lf 6486041923969066) (lf 34560930545) (lf 34560930545)))) (node (node (node (lf 52236935) (lf 220481) (lf 16383181627452) (lf 52236935)) (node (lf 16012813) (lf 17062869135384) (lf 16012813) (lf 16012813)) (node (lf 31329723081) (lf 58527752) (lf 31329723081) (lf 31329723081)) (node (lf 8742248285587624) (lf 31714236436) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 54345359) (lf 199555) (lf 54345359) (lf 54345359)) (node (lf 63792787) (lf 17488070900856) (lf 63792787) (lf 63792787)) (node (lf 32405562001) (lf 16385209588774) (lf 32405562001) (lf 32405562001)) (node (lf 34557254377) (lf 26354944056) (lf 34557254377) (lf 34557254377))) (node (node (lf 9857679021582344) (lf 12803740038168) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 65368745) (lf 8949633572697118) (lf 65368745) (lf 65368745)) (node (lf 56988313) (lf 5991119685426184) (lf 56988313) (lf 56988313)) (node (lf 34559355609) (lf 12666411184164) (lf 34559355609) (lf 34559355609))) (node (node (lf 24606232199) (lf 13768902611002) (lf 24606232199) (lf 24606232199)) (node (lf 8740698673) (lf 7895480012938294) (lf 8740698673) (lf 8740698673)) (node (lf 124579) (lf 25538100236) (lf 124579) (lf 124579)) (node (lf 197891) (lf 14316489177130) (lf 197891) (lf 197891)))) (node (node (node (lf 27022135943) (lf 211285) (lf 17623916009552) (lf 27022135943)) (node (lf 62743211) (lf 14178798574632) (lf 62743211) (lf 62743211)) (node (lf 53316237) (lf 58530830) (lf 53316237) (lf 53316237)) (node (lf 65918635) (lf 31181557796) (lf 65918635) (lf 65918635))) (node (node (lf 47001235) (lf 42803267) (lf 47001235) (lf 47001235)) (node (lf 32795871380) (lf 7893826718952472) (lf 32795871380) (lf 32795871380)) (node (lf 16796599297220) (lf 15972895346736) (lf 16796599297220) (lf 16796599297220)) (node (lf 65923827) (lf 31725246526) (lf 65923827) (lf 65923827))) (node (node (lf 79499) (lf 17480959458328) (lf 79499) (lf 79499)) (node (lf 25684694683) (lf 7049403930012712) (lf 25684694683) (lf 25684694683)) (node (lf 128723) (lf 8314800089090056) (lf 128723) (lf 128723)) (node (lf 33355323) (lf 17618535745572) (lf 33355323) (lf 33355323))) (node (node (lf 14107824679) (lf 17068242825280) (lf 14107824679) (lf 14107824679)) (node (lf 34410429616) (lf 7895068232945722) (lf 34410429616) (lf 34410429616)) (node (lf 61196965) (lf 17614502906892) (lf 61196965) (lf 61196965)) (node (lf 203023) (lf 12668021796912) (lf 203023) (lf 203023)))))) (node (node (node (node (node (lf 34315) (lf 213273) (lf 13492657616944) (lf 34315)) (node (lf 7661177353) (lf 14595394670627) (lf 7661177353) (lf 7661177353)) (node (lf 36419) (lf 8951011720338490) (lf 36419) (lf 36419)) (node (lf 64342693) (lf 8174475453420556) (lf 64342693) (lf 64342693))) (node (node (lf 27017945737) (lf 221525) (lf 27017945737) (lf 27017945737)) (node (lf 62750385) (lf 17477333482536) (lf 62750385) (lf 62750385)) (node (lf 62229133) (lf 28358768660) (lf 62229133) (lf 62229133)) (node (lf 55915) (lf 22860551206) (lf 55915) (lf 55915))) (node (node (lf 11415071237) (lf 26212376600) (lf 11415071237) (lf 11415071237)) (node (lf 15986880051) (lf 7049676660438040) (lf 15986880051) (lf 15986880051)) (node (lf 48729) (lf 34418286640) (lf 48729) (lf 48729)) (node (lf 30729813) (lf 31189946436) (lf 30729813) (lf 30729813))) (node (node (lf 49100435) (lf 13425303909406) (lf 49100435) (lf 49100435)) (node (lf 17205419664554) (lf 8738253802859560) (lf 17205419664554) (lf 17205419664554)) (node (lf 17209720673434) (lf 6203875186985992) (lf 17209720673434) (lf 17209720673434)) (node (lf 65918651) (lf 8389845516341284) (lf 65918651) (lf 65918651)))) (node (node (node (lf 5509637) (lf 204071) (lf 8319478650687538) (lf 5509637)) (node (lf 23800924809) (lf 17070130262094) (lf 23800924809) (lf 23800924809)) (node (lf 60131973) (lf 8458843629594688) (lf 60131973) (lf 60131973)) (node (lf 119401) (lf 16236615333900) (lf 119401) (lf 119401))) (node (node (lf 44899979) (lf 197987) (lf 44899979) (lf 44899979)) (node (lf 90673) (lf 17067432538170) (lf 90673) (lf 90673)) (node (lf 7825252091006094) (lf 58564688) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 66970351) (lf 25545964586) (lf 66970351) (lf 66970351))) (node (node (lf 76421) (lf 25807585315) (lf 76421) (lf 76421)) (node (lf 8668436843023510) (lf 8950594840072216) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108183) (lf 31197024316) (lf 108183) (lf 108183)) (node (lf 33353331) (lf 67233908) (lf 33353331) (lf 33353331))) (node (node (lf 15281266963606) (lf 13424769657896) (lf 15281266963606) (lf 15281266963606)) (node (lf 8471211551) (lf 7895890450753576) (lf 8471211551) (lf 8471211551)) (node (lf 24202299619408) (lf 8315624722817032) (lf 24202299619408) (lf 24202299619408)) (node (lf 6885977045520137278) (lf 17616925650982) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 51718789) (lf 198969) (lf 17624178154552) (lf 51718789)) (node (lf 49108619) (lf 17488084270200) (lf 49108619) (lf 49108619)) (node (lf 14112033289) (lf 8741144315871304) (lf 14112033289) (lf 14112033289)) (node (lf 33483510501) (lf 11701385712654) (lf 33483510501) (lf 33483510501))) (node (node (lf 27821153931) (lf 219505) (lf 27821153931) (lf 27821153931)) (node (lf 91699) (lf 16520361074766) (lf 91699) (lf 91699)) (node (lf 30253883025) (lf 16246159497252) (lf 30253883025) (lf 30253883025)) (node (lf 15194169905) (lf 31990012976) (lf 15194169905) (lf 15194169905))) (node (node (lf 41758343) (lf 32263446640) (lf 41758343) (lf 41758343)) (node (lf 48590489) (lf 8948396622106654) (lf 48590489) (lf 48590489)) (node (lf 31765065) (lf 16386966215788) (lf 31765065) (lf 31765065)) (node (lf 16271069753) (lf 8385584908751908) (lf 16271069753) (lf 16271069753))) (node (node (lf 60117669) (lf 13770115551286) (lf 60117669) (lf 60117669)) (node (lf 34275686071) (lf 7472305472045110) (lf 34275686071) (lf 34275686071)) (node (lf 124645) (lf 8389841758244872) (lf 124645) (lf 124645)) (node (lf 34560918209) (lf 8315629286219818) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 52252295) (lf 204101) (lf 34420609084) (lf 52252295)) (node (lf 28598821) (lf 13215383715870) (lf 28598821) (lf 28598821)) (node (lf 8177095005538440) (lf 15972884860936) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 120427) (lf 13488899520532) (lf 120427) (lf 120427))) (node (node (lf 28089588361) (lf 215421) (lf 28089588361) (lf 28089588361)) (node (lf 64320179) (lf 8947708622027800) (lf 64320179) (lf 64320179)) (node (lf 108227) (lf 15349989276714) (lf 108227) (lf 108227)) (node (lf 34557252305) (lf 32797419576) (lf 34557252305) (lf 34557252305))) (node (node (lf 14863981684872) (lf 14182424550424) (lf 14863981684872) (lf 14863981684872)) (node (lf 33468797593) (lf 8950045889560606) (lf 33468797593) (lf 33468797593)) (node (lf 63069) (lf 35682312) (lf 63069) (lf 63069)) (node (lf 9024343486091480) (lf 17616925126692) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 60640903) (lf 15419384053818) (lf 60640903) (lf 60640903)) (node (lf 21998972991544) (lf 8742241411588150) (lf 21998972991544) (lf 21998972991544)) (node (lf 30724709) (lf 6203738284902412) (lf 30724709) (lf 30724709)) (node (lf 205711) (lf 8316591358901290) (lf 205711) (lf 205711))))) (node (node (node (node (lf 71301) (lf 210207) (lf 16378886649904) (lf 71301)) (node (lf 14105727497) (lf 15420049113160) (lf 14105727497) (lf 14105727497)) (node (lf 104131) (lf 8459667458015290) (lf 104131) (lf 104131)) (node (lf 29151847) (lf 12113434140684) (lf 29151847) (lf 29151847))) (node (node (lf 7047339141565572) (lf 210267) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 62740135) (lf 14180677622838) (lf 62740135) (lf 62740135)) (node (lf 31728437388) (lf 58543142) (lf 31728437388) (lf 31728437388)) (node (lf 32274502884) (lf 43546662) (lf 32274502884) (lf 32274502884))) (node (node (lf 18977855382532) (lf 26213949470) (lf 18977855382532) (lf 18977855382532)) (node (lf 5586648824694721558) (lf 8457051554477080) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 42519) (lf 24717850680) (lf 42519) (lf 42519)) (node (lf 65399539) (lf 31729965136) (lf 65399539) (lf 65399539))) (node (node (lf 78996) (lf 13765814292510) (lf 78996) (lf 78996)) (node (lf 8809174868251802) (lf 7471891276133416) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 49759) (lf 8385306272746504) (lf 49759) (lf 49759)) (node (lf 30726717) (lf 17624172911652) (lf 30726717) (lf 30726717)))) (node (node (node (lf 9705989) (lf 199979) (lf 15967641958456) (lf 9705989)) (node (lf 31317117577) (lf 16521179750484) (lf 31317117577) (lf 31317117577)) (node (lf 54366919) (lf 8952249476235328) (lf 54366919) (lf 54366919)) (node (lf 16267907625) (lf 17623898183692) (lf 16267907625) (lf 16267907625))) (node (node (lf 72205) (lf 199017) (lf 72205) (lf 72205)) (node (lf 15183667753) (lf 14594336663616) (lf 15183667753) (lf 15183667753)) (node (lf 107089) (lf 62504558) (lf 107089) (lf 107089)) (node (lf 66969295) (lf 31720003626) (lf 66969295) (lf 66969295))) (node (node (lf 77335) (lf 26881331267) (lf 77335) (lf 77335)) (node (lf 16257413687) (lf 8740313239693336) (lf 16257413687) (lf 16257413687)) (node (lf 126663) (lf 32807643196) (lf 126663) (lf 126663)) (node (lf 31247927) (lf 11429460593700) (lf 31247927) (lf 31247927))) (node (node (lf 18979) (lf 13766486691880) (lf 18979) (lf 18979)) (node (lf 25954186935) (lf 8459665042096168) (lf 25954186935) (lf 25954186935)) (node (lf 30257295568) (lf 8175436989231112) (lf 30257295568) (lf 30257295568)) (node (lf 34291445439) (lf 34403285030) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 3936775) (lf 212283) (lf 16243326221372) (lf 3936775)) (node (lf 12867109) (lf 12802261546008) (lf 12867109) (lf 12867109)) (node (lf 5912387943877872648) (lf 8953899817431112) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481411241) (lf 34396993550) (lf 33481411241) (lf 33481411241))) (node (node (lf 41755279) (lf 211321) (lf 41755279) (lf 41755279)) (node (lf 10774259677545490) (lf 17070922199124) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 54891153) (lf 34418280484) (lf 54891153) (lf 54891153)) (node (lf 12955629020815408) (lf 46692402) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 78361) (lf 34134106238) (lf 78361) (lf 78361)) (node (lf 24878338713) (lf 7260508821941278) (lf 24878338713) (lf 24878338713)) (node (lf 56994505) (lf 34422242926) (lf 56994505) (lf 56994505)) (node (lf 6777679273082794040) (lf 6697147352768548) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 10351222039006754) (lf 15419383005238) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 50163359) (lf 8950049110786102) (lf 50163359) (lf 50163359)) (node (lf 124647) (lf 6483701435210764) (lf 124647) (lf 124647)) (node (lf 34557248193) (lf 6908804147998762) (lf 34557248193) (lf 34557248193)))) (node (node (node (lf 9293627404848132) (lf 216393) (lf 34423760956) (lf 9293627404848132)) (node (lf 16009741) (lf 16513918623774) (lf 16009741) (lf 16009741)) (node (lf 104011) (lf 58529804) (lf 104011) (lf 104011)) (node (lf 62773995) (lf 22860026916) (lf 62773995) (lf 62773995))) (node (node (lf 14317311564940) (lf 211867) (lf 14317311564940) (lf 14317311564940)) (node (lf 48581269) (lf 7048439709847576) (lf 48581269) (lf 48581269)) (node (lf 15725791765) (lf 34418283562) (lf 15725791765) (lf 15725791765)) (node (lf 9023792654438608) (lf 54566972) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 14868143220872) (lf 15413589083672) (lf 14868143220872) (lf 14868143220872)) (node (lf 8471737899) (lf 8458014432464926) (lf 8471737899) (lf 8471737899)) (node (lf 38427) (lf 67178504) (lf 38427) (lf 38427)) (node (lf 9024343482937528) (lf 15964957603876) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 7661178405) (lf 17480968371258) (lf 7661178405) (lf 7661178405)) (node (lf 25954185905) (lf 7472306008916026) (lf 25954185905) (lf 25954185905)) (node (lf 28625477) (lf 8174063136557068) (lf 28625477) (lf 28625477)) (node (lf 220075) (lf 8319477576945706) (lf 220075) (lf 220075))))) (node (node (node (node (lf 75399) (lf 218399) (lf 17617733581872) (lf 75399)) (node (lf 22726658697) (lf 17069324955720) (lf 22726658697) (lf 22726658697)) (node (lf 11406618186253316) (lf 7895069038252096) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 27037223) (lf 12663189958668) (lf 27037223) (lf 27037223))) (node (node (lf 7048439728771716) (lf 207763) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 62750375) (lf 17066895667254) (lf 62750375) (lf 62750375)) (node (lf 10622897679) (lf 58548272) (lf 10622897679) (lf 10622897679)) (node (lf 17074802255) (lf 31718955046) (lf 17074802255) (lf 17074802255))) (node (node (lf 76435) (lf 24465402915) (lf 76435) (lf 76435)) (node (lf 5588619561984085014) (lf 7894513913724952) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6165082517612825622) (lf 16383603694648) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65399509) (lf 31736256616) (lf 65399509) (lf 65399509))) (node (node (lf 81439) (lf 14182426123294) (lf 81439) (lf 81439)) (node (lf 33341) (lf 8738940997632040) (lf 33341) (lf 33341)) (node (lf 115423) (lf 11700580406280) (lf 115423) (lf 115423)) (node (lf 26129804081212) (lf 8315216432485414) (lf 26129804081212) (lf 26129804081212)))) (node (node (node (lf 37032581) (lf 197939) (lf 8316593237949496) (lf 37032581)) (node (lf 6486041818646664) (lf 16522781974624) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 60657287) (lf 7895482428857416) (lf 60657287) (lf 60657287)) (node (lf 6489412817325690920) (lf 37255182) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 74381) (lf 197999) (lf 74381) (lf 74381)) (node (lf 63267497) (lf 17480554708032) (lf 63267497) (lf 63267497)) (node (lf 15192072777) (lf 14522669618212) (lf 15192072777) (lf 15192072777)) (node (lf 15195757137) (lf 23936918576) (lf 15195757137) (lf 15195757137))) (node (node (lf 8138247) (lf 27700043854) (lf 8138247) (lf 8138247)) (node (lf 8739115545) (lf 8742237385056280) (lf 8739115545) (lf 8739115545)) (node (lf 111193) (lf 15968447276606) (lf 111193) (lf 111193)) (node (lf 65400503) (lf 17614509198372) (lf 65400503) (lf 65400503))) (node (node (lf 84643) (lf 14594745608232) (lf 84643) (lf 84643)) (node (lf 50691767) (lf 6768205708162102) (lf 50691767) (lf 50691767)) (node (lf 52837) (lf 13487288907784) (lf 52837) (lf 52837)) (node (lf 9024756338244798) (lf 8319477040074790) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 37556871) (lf 213313) (lf 34411153468) (lf 37556871)) (node (lf 16012837) (lf 14588967954456) (lf 16012837) (lf 16012837)) (node (lf 28104297097) (lf 8952252160589908) (lf 28104297097) (lf 28104297097)) (node (lf 32407655081) (lf 23661142036) (lf 32407655081) (lf 32407655081))) (node (node (lf 41754247) (lf 217465) (lf 41754247) (lf 41754247)) (node (lf 63794867) (lf 17484849675360) (lf 63794867) (lf 63794867)) (node (lf 32405562057) (lf 29974100006) (lf 32405562057) (lf 32405562057)) (node (lf 32409246385) (lf 67200050) (lf 32409246385) (lf 32409246385))) (node (node (lf 9857679021583380) (lf 11566789447704) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 50688665) (lf 6768202486936606) (lf 50688665) (lf 50688665)) (node (lf 65389273) (lf 6483563459385352) (lf 65389273) (lf 65389273)) (node (lf 34559356601) (lf 8385997225615396) (lf 34559356601) (lf 34559356601))) (node (node (lf 48059047) (lf 17480967322678) (lf 48059047) (lf 48059047)) (node (lf 8950050334534814) (lf 8458017653690422) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 120515) (lf 23659044876) (lf 120515) (lf 120515)) (node (lf 17695059853504) (lf 8386547786739754) (lf 17695059853504) (lf 17695059853504)))) (node (node (node (lf 27015844487) (lf 216399) (lf 17624179727422) (lf 27015844487)) (node (lf 46487207) (lf 12804409029672) (lf 46487207) (lf 46487207)) (node (lf 54367883) (lf 16246153205772) (lf 54367883) (lf 54367883)) (node (lf 65920747) (lf 25544391716) (lf 65920747) (lf 65920747))) (node (node (lf 39660179) (lf 219519) (lf 39660179) (lf 39660179)) (node (lf 24742807700) (lf 6767926803721240) (lf 24742807700) (lf 24742807700)) (node (lf 6128982939130169364) (lf 29976721456) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 9023792653377712) (lf 64022588) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 15482395) (lf 17068642594840) (lf 15482395) (lf 15482395)) (node (lf 5660817894048289818) (lf 8742238190362654) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128735) (lf 6485212726839304) (lf 128735) (lf 128735)) (node (lf 63091) (lf 34402760740) (lf 63091) (lf 63091))) (node (node (lf 6587436553) (lf 15419385626688) (lf 6587436553) (lf 6587436553)) (node (lf 25953923248) (lf 8950049647657018) (lf 25953923248) (lf 25953923248)) (node (lf 62247653) (lf 5992769489751052) (lf 62247653) (lf 62247653)) (node (lf 206089) (lf 17624979793962) (lf 206089) (lf 206089))))) (node (node (node (node (lf 99979) (lf 204069) (lf 17624176057392) (lf 99979)) (node (lf 31319216807) (lf 17481641819208) (lf 31319216807) (lf 31319216807)) (node (lf 60134085) (lf 7473268886903872) (lf 60134085) (lf 60134085)) (node (lf 62770855) (lf 8316175015505932) (lf 62770855) (lf 62770855))) (node (node (lf 40704651) (lf 217441) (lf 40704651) (lf 40704651)) (node (lf 16378902432910) (lf 14181214493754) (lf 16378902432910) (lf 16378902432910)) (node (lf 6020685853485732878) (lf 114236) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 63299307) (lf 23666909226) (lf 63299307) (lf 63299307))) (node (node (lf 55915157) (lf 25002275875) (lf 55915157) (lf 55915157)) (node (lf 8668436978558118) (lf 7261744967225368) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 126681) (lf 29980392508) (lf 126681) (lf 126681)) (node (lf 31780467) (lf 32005741676) (lf 31780467) (lf 31780467))) (node (node (lf 10069198377858062) (lf 16518888349726) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17062723131) (lf 7895065817026600) (lf 17062723131) (lf 17062723131)) (node (lf 115297) (lf 17615038731272) (lf 115297) (lf 115297)) (node (lf 13449173917031518) (lf 17615851905062) (lf 13449173917031518) (lf 13449173917031518)))) (node (node (node (lf 39131781) (lf 207155) (lf 17620151607352) (lf 39131781)) (node (lf 8175442375036040) (lf 17484854656096) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 9816541705) (lf 7895894745720904) (lf 9816541705) (lf 9816541705)) (node (lf 32407670473) (lf 67181582) (lf 32407670473) (lf 32407670473))) (node (node (lf 10611334663) (lf 213361) (lf 10611334663) (lf 10611334663)) (node (lf 25950507665) (lf 16519555768392) (lf 25950507665) (lf 25950507665)) (node (lf 63283919) (lf 28362962980) (lf 63283919) (lf 63283919)) (node (lf 15195742769) (lf 26352846896) (lf 15195742769) (lf 15195742769))) (node (node (lf 40185479) (lf 30102569027) (lf 40185479) (lf 40185479)) (node (lf 10985779033828392) (lf 6766965536346142) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 23374361) (lf 16383609986128) (lf 23374361) (lf 23374361)) (node (lf 66973367) (lf 6696735035905060) (lf 66973367) (lf 66973367))) (node (node (lf 84517) (lf 13425310200886) (lf 84517) (lf 84517)) (node (lf 66945727) (lf 8457055581008950) (lf 66945727) (lf 66945727)) (node (lf 58947) (lf 8316586795498504) (lf 58947) (lf 58947)) (node (lf 34560930529) (lf 12117460672554) (lf 34560930529) (lf 34560930529)))) (node (node (node (lf 39657095) (lf 222127) (lf 34414305340) (lf 39657095)) (node (lf 28604971) (lf 17475185998872) (lf 28604971) (lf 28604971)) (node (lf 29180138121) (lf 15346490689544) (lf 29180138121) (lf 29180138121)) (node (lf 8460291869348008) (lf 67184660) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 7258857692533894) (lf 201607) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32664022707) (lf 6414433812757528) (lf 32664022707) (lf 32664022707)) (node (lf 8459670569717904) (lf 16795915839526) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 32408720049) (lf 27965562936) (lf 32408720049) (lf 32408720049))) (node (node (lf 24870465161) (lf 13425302336536) (lf 24870465161) (lf 24870465161)) (node (lf 65368729) (lf 7050089782607902) (lf 65368729) (lf 65368729)) (node (lf 65385113) (lf 8172550771186696) (lf 65385113) (lf 65385113)) (node (lf 34559355577) (lf 6697697108586532) (lf 34559355577) (lf 34559355577))) (node (node (lf 31052354215) (lf 13770116599866) (lf 31052354215) (lf 31052354215)) (node (lf 8740696625) (lf 7895892329801782) (lf 8740696625) (lf 8740696625)) (node (lf 100003) (lf 31175266316) (lf 100003) (lf 100003)) (node (lf 199939) (lf 15965762910250) (lf 199939) (lf 199939)))) (node (node (node (lf 20573393541) (lf 212309) (lf 17623922301032) (lf 20573393541)) (node (lf 50160295) (lf 14591115438120) (lf 50160295) (lf 50160295)) (node (lf 62232205) (lf 15347297571854) (lf 62232205) (lf 62232205)) (node (lf 61707947) (lf 31718430756) (lf 61707947) (lf 61707947))) (node (node (lf 47003283) (lf 26213893662) (lf 47003283) (lf 47003283)) (node (lf 32797444244) (lf 8456776676568088) (lf 32797444244) (lf 32797444244)) (node (lf 14872050501780) (lf 16246162642992) (lf 14872050501780) (lf 14872050501780)) (node (lf 64349875) (lf 31993683006) (lf 64349875) (lf 64349875))) (node (node (lf 95899) (lf 11566791020574) (lf 95899) (lf 95899)) (node (lf 33738815147) (lf 7260510164118568) (lf 33738815147) (lf 33738815147)) (node (lf 108187) (lf 8385168833792008) (lf 108187) (lf 108187)) (node (lf 66975475) (lf 8177090014781476) (lf 66975475) (lf 66975475))) (node (node (lf 14103629321) (lf 17068653080640) (lf 14103629321) (lf 14103629321)) (node (lf 17618139967664) (lf 8458018190561338) (lf 17618139967664) (lf 17618139967664)) (node (lf 64346853) (lf 6204150601765900) (lf 64346853) (lf 64346853)) (node (lf 198933) (lf 8175442357940272) (lf 198933) (lf 198933)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ac63cf1d787ed8bec2f28be4b432a0896e2d063cb2748b0d8acc7861c4871616fa2b132fcc3a32f63c705180458f0c2921e7a1118efc1a601163bb289889d8edc23a0b463b339b8ed58ebceea8ad63a72cea3a58e2ceea8e2a10d8eaca56299a3a71d9a1218c8d0aa42d91de451901e450a3220ce63a38a98262452833a40cd0be40c639f1698e6e1e186418e6c9a62d7508746a90858e5d13a8e4d1aa404638f39a8e622f0638b1c3a2b58e1c232011623b88e83398bae2ea1f3638347291c63cb637f42a90b6477914640791420ce8ad22d2629f1d1a29e8b3623388c91d98decb3a1e4a1218ddcb3a889c79288963732cd87820d38b0a3da636f2cd878284462ff8bf901d8dacf023bf8bc18d9c9d23bf8e058d8cbee32f502f40ba2ea1f4635f1e886418d6cb363c1879a3dd63572728a0127ec83a27e635305b898223889158d3c2728a0634b2c58b1e42a913247087d22d38d8a3cb63472fb8d1d75eddb61f09d798d0c292844633f08182ad8cec9ca27e633745191418ccca7e0ab613384c82ad8cbc2628a0632b2cd87aa8c9cd4e3dc412f2198a6904ac12a006812d894cc8e89463232868b498c7cd563568bc18c6ce1e38a8bc18c5cd4e3d9631316987098c3cef61c98f298c2c5a61c4630734e8d422f063032af82d1899cb2689962ff47791318becb3a1dc82920d362672d29132477901e476a2658a4cabe89356ef2c9a2910d2c28e5bb43070c181860d2626b29f89c289a62f7845a2f31f3a2ef450a2eb45190b58b9cab63298edd89be26e43f627f2cb8aae89f62e33baa1168ada2df44ca2db47791d98b5ce6e0a4a2d3169869219062cf2c98e5a1d18f418b2c2060c762c744ca1158b0c23a0c762bf1fe8ebe1fb62bb08f831d8adcb26396875a3d062b31248bc18abc78a0a4a1218aac3ca19362a72a28b498a8cf428a7d1da8a6d1de42a87cd8a5c74a2caa2932c5a22a89c91c628591ca44d8b498a3ce5a1d1a271089c23608980452d8cb2e2d8628b43c8f298a1d1ca47162832ca873a0bb833989fcf9a2d8627b44291464748f29440d1aa44062772708a7227aa15284562732c98eea88a8f42471a26f47291e189ac9ea0ab900f43f91ca40362670ce8a2a3d062631e58f69897cf063998b363e0876a3da625b09e82d1895cf2a2d290f343c91c5894ce662cd8c7a2f08f0234e8f65893c2820b4624b1698641891d14640b62433a6a23f450914646c623b1f3a237407a23347790a988bc28239f864188aceea3ca622709ea121867cb2e86762232a789fd887c83a27f504319d8a960ad4c47037904246e8fe5310cc463108a69886cf06885ce7e3da40cf0dc8c46033621346c90174519015883cbee32e43870dda20d0d7c35e0e1620f0508499882c1562c3620736f8bee30e843e32e439f0d7908e42591ba45c904240f839e0e68b6e0008385880ce6e87fcab632c8ed9434d12e4345037412903587ec8fe2c361f721888d587cc8fa2c361ef3088c6d86fc14286f61eb219804520cc80a27788313b8ca9e29a40cf03383d13b4ced228f8ee1879ccde34743130c4830e01161e3477919d3eecfba00561df0c38711876c36218285953efcfbe00550673018d1d2f9d06615848372028be6277883523dc8f62c361d73ff906f46e906d406c2b63f8cfe240651972c08919031c0c629a515b0338a69430d0ce45c9195416d05a46e90c1412d1ba4104fc73f190493f6cb823f69159339cce23398b0d419d04246e9065417d1be417507b07a85913f3cfce41e61d30bf8711873d06e46e908d872c80a0198835871cbaa34761c32058092304885186fccea12650070d8839d3f5cfd640161bb46e905986dccea347507341191be41c61b3290864986be15a0c961ab2a78a01432d19a43261a70db80923048395056ccfe0568499868c0820c9619f2a68b5d866c36602983a1865d1de40761932c18915863c6721978676574618b199867a57b61870288c220e86183093832985fd766384975185ec6aa20041530548b0d85dd1a646a90b15a2d68a5a096e231596dd437d18a43761732cb8aaa26c8b5d5bbc192859568b5bb968a31496855bbcc5a31796ed332cdce331ccca2e18cc585bc3f20f69af585acb2e2ab8f922d861670bc8349850cb32850616333b8d6133ccf0e3c28bc1236c30601148cf2368a3a2334cef33c8cee2c3615f2ae82d5856c2f60be8045855caba0b6615344d8c7747290fd31ccc762db8c7143cd1ca44d447b0db837211e4f5f2cd8a6a3d78b0d3f7cfde43c614f1e487aa601614b1e497f9288ca2a2888f41851cb3221788e225d894d850c85e255613f3c18f6d2d6cb2e2658b5984ec8e2244613714a871584cd01e477900984bcf421c3d02e45191ed0b7ccfe2c342cb0b78a420b2470b1c38b0a1c2612b0a183020d661272fc8cb5848c30a0d3611f2a5866a3a6611b1d0a10d2b1cd7635ba0c1283c9c22838ac627a61172c78a722c48b49844c2f20d3610f09c8339051c13e0518b0d) (ReplayFast.packedGroup 6 0xda85a1166c36a16645970da8595167c36a16745930da85910e8c3620e843ab0d883a9122c366122482f202882d27bc9c227b493b2c8893927ac9c227a49e327089e12d3cb1e2d34f432c98f410d1cb2a0d143372ca83350d0cb2a0d04f472c98f453cfcb263cf4f4f2c98f4d251cb2225149432c8894124dcb2224d493f2c8893d447d1464474fcb4518fc93f0d19a3f0512346f91213efd1be3ef50c746f90c540ed1be40e4a2f46a8a2d453d1aa46951174729115446d1de446509b4779099429d0a645d512f42991693fbd12e3fb509745c9095400d1724004b8346e8b813eed1ba3ee512b46e916d2e0d14e2e051274558b81448d1522e04ae74498ae5447d12a2b9511b4478ae5445d1222b94a2f4458a2d3f2d11a28b40173f280153f0cfc2005658b390a47f3be82ee91f658730883a70d883a52d0cb1e2d0658309c833b2ca83392d1cb1e2d149fb2a789f995fc2f295ec27a0d34f4b2c98f49847ce4a847611b2caa1198e6cb2e8e664c72afa4c58a4c6a68a46223272a22120dc06620d62031a8a2010d2cb3a0d261672cea16584fcb3684f48532058851381c9d2381420327582010e5c36e0e543d30dc83d12d9cb2e2d94b5f2cb8b5d282c9ca28249ff27289fd281c9ca281494f2cc894d2dacb2e2da48732068871126c37612649532cc8951252cb3225249572cc8955256cb322564f772cd8f753d9cb363d94f6f2cd8f6d170c37a17043572ce8355848cb3a848434f2ce834d3dacb363da4f732cd8f71460caaa460646f1e2a46d8d9ce728d961bf0dda1bd056c3760564b5b2aa8b5984acb3a84a6577011822609d82cd95cc07a245656f01e811995acab63298ed9959c16e0c865633c08efe350a2528c68ed1957c2921e7835b2ce83598c9cb361cca3258f0cb3a8f061132cea111280caa22728256280655b2188a69955c206954c16e0c6654f0cd8ade24e4a0338b8a01952ca8a845901a45265473298ecd0c1c3060116543067830a1e483532ce835194fe3f63a663432cd87a68d0653b01b811994dcbf238da5332e78cb994bc31e0c8825208ca52b0588045949c3fe79750132cd8e66404652342790210c1cb3a0c151832cb89962d750db46090d9947d10a474651b3998f7a450639f1af82828e762a739986be898ced63b78e1e89451432cd90133c1a261064cb1e8a9914244e914646a91b2404a4b1061c186064804592cca9619e80da317a4b1945c27a8f64b4b2c78b49940ca8694065134718f29923c262923650f2a5867a0368c5e942c2b68848ea1941c97a24465039128f2993fcb2a098833993ec96222764f785d87c993ce2321f564ef081a355878c2060b450e787890e593ad0aa1f464e73158e423a864e346a90d9937e3960a964db2a482b5935d01246a90b21f364b392c82b5907cb263bea41d934cea246791db4778b264768f418c5cb368c550774669075933e23e3a864cb3be8b261d48e5a3d062678998a1a285a12d931ce6e1a98edd930c6be3b463df2cba3dd92fca863be875689964bb199a4b73928ea1885cb3a1e9a215279c9c2279641b2caa41992cca2a3a8489f215889d460d1aa46064af0db85f192ace663b55b1f17c9b1e17d4fd3005912e3f4648b1e3a4898e8cb2a8e864a709882ad843cb2a1d6a10d90bcb3690b64a31089b05927c9c208189e96c7c08a0e54d9f3a88d2636791ad442d1464425aff6e39afe0f99b1d0aed1de43942a70ae8a1a0a962272cba22527ec9ca27e621f272a21d926d14a462d0ba1f64d9f36791874629185925ca422998ed5922c5a6922649342a87d5923cef6390a47d88ecb2a88e648b1a3a22d912ce9a471e44a47164871ce82621f3a2368a064838a190ad918cf06918647f1d5a12f2c9a12d91ee40e3a662a32c9a2a191dc51e18e6473096a38591bcb3a0a4830a0d6621b39f8b36886646b2388b0d886c78e8868f069178f75919cc5222564630bfa309917cd4e3ed645b05c83258f8cb1e2c58eea8f864573e386861fd50ff2c690fd914cd2677a644f1d78b2e3e3a219912d1ca4686447169870a18fc4ee18ec63a299863d43fceea39089c229e8e1243f64433e287f58eee3ba3a4612f84b833990fc23e0a0a43b2a982d190dc9c238489e98abcb3a8ab64331c987cd90bc78e886642b2aca3b5909c206908c2fe0c763b70a0868e8ed641f390873e8a8641b0cea2361f5641788c87d1904c5a61a385f543fc9ea43f910a472914646891e24748e923cf8d6a3c8640f31d91a1902c16e07840ff03f80e60116407390a271895cb1e2a18b1689561ab272a1a9427d1ca42750834779081900d1a23a663ff355a3f18fec77e78163f78b6919d444d1de4448a2d8fcce7239e8bc1407c742407a34d8fbcae28ad629b272823e2a98a0142fce0a3a6501f40787268a650bb42f90b98bad1421c9a2e98fad1ea43bd18a43b638b2ca875a8e263e71ab82c98f8cf428b78b498f7c9ba2d963db2ce879a84863d72a38c523a863d32cba3c18acccf2)) (q (ReplayFast.packedGroup 6 0x3c08f753a7ce9ea0ba82a7df84de6ff682f12784ca1319c05a0ac4ae12c9c1d3a7ce9e7a69bce12e9e713a7ce9e6f284d279e681f12784ce1319fc1443c4ae12da0193a7c4a61289bd527bca86a07488327089ee43e910e31d91123f891a20ac88823a7679786581d605d83453d3c26284ca4fd283c8563d349ef2708a0e27ba82a0ac900a3f8911246da795a0ac87e22391124678e9da09cace2d268238b78b45a07ca7a2a5965562acb1227a565f5978a8a62a681b12b84c67e567d39f48b45a05ce423929531a04cb129a1680f09982ada02ce429fb68076a68f1e6a96803947a22994fceea94f8f419ffe23e2d167fb2a5914e8e48ea228a82ad9fdc98a2d967f32b48ace84b67ef29ea7eb3848b1a9a167e72688b659f8e11e8fda4c99f7ce4a94fa4c99f6c74209c91a61f367d70bfa741210c842094a2218b9c69a39ba2e59f4d1da44c67cf3848e999f2cab632988c5958ce663daa5623dc67c78a190219f0e2863ca67bf06e89599eec75e9ee506733a90659eece6e1a6a7521698eda18e85f617c808a2fe84320e567b739fa7999eccd4e3db67af98991319eac97e25467a702da5399e8c81e2c3679f3038e359e6cd4e3dc679721e8e9d9e4cf8a1daa78f353a13d9e2e48e88fa1159e1c9e29e0c822245677f3e5869a15da7298b9cf968b947f31ac87f19decb122d1677735289499dce2fe845676f3278ed19d9c69a9d9676b1df8d5e3dc676739b8f8292a87769d8cede3da8f7238a8c328da675f3da8f7292a8ede3c08efe30c8bf22f0675b8da8f659d5e1161d382ee44ca19696067532908a3e1d7a2499cece129ce674f4229086891a3ef479a3ed9d2c2ee1d58efa89967473908e99328cc8a3288bc192acf8292a512744990d220b673f007a73d9d0cf061c4673f059a1ad9ceceea3908f223a48d6a3cf673732c8edd9ccc4921c5672f15987f19a0c2ee9a0672b1db87f19c9ccaa3b4487321c8a69999c272999640f9038e919c8cef6446671f3f291b19c6c2728eba7173968a2e47967133dfa4a99c3d03246d670b856804605983199c1e3362d267031ad82c99bfc27e04866fb3c18f759bdc95e29788d5217c85e25266f303ca6ef09f82cd9bad14e93888959b3c9aa9b366e729982d19b8c17201166df2c189199b6cc0a21465db97689e99b5c16e8d488e29b4c852300891906bc35a069c1a606b80459b3c16e24666cb3a39dc59b1cc5e92e638725f88e28e166c3856831d84ec97e84e66bf3de8e663b751cb39991c99aec3b203466b704282c99acce663d945bf16f8e059abce5a97066ab3278bc18eee4e2453a3b99a9c8e225666a329982d99a7d0ee44f669708ea6959a6c74e0bba58195dc27e95d66971af82c99a4c0b611c668f457912a34c668b1e9834d9a1e47a27a66831d5a4fd99fe51e3c8667b299834d99dc9ae2aa8b5d403d00e27a66730a4a16599be4e2226666b179831d42fd0be8d566670bba5a5993ceea390a64d998c7aa997cf063da665b479826628b412f02f812d927ce0a92766573ba8f3d994ca2a3a6664f3498f3d992ca5e3b766471a2a54d990c07a01b892198fc086214663b1e7a54d98dce7616b8e0598ccada3cf662f2b88f4198ac48e1c56627865a2da8fbe3ee84365e33908eea28b8fca47991ce46ca5e1988ceea987ce423cf62b78ada3f6847661b0c28359985c07204766133c18b0d983cbf284985ab2e78e350a2c28a16a65fb059a5f9982d02643a91bd981ce423d064ef382a4ed92dc66a92d6603217894d97fc16601165fb23a891597dc26619a82b597cce428f865ef319912245863bb3848c528ee65eb2ff8d1d979c8e62c3659f865a59d477c29647765e33cf8e923c88d223138d063794b6b2ab8f922da418f160816e07880ea040818d8e1cd5225461532c48e12845a152278418f238816e8d4a15a24681de0c68d1a063a38621465df8b78b49976cc7644d8b49975e3ea3d1511f44791ed3f7c9363648fde46365d30958e35973c16a0ca65cb0a18045971ce42970ceea3d065bf05d856a07565bb2a28b5196dca4285963232ad8cb28c888d13d3ca2e4798f4d16ac5aa08065b390389e196bc8e2252640305d8856250626b29f8e122c689ea89a8c7628aa40196acaae2d765a73be874e84b65a33928a7e2708e122c6a11e46791a24448c7621f89e1967c1760cd659b2c48e122d1a15227a65970a18201964cfd2449658f2209111403d00e0aa654f0eb8649225c8963a465030eb847d3eecfba3ff64bf33d8499923ce12847489728988958dfc5a618e63232978ed98a9c19e91b62773418919898c3ae18e625339b8ed93efc04e08280de3ef8fe9862c07201e89fd861c0ba29a616f2ff8c023b38a5e23151df0a28045472cf7a89851bf2c8a54d46ecabe8a951ab2c5a501469cb1e8df519b2c7a32145dc2ee92351730bba4bd45bcf7a894516b2c4a275455c67286251530fba16d41ec36a41e51470ffa1850cfcb2a0cf439b0d883992d4cb1e2d445a3) (ReplayFast.packedGroup 6 0x69c8aeaa7ea9c369a99de12b999d673caf20c74aeb295967a1ec84fe294850e312a99a0de99ce59e8b361ec84f22ba8aee1438d022cb9a9a3eaa9fe8c688162445a9b69a99de12f9a99673c7b26735a73a8187b202083961758c06673ea0267e567b64f967aa705987303839559ed93e59e83d6a81aa2ea8e9a7286f99ce12b9986a8fc082a426a3b12f84e26739986a8dc14212680822e28395a8bc7b22cd8b2ea688692a74567b1ec8a56296aa2e68fa9a259eaa33a8aa54da8bea2ea70e9c26506a2f1ecaa2a6506a1f13584a2a876a2ba68868a59e5a7769da99a68369e71eca9e5a89cbfaa88c0820e56a1f69ca1be6736a1b37d859da85c2ee93f6a132fe845ea83699f2958b362cb8a36a676a0f01d8395a82c4f21c6699b2958b362968b3aa666a072bc8321a80ca562cd8b2e28d8faa3eb8dd23b669ff2cd8b2e3768fada7ecb362cb8dc63eb69f736f8589a7cc92a55669ef646991e0f79935a7acc3a36ea20da79cb2e2cda9d10f3cba20f38045a78cc3a0f469df02d80ae14f69af539873a55469a32cd8b3aa6ba9de5ab96cfa6896cda77e9ae2cd8b3a5a5979ea76c7565db69d702d83d1a74cfaa659650b098a509a73c7e6659696f1718711a01ca56296a96d8c2caf22bba30967ee80669a59a766999fa65a840a66c59fb0fc83da66259a765e99fa0f999a5a72d04aa616667396a665a71d036a6169c31ed9935a6fcd2665769bb3499a9da6dca8260a69b32c5a749a6bcb3aa6b96931d287461cf9691a6bcb362cea9ae5e0873a5aa69af2cd8b3a1cd87425ae69ab64f992e1f0993559fcb129d2567b2cd8b3a59e8b362cea9aa59f87565cc69ab2cd8b3a1ce873e5a356af1d687525ab69a7028a975a68c74e5fb699f3b68fa9a66c7ae13f8645165c6e61818595a65c0a20e969932cd8b2e3eb695b2cc8b3a04ea959a63d04a401695b070a959a62cc1e31a6987029a975a60c0b6011567b5c5967aa5fc74a5c9697b02983a1a5dcc260e869730298c220e8696f1a18649a5acaf20c969673b78ed631ea3199deca729de69630e88c6aa57d12e415695b02b81bda55cab22d846232af8edd187c62228a861da54cab62af8125a53c5f227d85eda52c77aa1569472aca399a50c8562588939a4fcab20b4693b06ea46da4dc5721fb48b722d8bf601e8851a4ccbee2ff8ecd07cca822588b45052c1f20528045a4bca822d4669f25a8d26a4b8f3e2858a262d1a69e24d692f47a91ee43ba33624d8a122d1692b08fa551a3cdc1e7a684e68064c9f3278ed9361de3e7638d8678c68bf390a8bd7d1c23e27f5af77d19ec679883f66bd5f477d183de1039b157d1db5e0f89f456c3db0e10283f21079ae16c3e8f210583e66c36927a49a92a80968f3a3c9ae9a4adeb61379c29709deb21379c25a49e9267bb84ca715692713184d26fa5f8b7e29fbe7b7849e8055f8b7e284a21319e857e2dea612b9f89a41e9067a49c161379fc9a41dc4612e84ae6fa5c47a419eed6f6dbda7b684b27115bdb12e84ae6f65c0b7ee9c0a1379e81a48c5fe07d85c1a3ee922a3e9c0612d9bd5a3ec4c2a3e69237139ee212c9fc1a47e91e12e84de7a2691f70484ae6f8672f1aaa72da46e0ce7f884ae7c469170f983f27a6691351e8c52508690f7e09e9e12ba009a42cc060e5690771584b27f26903314a0cda3fdbaa12b9ba1a3ec4e679e68f71b99d699ffe7fe3a868f30ff9e55933ca86315a4ce2d268ef2a68b61a3acaca2d168e728fa32906ccf6e3dc8e7a8da41ab06c81aa01168e30dc836e11d68df0228a09a36c08a02489fd9fcc2723928a861d6a7f29ebe7ae2d268d70bf83253eec04e93f83422b582ea0b9809e28b821e2038fb984cd14e8e4a131a34c3620da8629a33c16e0ca68cb3208d4637b68c7400821da30ca960ab64ef0bf832184cca9684ca11d8efcada24d613393b82ad094e866a26a1120bc8352094828e8ef50bf3928a969a682ee409a132453820642f68bf3a6a3f63cf48ef23b8045a2ec9562548a622c18359887ca9e88768b73e287821fe68b301f808627f68af094a5cda2ac0ea06581d5a29c2f20c84187a19818594be15a94b418706188dba1983560d4828e23668a38fc8f71a27c18a0658045a26e112a1982f2290828e0d4831a27f813a0218045a25c2fa0bd810203a8045a24cef63ca640b267a4098ffcf6a8ff8f6da23ca8a2d2688b25aa7d1a21cb0224468830c28351a1fca4229888d19dce772960687b29088c9a1dce42a046873396a3e1976e5221ba65972c4a5d994ac16a94a43030c0a595a1bc7660d4686b3a691c63cc68670a1a111a18c2f20c7685f8908b49a16cc6a0378fee45963ab3c1a3aa3da487b21e89e1972c28e97268570678351a14ca7a2a39641a13c7621fe684b3e38b6228f8a428dc671f9c78ea191ece1291e68472698b65a10c1ba0d4683f03588c991ee47a27865a7396a5a5a0ec77e3dc68371d3a13309ca13296068332c68e1289e89e9a0bce4a9fb682b126852a))) (q (q (ReplayFast.packedGroup 6 0x2068abe3998a696a7dd7a1ed87ba75c5a9b0bca8556a2c2f2a525a872a28a7e5165a7708ea8cd69cca663b659af2eb8b9266b8d1e69ac816207816e26a8915697ca72a0c5a4f2a8a33968fc2fe1daa74168dc6ae1fb5a3308ea29167ec816207a50567cc75697159ef2a6a339677c81620789a624449b3205881a2e88b922aa89b223188ca0448cb9676ce12841596b65a9afe0ff841679a59d31b28e663e08621673c81664c59cb2698915671cf122c359c329d8a8e51859bb38498b966cc6ca2afa4a966bc816207816e247599f08e8329664c99e245598b3148da1661c0262e49983113839565ecb0a0c75973392866a220596b6e39f720f89f0d659e91251d591f26d810d454db0e647915279884066c55963a1fa155657c96a6f69c09656c2ee654c756653cf42652ca2a0ce59430dfa8fa138a91d1bec6fa2c359372cd89ce20698df39f98dd64ccaa67d1410f205881a0438aba2325927207881a9dd591f6c39b4a7a983e27ce591b205881a9f2590b1149b1d63fc452a8958fb2af89ce2068e6e637c28229a58d71b2a301436c676a3043bf18e83ba0ef831233c8711368c96622790da36858bf3dea6b162ecb1a99f89e9619cd223138de127dc9f62144c87321a6a93cccaae3df8e669d8a7113c9cf262b38f31618cd1236658532a1a59942fc74e19a90bd610cace2b8a3a15fbc852244578b5e297ee67284c665c57ef12899815e2d9ee65e84ae67156ff1d8a1bd5b2c436451452710d852645156c73518d3e2f0569f0eb8645149d69e0f5843664b993e5bf84a21359926656a1be24386d65b1993667385d217a99325b2996214585261488df6647995e63ea1da41ca9855b1d94a2ba8a361a286ba17785e264289fe65889de5b156cb2bc8aee1c48a562968642a6899f2a879a3d5a7c4365a78396301992e64f84d6656569f5a785de2bca1a15b1cb362cb8b3a615984a5b1978e9fc98515a7d6ca5a783955bfd92e64f84d263756cb3018c0e2fea99e67e569f020808aa5a443710d978a13c992664f84ba5bf44375e284f2159856e69c843615b85665e2850e2cd8b2e11498623ec9a9e2cb8b36159856e10d84526188fb2610978a13c96ca5a7854e2ba8b322bc8aee5fb9a8a3a39aa6175871a69d58632958a36a648edd610c436159856ea649a355fbd86234998415e2d69e65056cb5a79942a7396c95bfd92612f84ae66756cb5a796ca13c99415b2d6ca65a99255b2caea6628b362cc98462cb985e15e81d2619896a653569f2ba969e5b28b362cc98462cb985e2bc998a15e986625a994e07483215b2d69e66187322ba8b322bc8aee2ce96fe141850213b871663f99da5fb96ca1d599de5b08dda24a99d15bfd69e1cc8aea2bc8aee2ce96fe5e2a9a25a5871266b99c15e2c7322958a5a19299ae19356ff5a787322ba8a562cb8a5a28d87565bfa30a192864e5f88652a8a86921a385c617285ce5fa960a8d58e4209897de2c4a54a93380d662f97e55bfc75a1cc8af22bba9a21c584fa5bf979615e95155bfc75a2cca9be5e2569f661873215c96fe62e991aa01969e1d5875a544569f1cc991aa0185761598b322ce992613e9a4e59d969e5a9995234987ea66e98d668c59532cc8b3a5a7a9ba5a958bb5bf998662e991b13b992562ec5721cc8b36a0198ba554874e54c58bb2cd8b3a53956ff5bf8af22bb87321c584ee8c285722cd996654c87ea67056ff2bc8aee1cc871613b84fa8c2857615985722cc9a5e1d699b265799925bf993664783f60f783fa62e991aa849951664cd2654a58d70fd83de0fe98d6664aa126a15a5f2cc8b3a6979a4e5a75a5f2ce9a4ea6f96a5693d9b2670d936184991d66cc7ea65959872bc8aee1cc84861c5993e66184ae12f84ba667d91a637aa3e656598b2cd956d5b2cb322ce87565b08d265b257ef2cc8b365fb97da54d857aa6f97e5661c7322958a5a0f58566a8ca9a165ad8de12e993d636c5d21c458c302099853b0d93e65684e26464aeb3b09966a6a8aea1ec98c2a8085da67358cf0de83761c6514764b993e131991940dc3624514a532948a5a9ae44370f584661188436112991e64698ba65483620148bd645190360d758c32bc8aee6304ec32ba8ec22bc8aee0c785ca630ea0a1c458bf62f8dd2670999e0f898d962fd8c265a998a0ff98bd630d9b263083e663359b30f8841666c5a0f072a7a5669c0b60464ec33b08aea66999af17299cd669caf22bb87121458719632da0e66784c669a4ec3a7998ca6a6a9e66328af23b099a6177831d632e99a3b08ebe1ec8b362cb8fae35998c9641d1a61f558cb3a2aa061cb99ae6939a5e0d88c222f38c66457904a0e8914602998caa569905a66c72e69a5a9b6709a0e0f683ee0fc999e636aa126a2567b0dd849a2eb80452bacb3a2cd87b259e87ae2ba86922cba9d1660c49e6604aeb1ec8aeaa6a856ea64996569ce992a704aeba6a87b259e84f22ba9a726a68dd2a645a73a818aea1ec816ea7d4aeb1ec967aa6684f2) (ReplayFast.packedGroup 6 0x2a6a355681da5a68184d66a469e7a7987d987ac81a87a6b9b169ab99ae8ce1253f6b9f035900dae6c68a17d6b972938a460346b931a283aea6e6b8f390a9cdae2cc022fb88c5ae1c676a709549ae0de1a76f868a3316b7f39f87a23dd6b7b39f87a29e662133a9a21241053c719da9c23eeaae238493c5ab8c6762a58e421d2aae1addc676a70955248f8fb9adccf869e667f73e1a7f5adbc26254da58a55b6b6b32b8de5ad9ce7e1e88f71ad8c49e7bb6b5f08199b9ad6e8ee86789ba3e96b573e1a3dd02ac0aa0b982ea005c0164008211ad4ce4a1978e99ad3d5fa197901e5866b4b2fb8cb589ec2060959656a9c8e1289e6b47197827288e507319d914e8e49086918a11e4369042189862e37d81ea41c6b2f013ab2dac8c73aac85073167907240d6b43095ab31acfc5521f66b3b17f8bfe6d26b373848f29ac9c7ce88ea38342b8ae28e066030988206095a8c2402a196a85a26a604585fac9a5c6617419b066886a29aa6022b06b3338ca355ac7c206095a26aac7645f3daa45e3dd6b2f3f490513eec6760988a962ca8e421d28eea3d0a9be47991ee467900a8918e9a41082ae3848fb9acac86e31269bf865a2daa6f4987261a141ac9c73a1d5985dac8c7425de49933528991ac7d84a1ce9811ac6d62e1ce9619ac5c0ea07848674778865ac4c676a706b0f31083d1ac2cb922e88cb9ac1df0a82083de7db6b032e88bb63a1a991671cbb62eb881e6716aff2e48ba232d6afb2e58ba632e44732e58ba60dc836e32d84719a1ca7a9a16af711398c1abcc2821926aef933a1592b9ca2e2b96aeb3908efa1d5a4d1ab9cb8a2e68cb9ab8ce9a467a1968b6a62e93f6adf2308cc5a48e92217c6adb2e28b8e3c46ad77b39fb212ba0693b8c3162c342b32a582620ac48672198ee1ab4ccea1266a47847a70f9c3a6991dacf8e1daaa462d86ab3aac867a19a97015cecc565ce6acf20087ee1da8fa1ab2c8021fb87763e86ac729ea435aaec6aaaae6ac30bf8f061c56abf21988d1aaec5661fb6ab71d7a4468f36ab3578866657d6aaf28f8a421906aab37e8f11aa9c86603e88d1aa8c0ae0466a9baa69dc55c4ce4a3909711aa7cb8a2ea8e35a94ce4aa946a9b72e82a26b66a972e28499aa4cb8a6d26a8f1319f19aa2ce7e3dc6a872cd815a0508b0e3c08499aa0c66a19e9705a9fc72a58667232caa721a9eca7a2a3987da9dc8662356a7327ba43659558af89a98ad264c99225463ef409a3eda9bdfca7e584c67a46a6b1dfa0a5a99c86a2566a631daa13d9a4e6921206a5f2188c49702dc0a9e661b328fa1b19a4e692047428b0bd8289a96c77e9e66a571db87ed910c77691067b71dd8f8a9ed6a5339097d1a93c256a1865f70bca1120d4813a97d6a4b3baa7d1a91ca3e9976a432aea3b58f9c23a8f96a3b2ae806e1fb864a072843aa8cc0b6048685f390a85da8bc686a816a2b1da82fe3c1871608e86ae9b987ee13ea6f9a87c36e17b6a0b382a299a81c76ea4d6a0303b88d5a7fe4a68e5a88da7ed1c63a569f715687d55e0c26291f56bb3148c5653d56ab1d0873a5e056935a496aa5ae69e79208f25a74c55e52569cf1d2a23a2b8a2a1a70c72292151db390874a1f5a41a42a8ae247669bf9818ae293f69bb1e1a37d6c3ca9a6c369ab2a586763a8650b2a5a509a68ce92a67d1c63c8699b3208c968da67f335387a21515c9b7aa910e7e35c9308ea7f1722dc9a72284ae724699320689ce29a65b329ea5b1a5ac50613f8f7595dca4295d695b13c84ee192693f16c820309d82019b9ca3e9b969132c28319803c37a0dc8645732e00e80889de73268ab21980d15aac73a5aa687702b806e04868571e59142917a6f9a14c2f60de85c22eda159367ce423674e973a58a163a96713392865e9c465b396c8ea59c8c2ee9c859bb29e99b91a7c7a239f82821a7a54da0cc6b69ad530b17f85ee37f85c14c1d3064c28045a0ac27e03d82cda01c2fe8b067f3045a7019f2c23a1ad82d189cce421d2a2719e9c2fe9d8c2560c76603261a6019d4c72215687c99c4e2ca9fb66bb382a67d947e51e278668b263a68a9aaca3a2d7668b0688d5e255667f2a682568d5659b96695521d1951197dc28e07b8045966c7361cf9531941cc5631495dd5aac7361cf96a9933c56aa2a64b72a1a87592ac14ea0a616f2fba16d46ecf7a46e43cf0dc83cd5abc7465ab63ab1e6a3a9443c49e443565f27b965d854ca7285464632a5a4b5912ca9697d5aff2cd9afd27dcc0a27d630b3baa2cd683c43a68363072a5a851876c6869d461a31e3a4617dccaae9c45f470a4a68943fcb2643f5f3b09ea3a57c3ca9a27f5ea73be873e9815e6b16da365798c6960a0a93d75ecd268ef8f45656ceea1d2a265428c6ea428909e89191e265648ef255895221a88ed0efc5a60e3838a0ef5c0b39e8e728daa3063db4ee32728ee16f6c9622158935287e1962ca8ef68a082ee28791196e3ce42912a2296d2c5fe17b8dfe38d5b172059b0f09589fd6bfc9ce)) (q (ReplayFast.packedGroup 6 0xacf52db19d8a96afd913a8e492da92952df2878676a70817a1ec982204dab1e9804a1f05e8e8a39187b276f45933888e05005d2f605e85920058a862c5abf63ee91365888a1e31d92dd005c01659a52dfab192db08181353eeca86afd914a42e91368a191324268b160bb873a1c98fb9287d61609bc25604dd97aafc40171ec961a4b792daac682ee4f189ee5958b1a384a30e47091d28658a1e442a2820cfaa72278826a09b813601980154f1c256afc8b0a95494b1077c9aa07741e707981ea976459318092f605e86d6169a18a90b9dae59a8a862c5abf644d8c764f1a152ab18066164618b05e87b23a29dbf3ea981b3c1abf1605c55a1f4580b2388982246569f081a7f94f1e7a659852f73a287b205e8fb6391c72e77c417b391817a2ac829e4bd80aa90a93c6a5195114f1ce122c6a30eaec91c24748652865910a8a0a1e2ab152f705ea42aa5193c69aa92f654853c705e8e46a5195424bdc17a4bccab22d7824a48fe18a7c34fbb3bd86ee1f48ea712a8f2d391e80605e4e3f2688b5d02ace122c68a7a2708b2a392865e1d08272ad4a47a9fb919e20280668659082444a11a0d0a8d202a459307a85928758211225c552156950520ac68e893417b1ec8e8a05e8f3620a889645d93c63eeab5a48f489705e88962c68e12aef489720a817a3ba874a3908f361ec8e8aa4a8896585a35e26882ee1c9a41e91f90a22d7865219c825e1638a3e5a795e120ac17aaeb91e68e4882a19d8262909a8c120ac17a3cd87b23a2882aa4aabfe52b48973a287b23cda92a3e9a84652b482baeb91e231d8b1a209e426ab1417b460817a268a7e68678f868c1889620a8676098a9c260693da4f79806384a26a20982065c9ab76342c16e160a552a2581e120ae3064bd92f2598964e5888b1a38482ee1cea30e47091d28658a1e442a2820cf8136ab189e209a826e20a8015225c17a268a19e9f98f86aff94be19dabea568482719d80da317a21105ec7b23a2817aa4a8fa6a118826add94bd209d4be19d9dd25688e12a369e4d05ed182b0ca3069c4980a6058676a70ab865508e122c68262460817a96c953905ec67689a820a0838e122c689c2a7082622ca895e25e9dbe31488963a9923e491953e20991a246c914e215a2863f2a60a3918e3e05f817a9648ef23428f2176fd18254e58179c4980ab0c94ae460a3062c68e1252d9182527a30e47091ce529a1964538c52aea580b9c49182b0ca3062699dbe19da9c2602981689aa50b081a8cd605c67660597765fd816e3928742314a3d694291b603590ba078854e1f5580b19da9c209889a64608e8a6028b1a384a26a081a68a96c816e955a552af38b06983668b3848e8a5ff816e955a5523178b065c8a60f245891a1a28c02773aa9e347580b26991823a298165fd8c52ae089669a2980976fc9a69c49182b0ca306b0d9dbe8d78e1205ba78658395ea314865e955635f57da6aa5855dbfb0c91828c1a712269ac363a29dbe384816e9e1960e3149e26259a68a5845dbf460a306269ac368e6961605b82ee1ce87263bd9dbe1948672578a35e0cf817615a81dd8d7ca4228f902242786ea163a35d76fd1822699dbe9a2a60db0dd61e596816e384a7859c4ec329c4ac3609886760bf855a0c78206a30a39242c872e1f665b319d8e8a314a5b23a991b240590422229e25b0dc676aff959aafae42689a67133c1abfe9c4ac3ab0d9182afa872e7776c3b2ba82fe0c888f22c3872e64e6713596a1a20bfa71257f6c37357a5ad983d642259965176fce8aae09dbe1a2a505789de269839e19b0ce19e6c38256862c9060ca4097212a18a02568db0bfa66940bc2069fb4097a3680950ced02e0ce65db976a281b0be31eadf6c2b0eb8e7e1e88649b09e31e9be6bfb44cabfa84b6c232a1abf5b07cb1aab16c1b20e9931a4ae19ea3b89a23e967872c689c28c391c2474a72244288de9e1655705b8e122c68e9696c91a22088c76245aac62c1a5559bbe92a2a9823e64c82fa0bd884a01180fe9bb6c172918b0d93de4f63a5486720ea21e97e8865b04cb1a8c36c0f19da4859aac65e40765af25ea6aa96b61e3097a1e18bbe2eeafd69e725e8b5d211c84667b666f1cb8d12156a9e591ce66e44e4867210886691c6c0b2f08d16b01c8e61248d01b00c742ad4a1761f36bff0bfa565afecad22d2624338e8e7e5de8a86890abf72c58b49afccd4eadf518b46291b5afbcf869f96beb529896652a6653286a651af9c55a6186be3299a855af7c55e1f66bdb392874241c6bd71cea431af4ca86197a7d95cecc525ce69db1d6a9d9af3d71a31597fdaf2c79609c8e4a189858e9f56bc71e183ae15b8545904c23a904655b3a0a5591e3ce7e1e3a6f9225ca8e225686b392a869af0dea69d4e2329d46bbf1cba271aeec2821a382d5441ce7e1e8ab71225c9e24418c7643791a22256bb73158e95aecc7261cea30e92087cdaebc74a9716bab3a48a2a8a067c79f1a699ae9cc52918678f3e187969e35a5b) (ReplayFast.packedGroup 6 0x4d97e25e4984a3bd816e2c68e121ca8f2a47091d28b6910a617ac1e0819dbd04de18a19a80162c5a88e44d8c7604d978e05bac1e081832904dcb16a23913a8e491368a18c7644ca1968628a9619e80160668e12b0782060a8813628d8d0a5f5896e8ee419b2a582622b097de5ca816e08182ee0aa8336035a5bd03bebfe0ac80ee04bd61a05b8ef60caaa7e46440ef005819a0ac945686289ee2c5961205ba5660ca8b0608180ee3849852a04ac1e2578e4a440891a57a91ce3418ef63c840ef95982f60be8b062bc8afe0b8816e8608b1658592d64b495f6856a4ce4b4816e3a295e22649642267a1ea03b891a235a40a076858604b8c3688349931d38272317947eaba919e46c9662865a3360d181f22d081765948992596561300582b2a8b9457582962e3bda18a58a872a9429a5d4f6c2560ca53b31a1aac90acebfe2a5819a0059656584a18a4eca8ce081822e09398123bd816e9598b060be82b2384ac1e9fb98ba31d8e4a34191a29b3891a3a597c62678c525ea42b360482ee09897be1d393da46791b286590160d182b205d80d615c81d54f6d45a51580465efa462313a4ce5d393da267a1eaa8053b32a582622ca93b25e4984a60b8e129429971595c016584a18aa8b8a965f8984a8648ef62708b1a384982ea338206b0798ba43e8c76341a72246888de3a5a6ce3149859584ca968844ac30988e8a5f7816e962a912209985528dcef61ca8f29066c0168629612890abfe3a28ac229b8a4228f8a3628ca24e066965665795f9066ce8a2c5819a2708e12a338206a049852b078e4a25790fa44095ea9c891ce3bd816e237a2763c8419b4b592d205b899e959a1822c1a15a24580ee0666243aff96123a2a18a2b08a6e00593b205b899e9598b0624588b215ca409604d77aa0b9811884e50a87853b34ec9792612995f392a50a9fb53b32c5a88e878913244d8206865a2864ec8ef69a6872aacd978d584ebfe8848e8a8628ac229b801658496568909619584ca4228f8a6e3a28ac289386868038a3628ca8ce081824e5848ef605b899e9598b062468916341881622c99ba856819b90281da066858615f84f6594965a869995d584e00e3a296164af8e12614a56692d8b068569622066a442584896a587624f582962a890cef605b899e384a8ce08198ba341a6de9596213aff8e8a8628ac229b8016a8ba193864820687897e2612816e2678ef62708b1a384ac1e62e90fa341a7222378919878cb16a7f619304d97e2612816e954899e3bd872a2c68e122c189163ca882294741370988b16a2391368a193b23bda58a1caa2563cb8e12344985604d984d4ecd7de854816e954899e208a191342d3b24ed971634297e5862c256a335dbfa44882572fe5221bb597b36e8c4962bc68ab0a58238e68a3e269a19e05ba1725c9a552a44ab562c189162468c023478852337807a3dd81e214281d95ddca7a9f3572785cab5a05b89a6a11a5523e98b069b389163468dc6214807a078566b29e8b1a384ab52471a30d51fca8e9b1420308e86b60b28fba03ca15a0c6820297f53dba9e97be9b1987d4dece12ad452db348a5ad464c25689e8b1a59547c31f09df10c3c30ea4f507b9b489153eec10609082c9085c9a6867417b2e09191042c3ae9fc40171ec8e8a05e80163cd92dd02acb1a384a30d005c01608e8fba085801605ea80602a865219c865e0b29706042952502ac29e41e92da2c68e1202aabb25de52db5efa6aa604507bac8907a0bb8726af5a23a42ca29a4538e0a994507b5de99328a6883a38297fa2a396693eec216005817a1ec8e8a1a38fba3ea9dd219c9762520947e1a3823a0a298220b24fbb4b68015085c01605e87b23a282164b7a8063ee823a41e867219796f2a0c951141ec17a41e872e2a1abf645290ba05e87b23a2abd21f397761cc8e1265ea242917507b2a9907a194867219782ca0b496f24df937a09d827e041a70941ec72e2a98a86afd914a42eabd21f3937e4de87328a6ab323828e228c7997a8908f75085c01605e87b23a286023ee93da92285a63ea9dae0a7821608e9cbd085d07a07a907e3f58216084806685453db3ee80161a3817a1ec8e8a4b68faa4f693de774823a0a286720b29726608c10603ca7094b6c23a05e87b23a28a1f65e882739f87a29174017005817a287882660886764b6a4229e9820662b582357e80aa9e996554b6c26219d92da1d0a422081a8c24029082af2566b1cbac014b6e7a6afa97bd209d2da2a1abf644d8c762c58a1e005a7a64bd882657d52f71cbabd14b6d2da28752df3ea8e454b6ca86afd913a8e48676909a4a5287c0164bd817a4b6ab4e05eab2219da9c25de872e1f38a1e42c52db4b692de3ee95e94b7ca86afd913286580aa846a35e0b8a7614b6ca86afd913a8e486769298206a70914a42e8a1e4df937a1cb87da15496f25448d0b26a8d09287c262af640174bd817a1ec8e8a00586762a5a9c228792deafd914a42e92da3ea9dd21a297264f1c72e)))) (q (q (q (ReplayFast.packedGroup 6 0x58bd62e5a4616f2ada16d62aca7262a64f729ca4f516fce7616f6a5b2a1aa79a1dc1c2a1d682b2aea82984cc66a84c48832a488810efc36e0ef65a3099a5a1656cb16656652fa2ba52d958cf7a95866eb2a3a6e99c6cb269c6500f29f900da0fce663e0aa599ecc77e9ec8d4e15da79a3c08dea346a3f120ec83a210a21e2a7a5fa081823287aa83e0aa6a738458b1292d6a679768b51992ca3a992679715da7959cac69a9ca59530bba2da8658efa6546a2f1d28d263d267f309ca7f19b3cb4e845a6cda87ce66a80cd5ea7d69ff08ea8d546fe626a5f433f0cf83422b88a2140ad13240a82ba46f69f71e5a6f9a6fc96aaf969a788e87ce9f0cae29f090ad652ccaa3b74f4b865a2da3d18f4a2b89949a68c74a42a90b6469a2da8cda8262885bd71369bd5a5fd1322d3693f3218481a4ae3960aa68eb3ba8f2da36ce0a88a58171cb9815a34cf7a90b68cf8cdabf5940ccaa94067db2a2865a9f66813402a392865913aa0468c385185122176897238aa659eccf8a9ec68378cda246a04e88e2b4a4fd9feca8a098875a396a7ae6108ad284b67f3396a12d9f3caa28d567ab2a2a1e19e8c2620d0679f2a2abf59e5cf961fc6713045a7118f1c7868f1a2b19e1d8420988a86390a9beafe678309383259ddc5521f5615f1ada15d9c4cabaa1f82d59b5ca4219366d319486419b3c96a56266c7273a7a19aac4ba7e566a31cb8f299a2cb163cb6437352a435994c672aed662b9e785ed982e60a555660f3148d91982c96e55966032c5a22997fc3c6a6e65e30deaa1d976d1368a1a5bf2c5812d96cc8e2254659f469a9f5436c2624366593344a5733bda5572c5abf6948d0f23cb651f40090cd93dcb1227864d327589d217064cf238ac1625664b744da4738a1812f3bd8d1204b58cf633ac25857c116857646b1cba255917ccae2316437238a7a9903cb3291a409705c809583ece0a282890e241a0be3c7a0f9902c90a23f89498fbe06a82284e27b363cb9e089e58f1c3ca15163bb31a882e8e8d0c6458635f47786490a2c22e0a262ab0958a0989ece123a46277357885f2388976217626f39f83ae151a24f92a853940ad02a86590ee44ca8ea24e62432f08cf28f26193238897e9dd6183095a8d57d9cc7e2335eff258a47207c5b876e19efe0f89f65789e40e27a4fbb1ad8fb976fca4e09fa3c565ccefa595595f1a3823a0b258bb28fa6a1617c31298a8045615cc5692e584f1e1a2a9612c66a84ca3ed60fda6a4fd58230bf98cd5f8e1725f8581312d9d49212caa69bc89fe21280455f9c0d611f57e305b89a6959974f2c1907927dc08e27d57333ec9df15cac722605572746687d15c5c96e2d447c31f09d95429d0a641556ab1cea97d598e70642d5657390a4d1260c9829b5430f6b79d0a0f89d3908ac22a0c3565309c87420d0503b40e835d58bc74a5aa562b1ce874a601561b0fba9a5585c55a154975d584c55e315a4f5578e9c260747bf1ed87be75d55d705aa181515da9e77552d30de83761c252bb12b9d69063c23aa0c40ef4b4818e005945658c92ba03b8e8aaff960a6088ef6344ab5d515d2ba06380163a280eead5963a5c98eea08199ba341a6ce2c1a5654aed2ba4b4e94603b52bb063801658a821603b45431e5a13d030c53a15080c20f451931238549442cc022ffa339342cfaa77441db3ba8e42a68418f03b818e0058d0a06380ee2698016076abfe384910a5f941db05b8e122c68a9609882eea338206403a43603590fa96781d9442e39a2a689a64608e8a5f58c527899822259824e9b597d9342e39a2a68d0aaff97dd342ce8aa118fa68e68a9a2908d0a194866a19e978eb0a9729342c2ee8e68a9a613918260a8c522a58e8a34298225e38206a0d4d0b8e68a9a460982a61389a6ae09822259824e9b5983d26ecd1277945832a5866a392a71d063c18e00580eeafb858219a979eaff91765db458303babee26ea19e359abfe342418faff80ee8e68a4228fabee46089ba8678d662a582620058b2a342865219ea00e44291764ed97de5f597162708b1a3848582063a5e221597d9442ebee26ea19e2a58e8a615973205b97262c68e121608206ae781e1342c0ee4608262005919245d8e425f797d6943910a34251933a298565c9910b081a26930dc74e06640ef69d80ed2b0cb9a3474a3715f91b127bd1e64538e91264e5c689bac1d161d1d215fe336b0843372c1a57285642b32c1a6cd04dcb060c8412f1ca8f2d03bebfe04d812e00580ee04d94560cda18aa338206093857e3bd816e9598b060ac92d6959816e4b4aaeeaac457f4ae96164af95ea614866605ba56625795d6856857eac5433700580ee04d833651542b361499ba257a27504debfe03b826219a865204da18a0ac83365deaa82a3397be4e6939e05ba5660bb857e081824eb07a15a1fb90fa03a87329e54337194aa050acc6522c5a88e44d8c76a81816e959832a0b88206066ac1e1ccaab215f87ed066cb168e8413719a80163a2a18a) (ReplayFast.packedGroup 6 0x8f5ac992dac98a2da63d7550a3d656888de535a6ae548a3ae47c90ba1d2a80652b865aa2ec72e1f366af550ab92550872e1e194fe23794d68f595a21d2869290aa05219b94ad8f5d54223794d6005959e450ce663df9141889c65e5488672b2250e73baac7924fe5e62f048df889959e8f49522392865e9ab959a46095768f590e6889959e9ab959a0bca3d25488e4a1978b2e8f5919e8b6a30a568a8ba550a3da1e68f062908a4e2999be23dda40e2c38b5e05d8d2256288de257893d9abc2f28f4927649cabee9bd9542908824e0c8879297d62279ab9542889a2ae54862d339ba2d1889c72eb2d95a23baa6ae550ac7a88994ad9abe3d29ab6cbf2ab8b61b2de3423998f7e998acb5b2ecf7ab1487a23de8e66ac6acb79ab9541b2bd16e3bf98bda2ed5229ab959e392865e472a8ba8f5abeb4609575a2ee8ba46d66f7548a6ae567865e1c9a41e56866af54887369bd95a29ab91f2a2ed0ba9ac66f7aa091c99acd1ca548a432afa8652197865652b959e53f8ab29ac95a299994d609ea7c99acd27649c8e667dc8f7e38786223218f02355a6b1472d5221cd87265658b16aea94aea2e91ca90c87d2197865656794fe8a395762a08b4a44ca2da932a48a568628f2af8b1649d927232c8116156959a46e95a29aba28e47b8e0a8cda1fe9bd8b4d472cb1649d927242a90b6865a2da8cda69a932abf6b0894d65688a6e56791ca9b39599aeacb162a29662afa68bb5659522194a43242da336afdac222a2959e1af94ad3ccc7a23cc66cf2d3a6ce257a8b99f1e766922955d9d9cabe49d92729f1a76654867c7aea94d6897954266c86ca49d92729f195961df8f319f1cb163bd8e0a1caa7c63ca46cf1b3a1fd922ecaa5658abe49d927208e91ba1afa25a56694d62c5acb6548828292295420bb873a1c9919a1f4855eb2b6cb71af8abe08ea25a535927649c91ba566acaa5658742a019542b2ce69a3bd8726865a349b2bec2a53f6cab3dfa955b29c7aa95f6ca32ac8b5db25c27ab24c23a1afa301b1bec6e5488746b256c6fb2495421cfac6db24d5962c587b2b24874a535a46ea4e8176562a6ce349896ab27ca2644c6c9b005959db25d5229ab91f242e9815b24cf363598fae1e19e05b1bd5962c58eea9d28726535ac6e8d269a32a1a5de7a9662f42aa9a2466a2da285a62db23c78a95f6c8bae494fdb1be2dab1b8f45af3c79eaf367539d4a4c9b21c77a95f615709f80f68556c838be94d5b1fc26619a82adb1ec65a8a76c7739086768a86c738359eee12d9fc9b1bcd261e7abce5626c6b95f94d5b19c29262b6c63ade9521b17e6665356c5b1d28f4a93a5eff3468bc16a7ca822159efd515ce2a2fb8ed1449c80a44947bf5159a9e1ef9db1b15c7621266c533998f71b13c90e2826c4b52b94fe0369575b11c88a20b6c431c0a1f9430c9de20c90c2386497335b892a25c46332908632a7152bb74292ba77c6c3f1b89dd61b686e67526c3b77984ae7576c371309d491b8c6da1b89d4da71c0ce0f480ca29a691f1389d890d7e9c60d768fb00a801e0485ccf00a801e0465cc3126853d6f2e8faa4784ea12f9bc9018dcc2018806a7335cc373080667b56c27aa880ae95f81bd086c1ea08648bb3b288ba3316c1737d8599b00cbd60d76997182a995afec29298c8b0a0d668bb1ea8d5e06ea8b9afac65a90c680f196a80daf6c2720d06bd72aea1ea01180f623268431dea8415f8c9a65f8816e959832a2c1808e24557e308597e1af3c29206e83559bfc2d29bf82c99f0cad29f06bcb1e7a57da3dc23e9085daf781a8f676b6bbf07a8211aecc3e21019f3d9ffcf063e8441b2a1a7fd100c4021066997412906ea658b761666bab09e8f82399a371052c2da0b480ae01c81498fac77a1ff49438fa89410d1c2ee09c874e0d141df05b81ddae7cbca30888923608c6940dcbd240d9bd720b90c64115bcf6f59bcd84dc30a3c1a1368d66b8733e8499ae0cb3a0bca6c59b4d132452909a42e86ea1f3858e9b44a270aea2da2896b771d28eea3d1870e93f6b5f384aae1ad6ca9619d8e99ad5cf8ea3b643f1a5a43dad3cb0a0bd9dbda3cccea33887153b5cabe3b5441b7389ce61069cf96f8c2f20d45bd76f59be213184ca7135be36f59c22137a8f16f5c4e213984ce7075bcf6f89bd66f384eaa3c5bd71359bd56f8deaa6f884d27b84403ad3840a1009dc1ad3dd861049d7121ccc4221c518f15494fd45ece5a18b4a1345e918e0aea3362d38b522b28a1224d6b331ec80ed98cce7e3dd4a27250893e289a631ac8cbee33067b33e2a7b1ac7d1328b69ea644e8e42099874641c6b1b3c18f65ac5c88e20b6aef1b28621ab2c746905a30990cc73690c6ac73499e3daa0caae3df8b618bfe69a8bfac2198ae62a17d6a7f3e387f58fde3f68c2433f1d2833d9dac1b6a254533851885e14c853619258473e08e669da580f8daac2d0cfe2da865833d5f6d7da1d5873a61157db5f6874a6036a7b2c58b4da14e5da2d356930bfa851)) (q (ReplayFast.packedGroup 6 0x885c13a8c40e0fd9e5d367df560f79ed9365ca66b2449431a0a1ceb0546433498942993463f1a68e6e190457f1fa863d0d3ca8a8f8405b052805a5578762016955e0ef814a1fd86aa53f87fa15386523f5959e4f194ae2a585765668c5615f94d60c2834e8eaa84229095a25628d9e2d8896a565457f3f5959e016955e0ef87f61aa94fe1fe85765668c561a1952215393c652b83be3f5959e052805a5578d12918919e46ba2da461a3ae36595a2348aa610efc14aa018fd656783be5488e4a52b8a9619a91b63a8957646c857e56551b73f5959e016955e46d95963e7959a314abe946dc14a016955e46d8fd656783be54894ae19a8a9649d927287894d66d1c7660c2831e619c30a093a5f60c85577016955e3e395a23ba8f9e5668fd656783be548866a2a58e4a0528ea2595919e1d6a2da535a64e0c2a84256251b790981490efc3be016955e052875e1a185a60a0864239d8fd63f8c23a98a43bf052805a557875e169870a1a1a37e49d94ae55d85f617c82060ef94fe3f894d6146a46d3f8cfd6567867a2a5814a016955e878a4a65658fe29138f9e46d95a2939959955dcfd656794ae052805a557875e1a1a37e169870a55d8f9e566ab9213b94fe94d855619e8c567ff557752b814a169805a5578686565875e382870a8df8fd6567ac2244e914e55d95a2147878d55dcfd65678a960528e423a6867ab224fd7052805a557927649c86b23f5875e169a37e1c283ca124a31a9ee55431d987f53f5d5224f194ae016955e1ac814a1d887ee15994fe1988fd65658b160998a8a89795a29fe8b4a535913a8e4a33ea1853c7a01814945fce6e1d786ca0a0a2493f7e8ce4744fd7016a27e557414b0529596016955e3f5a27e5674fd705295963f58a8eafa4fd70529596550805a5578ef61ca8fd653582ee460908655d959a3448c523f795a21d599f2aba91e2194909e8a186ea3c9858e38285f608e94ae19a867a54894fe1dba2613f7c14a565918255d805a55790865668c5234495423e38b662d8895e25e8a3e56288561df8f72348a60e3f7917e2b2a471421cf9e9f94fd7016955e49d92720bca8a60c7824e1dea5f5052d542016955e3f595a2052959a4f190863e08b16567965f161812d4f1cfd6568805a1df955d421c14a566805a5578b1642194aea23a4b655050871ab87f5052cfd65689542052908652b51cb093a5f5421c05a557908653587823e2a79a299a36d421c05a5578f8a0bb819a1d3ac61052cfd6568805a5578f8a49d92721ab814a42194d5052c78209ea57a0d5a37228f8149421cfd6568805a557a76656795423e2a2feb184fd7421959a5508fd6548a4ca478a28696f9541421d5423f5952293291e6421914e39687522cf805a55791ca19486aa1ab86b253f94ae567965e92e8266463862e53583fe0f983f21de85767a79b466f88076aa851cb016955e15d95423f59522b17877a1fb518f0bb87560664fd72c5805a55795429d2ac81386cefa0bb875642848df3e0a75d166ca8697c421f59887d1079ca169c1417b05e8e19016c72e23794ae08794d607995a201695962c5a74a550a2961668e0a9049521237c21e53581e6568805a5658b161d2a74a550a7fa54887861cb9dd5087c8de19481e6568805a5658b1608794ae2a28b4a44ca2da8c2952245290ba44e914e44da2863ba872e3cb87da341854e1a4805a07995a2b1b959a3ba87b25678faa390a9aa6198f3d237c1e6568805a5658b1608794ae2a28b4a44ca2da8c295220a4879e0bc835a3f5959e7a988de5504fd708794ae07995a201695962c58a8a2d291328b6a30a548879e0a48e6e19283ae53f8fcf19b914a42e93c5237c1e601687b2ae4a2d2a6e959e3ea8502463a226801459b07995a23ba805a5658e5a8c2a29e19787468f891f219486565678a8242e94fe55da28e1f4421f079a57e8f087929bd9541079c1e6566821e16695411a7d13286582ee1cea282097a6d1166c05a5658b1696f91d2475a33642ea6ce5ca873a535421f079959a016959608794ae2a2abf645290ba1cb855a1f6865a19bac8a548421f3c1805a1ec821e548a7c6209421f1e5ac6a01695964bda48a56741e7079821e535805a1ec82f27d191ca550879aaf8a121087ec9a079cd4eb2e405b23794d68f582ee01695229aca236846405b01695a207994fe087869e52b421f01695a28f5872623794d649d9272ac4a48656786523cc41e78f5872623794d607994ae19ba485079c05a56888de535a7c6b26405b8f5872623794d61ce995242a87ce19487d2153900a3cda6f69ab959e3bd82ee90a94ae098866e84b94fe28583ae01682aa035847e32a972a566405b23794d68f5873a3bd8f369bd86029ab959e90a94aea8587260bb902242786ee121995242a87d2153ab7634887ce19b94fe0eb853e19490a21638e6e191826284b8e4e395927649c81e6166907e3f38fd6413821e401804a01691de04e972a6fe8f9256666af237801653563d723794d6) (ReplayFast.packedGroup 6 0x12f9bc18bbdcde73f84be73a62d7b0e981313898118b4cc224e0598301d99818a3e28e73784de752628f12e84b273a4c6fa578c6d893de2e2239e11892dd5a12e9de188dde429b29e2d889e22675784ba779622713aac35884de4e78e8e8e774620b1299d49873dbb61289ba9088e51e08861af84ca1ae75784a277961af13584aa752613374f9d8a12f9d7541cce4a41c612f0d2a52d28dce4a1978a365dd61230d2a529831ca7a384a43285dab5182ece6e95360b3099a131813c74a3d25e1b7879e1a35a9e21288d1e24088efa288a2817ffc74a3d2a4917d5ca160ad5e9f024a8dd79ec19e99c4fbb1d28fb976fc74a654872693a5c930bb87260ce5bfb3be8f452b6ec9e9de4acb2a189622b2a9420ae90ee44c91ea2d18ace9814acb2a18e422b68aca9f459e31c9a2ee1f459c3197a431668cb3a8f0ab01662ca7a3848e4294f58df67999e218299a1617c27a06ea1655f4ce1296557cf399a65d5f1ce6699857c338ba7cd5ebce663dfa6615e5cabe1af82d55dfc5721ff5767382a4f5237c77e1b28abe23747c71f1a2368cb570b844850a859552b09ea166142a57d476c26219d91d9085c21654a56a74539775085c216aff977d57fcfae391559f2c5a49aa23421708596a654a93a30bca565085d3a25f3952a08597961c982ee1ce959e57f819a4e997c5567c2165e5ac92063825e5c285520ce53a72aba3994e8c2165e587263bd8e8a4e895fe09d97c68958e0a384959d4e8c2165e580165a986764e897c2384ac1247590ba08597961c987ce1cc9a9a54a53a3085979619d80165a987264e893a6095a89a1cc97665f1a2f2b0857670bc887b095831a6c389068674277a5581063e9421756896a609d95fe08597c62a2abf644ca19621e8732a85976521ec87aa4d952921ec27657f82165f18a8a54a95a25a98652884421754a82165f48f8ea11421709d95fe89f97ce2a5952a85c97ae56896a60988b2a390abfe085977e5f099f22708b1a38491e247989ee31d887a28b57671d8977d5a1c2ee06655a354a877a4e893a6575818509dda7654a40ff2af816205a95a203980fe08982768c055a395d82d9567e29a5f0559b2ad88d5565c13624754ff0de837218e53fb2f4ab154fcc30a3c1879a1c553830e8a95e319533b19c8c5e39084194cac7aa06e8f762c08b0a2568a620d6503f2c68e129014fbb3ba872e905a605368c1a6148a865042c3ae0428d4e8934bb39378b491adc15a33aa20a1264557120847e0e283b2617446b1aea725074c65e8a74107b2aa9563e18f8e04181d2045823a2ac858a9f28fba9bc82764a4929a9c244670de83761c7420331dac1d045c1d20808106a558f8e3e1acaab29801611a823a153aca22ac897a162a7ca3ee903e9bc8276035846615581164cea709155ca8e31486b69c285564ca46b74cb85573448da1119d3264c7a709074eca20748105080c106b288202074c1d26674203080823a90a8106a558f8e3e1acaa16286b6724903e10e8466155837a2e58bb24f893f24e08d1e3148d12813a0821829f6d155c106a558f8e3e1858a40f80d62aca7ca09d823a9bc8fba7248202153acaab28897a9c299ce4fd93e64fa99c23449989080c23a90aa806041a9563e38f862acacaa2cd93fa4ff858a9f28fba080827653f8efe170446b7248589119ccc6119846a0b2447300594c5045d33e0059485041c106a558f8e3e18ab2b2a8b3608e81160c6a9120bc855656695961ad9c923eea6f211ca15a156928d566c23aa0c855a15497660059685155e94608e8ab215586b6724a7ca3ee847249694fd045c23a041a9563e38f862acacaab288116a0aa6f209f82ce073a8768598556565d59656694c1045e9462aca956b288f863e38106059823a90aa806b2a88961ad9c929f28fba11c8276241804664c8115566c55a0059765565c55e548d5b200594dd225c896155d4f2084c5565594107a558f862acacaab288212041a80690a823a724a7ca3ee89069bc827664c86b611c823a0598046045cbb6170a629041c212a558f86b2a9522045810603c823a1ad831a11c8b0686b8b922eb8816347891d548c21240fc23a9c0421308e82120ca500338d85f93d5c73a1d096f1084c1723d5823a0c78b0a0be8ab20b3827e90aa9563e1acaa2cd9692548821238285fa0dba5762e48395084e42a2ac823a0b3827e0c796920b2829e75b9cae7619d926b281ea178804e0849ce2400841640fac01562cb366374f574608f554c4c2f24c59312856555f31695813d5d55e0818f560ca55770f9835d3d5eca2a558ab201b81cea1d812209f80ba02d8b3664a8f5629a555f08e9cad2b0cb862b04f5baa7a5e93d5cf5a3d58545548eb0aabe94ff09f94ae86b54d70dc837614f54af09d9dbd360c78a8b54ac73608ac682c8d6a82d4d8382ea0c6360a0d1443d4aea07910e7df54af7a69ee212a9e794f1c2821aba3b68f9999e28faa3949dca5aad3527308e999e8f9aaf617b49ef39089ee67c51b7))) (q (q (ReplayFast.packedGroup 6 0x5932e95f8732939859a51464e722093ea005932e1e6a3424f093921c98ef6392865e46a64db205993251088824fa89ce2068abe93694522cd9afe562827a4e4932e1d0a7720b882ee4f08f069b164db22093ea9369392937caea63e64db20599325108a7222093ea1d1a871929ce2e27d64572a989fd87bcb3a0c2a6c5550ca8608197d1220c8829e988820bfa2ca550944e510a1ee511a4432a197d187bc882550944e2058bb62e4876a9089452081a5d239099ee510a7ee26490fe19487325129b933e787f5220d542513a1ee4e48e4a0108bb61708fe24b3866a220932ea93944240b9b91220d5420108bb687b85c23f892ce4e493c21d382ee220819a5115b935508bb62e48e3687b8042170802698a85fa502c6aa0e54fe32058bb61ab99323f8488387b939209c93c2550944e220a58a5144883550944e2059b0e5108e122ed8b9238da1ee4e482722ca8e4a01085c20098ba200d81063e392ce2d6866a5028882081a62a1aa936a330812631780da6e461ef87b92ce91594461a193c2550944e8be932e098a58a514a442512965f2c5965d87be45651193c2929a1ee51464a72c5a2fa9d2932d915e42a4f0954251392ce8be932e936a45692964db550944e1dda4a745d945166ccb2e2aba991550ca02510a27e51186b266c93c28979452550932e8b8aab64e4554366c93c21ac80262eb8b921d995426f887ee3e5856613d83968bbcd1e8b5e2d68bb59b31ac89ce1b599b24cb8b3a0bc99c63e087821fd59b31b5a27e51186b22ed80420bba4a6a6c94529369392170874e93799b249c8801937c19a4b364db89f9446a6c945292986b292ec7761fd64a73e08f9a514a9b2511649339ba48b2ce8292a6464732a0a4f9913c08a0e5643b396aa4989eca76314a279905c24a90e6407afd8a169705b1f92b9b1d8fac3623098fd9595cc52595507341c90b18efc8562598d268efa61d8f5c8f22c3594b39b86a265250db08190d98eac266392a462963a449160c9c216063971ea9a99896c23e8a68aa60bca66a89662c7813a2c5612c26261257c309297c18dcca1a8a0517b09ca74e45e633f3deab798c0c746989865a924594b2ab8f9265261ef1dd93c572ac8c23b6590b1c9a41d604ca7a384a8695d5c686aad53fb0a48e6e98e515b1e9aa8921cd15a21c42df0b7871d459dd2a1049cd944bc5768fa50d3124871d433d90a17c50c301593f9340cd3a340506f00d80420a6a99140dc7761924fff3a89b113fcc23a9784fef26789193d3ce66b2b8621237ce662374cd7036a4d932fc2ee3d34c731de825131bc576a134c638e5a80d2e0cbee3698d1d088cbd22218d7620ba3a231840e360480e2341a2ed086cc220fe8cbd038cb82088821a12a84be3419baa7769d7676c8c1286999820f584521099ace7789d1e30880a22419dde224ab9e45791664128fee0e9860a76785d272c82a201380e12e0c22208684aa12f9812341a2ee7769d76112a1a518dca6a18dab0d2ddcc2231aa95e86649f72a9a33920de6e6188483301b81ca04ea876144885e8c0422308684aa12f9812341a2ee75d822211384521099ace7789d1e0d9c88e0159035088cd06604a2ee6ea808208684be12a9d76a8998c27789dee0889cb20d99db21719d9e07a9db201989de2f79df21fa883620ca8c6433483722388866b39dde072859737685890d9ddee2778e8e16588762239ace0728365165c0662f7883243090d23448b764598c610d9ddee3a3812204a80b202dac928a69d1e0fe9755088c4be12a9d766309deea899de217785d276c9d9e08888762239ace072823a04a42233a384be12a9d762f782223448c7231883fa3079d1e1419de9088cdf62f7880a3358366457906e2e085963079dd61439de9086d8123419cde0869d466ea9d4a1359d3e112a371086cd066049cde8ea8222754821a21d981273783d675284d674f844e1099ac67438056028a41520cc06620c42236049cde30482226b1998220d422327d9d466049cde86983d608688760889d6617a85d672a9d4a750804e0a884d607a9d3e1099d0e028a40527dd812737a1a61128835088d812737a1a60889d0e1098835088cbda6049cde86983d60868876028822272a804e0a880e23fc912e75284d674f84527568e8e87b42232f69812737a1a60f5821a21d85d27529d42135860a74f84527568e8e3088c6e961421b6049cde0889ac620da3d60f584261129d0e751a44e754a33e0248c1221489da27d85d672a9d4201382a207a821aa658ffd913c8366049cde8f58452756842674382226b180a21129d460f58056223a4177528f1e75985ea1759caa75082a207aa407038a9963f963d76049cde341a3ab6eaa373630a33f7598f1e7524223088883774f84d675242236049cde34199821138c0e3049d667549baa072812a0a7823a72a883601989de08842bf02c82be0466303142ac258bfc3e630880a6a5862f33088cbf029938110fc43e32f622707aaa196eae2266ed9baa) (ReplayFast.packedGroup 6 0x4b3d9ae043925a66b92ce4dc99ae48e86ca0a0a0b94dcd9ae48e80262e498fa0e596c94b3c76e48e469f1dea5790a6c10e2aba27e8e69259043c10e0a6869e2aba39a483469f043869e2cb98faa5192391a7c10e2cb98fa4b3869e0bb87b21b5a95604187ae4dca38a4cb5373a558f921c9873a2eb8b923448d1e827532f3df8f92522530369a9281043c10e0a692e24b3869e937939e09c82ee1ce872688e86564dc818e4a052cf043829a1b5ac964b88ed72ab8b3a27382f22d88f7e67147cb195855e1f246cf2c6a8e91a7c88204393360a692aa1a7933e00d803e00980422cb98fa4c187361ec86d62eb8ba2041934635887ae3499dfd1a7cf92a55410f22092ce043869d183c73e4fa410f3bd8b16183810e1ce82ee899932e09ca4de4eb410f1838026010803e00d810e4d191328b6a4ca9379305183dafe097881a2738abe5628e662c587263bd8b222058026010803e00d932e4c18736043913244d914a42682ba8a190ba3cba30e1f487ce38286521958ed64c08f7a27d86ce4cf93324c98d722708a722159bda4448ade18386e9043cb1607c8b4e4c9895e043921d4cbcb161c98ef61ce82ee8a09c9249bd022427a2863a9cea61bb469f4b3829a22092aa0bb8ef61c98b1665692fa399926e44c869e865a11a4ad526f07c926e2d3469f1e8869d4b3c29a22091fe2c5889a3998a024b592ce44da28696f932e4ba52cf07ca77a49bd2ca257896a64692e947fc6d6428cbae2eda589226c27a6bf42a726b99190a6c2a6220944a513873e1c98ef6b1e829a39b926e514865219b889a0bb90a2654ab76066858e4708d264dc83ae19194762808a4232a945a4b38ed9226d45219b86523bd8726b1e829a1cf8e8a20191fe4cd93022a2abf68f896ee44c913a4528a2a3958e4e382a2da938a39242ea2023d193ea1f4932634a933e153889a0eb8caa5f954531cf87263bda9c21f3a2a24cd90b6285a8cd49bc9ce1b582a62cb888267182e2512944e1c98bae2e8926e514a16a358a4524cf5453add8d2685a8a02517429b009804200f80360a6930638e978149bcaae8e6a16a2c6921e49b928d513c7263bd93461cea32e0bb819a40894828a18a025198b1a3cb8d0667792a5512cbb60a986d62eba589511c6a215ba501226c856258a4720ad889a2f4866e97b5443099a71693253fb1a893f94facefa3498f452bac66ea7042a73bd87260a982621cea32e0bb9c92408819a427a2861bbaa82280945a2c68ea50a9caea0a9aa824cd42a7399829a2a28b16afd91368a1a30e38286920a9a4963de812e4cf42a7399829a2058b162a2abf644da2868c38e0a69393321a4913a8e48b360098036a648ab64c9ac2a4c0a95219b80da6d689de0a9429b0a78026010803e00d829a66c93ea4c1abaa4cd53eb1c9873a0bba486066865a4e750af0bba7712bacbae2e4939234790aeaa088822ba8e661ea9a9a4e493ea474a33629fabf64a053eb2c6812e08593c29228ab626f53c3205881e2445393399932d42bc8822ba865aaa0abaa2c68e6690c90ae8a1812e51d932f3dea3292bad32eb2f932e2ba945a6a18e66aeaabf64e591320a4a48a88587a60ae8ab62c2aa8a506835a3488962900532f2ba8e663de8f7e517945a6a18726aeaabf64e5914a92290ba3b193fa4db91d719babdd2bacaa26c5488347594522ba8882aa0944d4b3ce0ab04488347594522ba99a24b388824fa881619d94464cb94424f0a3424e48e4a6c3a51d510d1d651494422ba544766892ce22093ea19d91d65148aeaa7093c2510cf064dacb2e95351d72ba99a24b388824fa936a511944251291c247391d68b6914e42ea30a96193925138e6e2aba48a4cb874aa2e544b22093ea1cb94465108b1a88aa8ea384944e2ba8aae344944a3e48b61511c8166c38ae94dacaea66892ce22093ea2058676513936a5108e2e67b536b66892ce22093ea2ba86765138aae196939239ba48a4cb866e4da994a5128b1a94b926f1c9995276f82ee470ab7635ca8e92bad9a24b388824fa8bae2ed94462a2a4e6514abf644c913a8b6914e8c293922ba944249b932e961944e360a58b3c4ab81961c676390977549be4e651488824fa99a24b394462a2abf644ca2da8c293921d299529e193c251385a61a48786ae4a9ba1c2936a13b872e19b85527fe4aeb939945266892ce22093ea5118aea4cb874a9e18a025134aeb22093ea2baa4e651499a24b394462a2abf644ca2da8c293922c58292961944ea6893c291b819e49b65872a88e6ea6464e7511a4e64f0a5773c18b36953c2fe9b1653f3c1a1ed939d9a24b388824faa4e64cbabaa8d09391939d9a24b388824fa82ee1ce8199936c2fe1eb59a39369392668932e9399452999a8064f0652fae493c1936e4da90a9445668e4e693694462ac8b2e09ea99294b939239b99a194be4e693694462ac827a2cb8602b25ab01947d44293ed77638491a293ae286b0464e7936810651164db936944e205993251088824fa8e12)) (q (ReplayFast.packedGroup 6 0x1aa81266b7a846384ac493f8c72a77b4f5f044810e3d7876e4f14f5f1b580422ed85c23f8414b0528f5e42bda6a4874f5f052811215da8b647f47537f19f921319e8d106dfba7e184c67a0414b04486d6273814a2cb841aa12912d106c10e044814a4ad88822eb8bb62e88b924cf933238d8e124609326abf8c528418f8e3589346349a101052c88205293364cf819325a8a86a99414b044814a47f8782aae810e2e48ba232e811247f81928db88160098036106811aa1f89be4f0441b6a28111064cbae2e48d1d052ec86044c192044814a46092810efc96a4a3414b05b8751044c3be044814a06487263bd8816b08a25644d8e0a384a28626ba5be517414b04481920ef841a69a86d62058ef61c9a2563828e1226b8149106da6a0648f5e10692813d7c19299d991e4a04dc32ce827a95f87aaac0441b85c841926bca9e8ce441b205802620680362aa918e26b84190efc10e04483be51e88820648dc24bb86da518a11644ca1968cb93428b68f5e5238efa8b393aa1e79a9a4a64f5f04381120ef947a220819237092ee1b694628459132865a32e4d0abaa8d093a9370c6da5188aba37094866479299370d47a20789ce206896a9de91328b6860e52399364ea85824d082f209e8f5e95f45831cd90ad0efc10e064a1724a641930ef810e37081122208fb606485824d692c94e1e4b6a4b535b2ed8b920ef810e0448dc23ed819238daafe4d6996667694594d6c882043811237083be3ed8192160896aa96aa65160d426521947651789629de8e1293a9135064c10e22088161609426521947625887262c5a92e44c91368b6a2867a9a30e5228e0a27d92eab03abaa064933e085ac664dd4583043888216092cb51e942e25aa5daa4b4583043aafe2058ef61c982562828e0a160a25665945831c8a0cd0efcb2e1b589ce0ef858244bc2f267145830ef8dc2044810e160933e521948a7a991ee891a6824baa9464a345830ef81120438882160948e4d0860e47ba2469a092eea519299160cbae3708ba20ef8d62043aafe22085824c993462598c52349a0f6269921d160c1122eb8dc22e883be358810eabf858203b88823149e3234992a5160d43e7a991ee891a6824b2a94649843bf044810e0ef81064b2942e2a592b6506ab12384ac124c991ce8d0914ead4938d0efcdc204483be205881e05b99c90efc88221581060438b2244ba3c24ad87aa8448a420978b62483929a4a383be48e8c52160512f041810e4e14dc3044810e3709a6a4d6912e0419387483929aac4921d44bcf8644b535b0438bb61b58bae3c4ab824ad89a2b28935a4bb80164aa535b1c8929ab0393464cc873e40f4dc30448dc2508810e50b87263bd88168958e0a384a2aa5065313205a2aa4e553030a48355370c1123709301042c7a239f856e0424dc31c886d62eb803e1268dc14b0cdda37193c1370c88225880e24b09de63709ddd4b0c0e278a9d6a7918dca2429d9646bc4a66f150df7f2a02612aa0d526cc1762b2441b04688c9044d25a044810e10693ee4c494524d693fe220a8463e193f626c9e7a31593e64e18a8e259947e46b90de22780daa5192c14c4c10e4c493fd106c10e4ff841a4c4d1fe4c4441b04393fe2a181124d6888251393f625a94522c58b4644e914e6158419514d31603b93fd513cd6660f46db2a79b15106e3424e14113496811206392c1044d25a60f810e4ff8112513938610693169c3a461106c10e4ff944e4e1866a0998e4a1b580422ed85c20448d662a5925a2208b22106aafe4f98856514a71e69b9a161b69a45514c7321ea9972500441b359810e4ff888226c93ee25a8b16106544f496810e4ffa3c24c44113496810e4ff88163138c524f9811226788cd4dcc7a6afe531303b93154adca9a6c5518f205881a2aa89ae917512fa398b611b1cab61b1a735365e2fa56846e3349a0a10a6ddd61b89da1043d37204399ae4a9829a365920e22092822a2a83e4a387ff25aaa651d4c8162079991043c10e1b587521ff93163cd802600d93122ce8adb27399c51ffcd9604387524b0829a46393ed1d4d2b61d499ae48ea2fa48747534ad87fe513945248787523e586b244b47534ad87fe5139452487877a6f881761d48f362208bae2e88d624a3896a3498ada83b8a020ef54531d48e5a2a28efa2209a6a6a2933e2c5a889513d2b60a692826a293354adc7fe0bb82624ada5a60a6918e4e752b71a687fe0a6918ea8192811ffcf363658bae2e8920e15c87fe3588f966a292aa999a72a4ad47ff36587fe4ada6666a292a91ffc57236588821a6876e5138d264ba8f961ff544f3659e7a4aa87560a692e21db8efa3d1a0ee4788f968a1a5be4ba544b3998f82a0e52cf6509bc9365d3724b38d9608e86ca1b580422ed860217082caa8485ed365d3721b286d60108bb64b3860217099ae2af80262eb803e2e88b9200d99d23658d62b248a6609e8eda06fa3e608e85ee49c83962eb803e10b9cc1365cf96365aaed4dcd9ae0439259) (ReplayFast.packedGroup 6 0x220464304481f2045827a4b893ee19d817e0a4878a91b8642081a26a220c25651646431909b1628f85a61c2851a19346433a280262ed8b9238d85a6ae4839617e427b05fa2ae05f830a04581123a2888209e8a4226b8b624da9b162d78ee63c1895e3e9a86e90881760818a0628a86424be90fe4b54a2b4eb90fe4e546432a58e4a19aa7ee5198d26190a8be21591820a94a07a94821644b945e4ba866a2c6a68526bc27a2908e3d09ee37a05f411705fa37605f81f2044810e4f381162e881123a2827a2ce8ab2a648bb6af28e850efd0ea479a3bd07cc17e07cac8604383be6a29249201ce4a09991111b6c5d21758a090efe3a62909b161d9a882950a2ae1b68036009811e2cf81123a288822e88b9226b856615d8502330880647f89be0ef83966e149af00980360478e8a2e88b921fb86aa0f48cc2201839645448074db934e9e292b11b6c8060c2a94a1b68e0a20589ae1b6811226cce1201646db1b689b266b805926cc1122a1a596226c206a184807044810e4af86da4f2a2fa9e2937d07cc17e0448a860438882205881a20193b607c92be19d889a26c80d62c58b4a44e8a2a3828aca4f28a9e2348a06313969d2b2c80604393b64af81123848a2b0448a860438b162d2913a453ab52ad6937e390a3424f749b32c586762a188162d28bb244e8206453a39288890424f28a2a5dd489b4af93be258a92e44ea39245391322a18b22205889a4df82928d0a11285993de1cc89b1226e44a918a3aa223994507cc10e05f88064ed81122a18882205827a0bc993295fa1664f2873205d8b1222693be07c8aca44e93de4539f464de937d226c17e2ae81123a2a3c23704807044888294f880622694023908eea2c58a866c58a9e4f989629f487322b5489b201a53e04488826c58a9e1e49a9a4a992622c5859a258933a1d1922aae49239201c8063b5889a1e49a9a016489b87b8ee62264ed71e48ad76a69259226c1123848b163908a862d2859a895913a1ed96a5201c11294f9402463a1ee3b9a46a04443433ba8e1291a42a7384941905fd0ae220817e4cd933e25a81122a1810e4c3a5764d18b16a08a64d05fd2b605f9316044810e4c393323848b1a2ed8e8a2e48e364da8ee63c1934639082a65dd91a28a1a6a10a9c026010803e00d865e19d930690492a905fc10e4c381124ad9332908876a29e82064d1899239090fe1cca7ea4cf86526e44113044889a2aba39a05f8ed6487417f05f889a04482a64e992590a9c11289f889905fc89a044810e0a9817eaa093dd05fc2a6044889a05f88060d092a63598bae2e48d1e67748074cba42e85a94890a9c806226811204382a685a93d10a9c11222693a6201889a044817e1d28b2e63e802600d928e4838f920a9994a047926248a80da1e19b81201c74a220aa2e42a981505fc1122268aae05fa39a48e43432269142044417f2268ed6044810e05f83424f787422cb89ce8c291ee89199c60b8a5810d0caae2cb8e663dfa95641b417f226811245081122268aae05fa39a4a9417fa01a30a47c90ba47ba246479a3921d082720448882201a10e0d08ad60ba817e4d091f64838a02016865a29f917a1f5a71aa0382b621583ee3ef534304493a6226517395d9481226c89a4b24ed722691724d08ed60448aae924810e220924a48e97ae4a9935a85a928d4d6e30a47a91863498b5e257abe54d0ced6044934289f92594d0c89a45cd2823b5c11245ca5423b55173043889a95093cd3f8e392a034fd71e69a993e7ca26a5f4f5f284a9bd358c66e9dd489f3998f7aac6489b04499ae2268c5a2208f9e487889e48e8f5e358489f496a4de1e1925a4878fd6227a51a49892a6258874a77d9e0637686921ef4fd72c5920ea2391324a3aa2e3584f9f66b889a4878c5a220a25e4a98f5e48e869aaad4f5f2c588161d6a3ae47ba336a0d81f2483926222799320efa77a3f5489b31699ae220889a4838a8a3d7925aafd91328b6a25e4a98eea1d98d8248e89a69e5928d3d7c89a4838a8aafd91328b68d8248ea30a358e5764a9489b2ce88162269f3a63e92a6496923a39687468f88a729298059316d9ae0439249269cd263968f3d227c99a6464193316889d052ce663dea661044d9ae4a6410f044814a0439a6a4a64113220814a043811251e948625a8b16a144113044814a04381923e3a8464a64193220810e0528192521918250b89662eb8ba25238d623499e222699299064c112052810e3e7a3de4a6414b044819242192ca05281923d782ee3f893422c591724be8c364eb53431b580422ed85c20448bae00f8f8a4d087321269dad4d0e3fa0444fe30528192044a7b62c5917269a92a5064cf5e05282ee044810e3f8819251d92ea066874e085928e4bbc5724ec419322081923f892cb66b928147fd1fe3148c5e4dd51ff5098c564d84fe3044814a04392b63d78bb62e48e363f881263e3918e390978238492d5463ce12519512f384945d049d2b62ed8b9238d802600d8b5aabfa212))))) (q (q (ReplayFast.packedGroup 4 0x3fc4d87649810d35ed9fa0434d6f3c198cd330d4d68f14c5b29e9e252ecc6725844b2329ea4792b5cb32933403b00ea73d2b2ca825c54a2b3a0984d281c74aa7649af0bb8b161c99725220c3ca19245bf3c285bd1d7e046186a06d190cd6e085427b361827a35c8d7a78b427b7628d6a76141f37929c7e24a9e2905fcb8e94c41278f68a668d641173579329044c96a3d7410f0458c5a0438112049817eaff92822a1a42208197d207ca7a64b541f3b08913a8e4a4220818a865f48e8a2ed8b92974a576878ac7e19493128f3875e1fd92c23e8417fa018c59049cc5aa01810e0448c5a0cb8e8a4da8f062ed8ba22e492b638d97563a18b2e41b88162078bae4218d1e2448b560499e4d045c11604380160444117044810e03b9259043c112045810e09e92be2a581f24f3817e0bc86424ed86762209f464ad937e4f28e4a8b2a7e9220c27a428817d190c17e04381f209e93ce0bc8b3a273a84a671427b04581f205f811209e92e2190a2fa8e9939e2908e4a19a9b16516902ea18817d190c27a07c817e04481164b88a964fb8676190939e392888226b945a5dd919e8b6a30a45c49af2058a0a87b8e0a3c1ab528fd9481220d2e24e78e4a4fb8676081a7ee) (ReplayFast.packedGroup 1 0x18cca6618c457f1f9857d3b5c79a84d4d87361a7b12c8cb1a2c84d033c08d01084c5520844bdf2f7ac4500ec03e00e4b833378b81370c6ae)) (ReplayFast.packedGroup 0 0xff32c58a86a08a6213efe2da9884f5f1d2a62d)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(5,31752735),(14,38868614),(22,55648340),(24,13491067975685),(37,29046941829),(42,26129663820347),(48,4295532332011574440),(49,4439367835568381575),(51,26757124263),(56,87149),(59,25807876639),(63,4492423663213421197),(65,66962073),(66,17555861892777),(67,105667),(68,7780090289729),(69,34290114207),(73,34288006815),(74,13766483845257),(75,51032406075),(77,104076),(81,17209720642187),(82,17556950054559),(84,8811376972209803),(86,53310635),(94,567765169850665787229218),(95,17075108172456),(97,6838846670840452),(99,44380817),(100,3027304756852862243336),(102,6674118882329),(105,6836922119429764),(106,3735817413582200452),(107,1792762621682012202116),(108,4620674419198098594),(116,4476815288858679),(118,2292093905709086808),(119,32392684174),(121,57610650204),(124,17624184462415),(128,56000555540),(132,16518481994281),(133,32260022326),(134,2165675699793579535),(135,1750639673706313776),(136,2165640515696232964),(137,6836921314907270),(138,49099411),(148,14663336674463),(155,34288806583),(157,17074701566105),(158,16386971754609),(162,93843),(166,13080635931707),(169,7472856982415944),(172,32408417937),(174,211791),(175,6520674013221508),(178,24736245896),(183,2310084218250666534042),(192,23932512403),(193,1792258112351080090756),(195,17614509248553),(196,6838640511356036),(205,3753831811553235590),(206,1173121463805031446),(207,28398206598670),(208,8743639362113),(209,19661703626254),(210,41755271),(211,8743236697113),(212,25543128206),(213,25543126158),(214,13078081645710),(215,2003119425784651268),(217,14110969353),(225,31455794829),(229,30645766788),(230,20210784423430),(231,21516454481445),(232,20217226874374),(233,10351222039006726),(234,20217230544390),(239,14786179920862793),(243,15896651830404),(244,15829951401606),(256,15967660886057),(262,7330466882428970),(269,114353),(271,8460291593560743),(281,17205419656858),(282,17625670345385),(284,6414432756597302),(286,15967659050632),(290,20492646372874),(294,31455794826),(329,114368),(332,8669607491628694),(336,34426707131),(341,310046869296559798938514302088),(351,9055671094436523),(352,3418733987786271),(353,99938913),(356,17212950555314),(357,9056771813757072),(358,17077420606),(359,21043475932690),(360,10774259678340626),(362,17075374246100),(367,32812922551),(368,16655125669522),(387,13449172698825275),(391,10911423485731878),(392,9024343482921113),(396,4151137043749097111),(397,1050361397559950229449862),(398,13081444705446),(399,8774197058561174),(400,8456771172868662),(423,25945781401),(429,8812409389675691),(433,9024343474799273),(435,26130475166268),(438,28639848101),(440,4294120618514480188),(446,4511425016226477739),(450,25550480554),(451,196383),(468,8385998045109290),(471,2180145022585570094631),(474,34284602043),(483,34288006839),(495,25549692993),(496,34405909049),(497,600638190227451559449),(498,5768587832183516713),(508,17625656949936),(511,7778343099963),(513,3811435706829984263705),(521,8989228096651447),(522,29039080084),(523,22278551144964),(524,12185933519497),(525,9024341591274132),(526,2586388569385632543254),(528,55939717),(529,32809272021),(530,1968078994472919180426),(532,15696547383940),(535,62496457),(537,2272956226127314644642),(540,2272956331818542517910),(542,59091610),(544,8671255282675350),(549,16518488334385),(550,81429),(551,17556950080699),(557,31328406153),(558,8460290119529128),(563,15970888681608),(566,6838846670838916),(567,8989152121275545),(571,2198916836179791387780),(573,8812409389681306),(589,11759150178276422),(590,11757088458443790),(591,1182827828099308136776858),(592,1108914338275098898450),(593,11759150042745870),(594,16383207118022),(595,14321487285390),(596,16383207117966),(597,16383207115918),(598,16383071587470),(604,11829591534768143),(608,14596364640900),(609,16383071298190),(612,8743636204564),(617,13449173915704887),(619,3417359195594783),(620,28491969141),(622,61923900),(632,11970670340647492),(633,11969020535539732),(634,11970670340647444),(635,2292093905168004639),(637,32805062809),(638,64072393),(639,29046966420),(640,127701),(641,6768205724679711),(642,32805062804),(643,157513921144741622433232223254),(644,25372276334671),(647,8989087428079252),(648,14645434902935071),(649,14539887831195150),(650,15899345904790),(651,7588219999861902358),(653,8328098120247),(660,15347163402375),(688,63036135),(689,8390129546748476),(690,47274312265),(693,17211867346062),(694,17484594640026),(697,295536007888346133676176406),(698,4474695597593),(712,8330916694072),(720,24204447889481),(721,24202299093072),(722,47270115416),(723,47270115408),(724,47270113360),(726,67224265),(727,59093200),(728,67224280),(729,67224272),(730,33483506383),(733,1034912703362023575055),(736,62773993),(748,2183831380850931753),(759,11407237869474308),(761,20287294825000),(781,3416945931858969),(784,8142874722520726),(785,10384342939601924),(790,2183901960995908116),(792,12426139399893524),(795,34423014075),(796,14663337460895),(797,213845),(801,4494115958587740834),(807,4494257382739767465),(808,4367733621030212258),(815,1587452561877381652),(816,2199276666274933978254),(817,17074703667368),(818,9059457384681640),(821,9856648233628182),(825,16318115456154),(827,16455554409626),(828,8847113526539938),(832,8988608013636778),(834,8953903055990840),(856,21998972981785),(859,2356399941743474734746),(862,61981379),(864,33469329055),(865,17555867665058),(869,16518620176438),(871,3752846776486359593),(872,6837541000781444),(880,50677401),(897,17212950832818),(902,8735442101279),(911,63292120),(913,131137),(933,25854794059832),(935,23666968716),(936,5851883828957705),(937,1797397603307886645895706),(944,61980324),(948,17625670340792),(949,17556533231247),(952,8811376984795789),(969,51033200700),(972,4602448016536858274),(975,26267917806702),(976,26267917806654),(977,26267917802558),(978,28398218411039),(979,1211282273565070998979737),(981,3357093232096595999),(982,17075376610004),(983,11302923857330719),(985,17626477227246),(986,17626477227198),(987,17626477223102),(988,17626476174526),(989,17557085609150),(999,2291705569792269838),(1006,8743630954527),(1007,55465276014),(1008,7154040715702963204),(1009,203559),(1010,7732335187937758230),(1011,47395918361),(1012,7298155903778819076),(1013,34274623121),(1014,7335878509758284834),(1015,99926616),(1016,14818676701934100),(1019,16244961256076),(1020,8743642776144),(1023,2996169743513440806),(1024,4476101144938629268),(1025,20217230544935),(1027,2092913033848825864),(1028,34426712763),(1029,219929),(1030,15240887951174664),(1031,4474699542047),(1034,1667891623627816517250062),(1035,10255473355320),(1036,221983),(1037,4602340263054888086),(1038,27020186634756),(1039,8743636204604),(1042,199463),(1046,166699),(1047,201515),(1049,32274470565),(1052,2962884457302622745110),(1053,203571),(1054,7473407698475140),(1056,211767),(1057,63292097),(1061,204601),(1062,211771),(1063,213819),(1065,188199),(1070,222017),(1071,3898612672292994585),(1072,43514104329),(1073,201541),(1074,203589),(1075,4403726887793812130),(1076,8812267649721498),(1078,9861879644306969),(1079,17623907652668),(1081,8736113454617),(1083,217935),(1084,195425),(1087,8743643556372),(1088,215893),(1089,34288812727),(1090,31869743317),(1091,16241463478332),(1092,7444104811786046486),(1093,7516303143849202714),(1094,7444245549811274778),(1095,6903813594526815258),(1096,7083676930625537058),(1097,1053377534131032048644),(1098,199535),(1099,8458844034624112),(1105,58548388),(1107,215929),(1108,8174891275718697),(1109,6767926818665001),(1110,17626474049183),(1113,8174203784417830),(1114,15594727956),(1115,4602449191089046690),(1117,8743629372953),(1119,17137102843545),(1120,115401),(1121,217969),(1122,25915982639152),(1124,8386962400025739),(1125,33750622348),(1126,11300861594058266),(1129,11300861057187350),(1130,2202022051672520760),(1131,34396463659),(1133,16655125669509),(1134,8989158429770905),(1135,4475093413555743),(1137,195449),(1138,6838846670842509),(1141,11266773109199385),(1142,4476739048717849),(1143,6838365632402564),(1167,30254932628),(1179,2649308772426385744410),(1180,8633458763588249),(1181,3500503851211758212),(1197,59091651),(1198,67196068),(1202,58820192),(1203,31720032396),(1204,49903267),(1206,59088495),(1207,17488091906113),(1211,8742247067905681),(1212,59091609),(1213,8328092872223),(1216,25549422222),(1218,6556962062936210),(1244,17555458440846),(1248,1108825958437523312134),(1249,3982512204321339),(1252,34290918047),(1256,81553),(1264,61972675),(1270,109196),(1274,13449172698823739),(1276,34274628767),(1278,33468273311),(1282,15693993298564),(1296,1173064704009599479321),(1297,17143544238728),(1298,34290916545),(1301,17625668504248),(1323,2309849042604114385540),(1343,25549696675),(1352,8742238196654145),(1354,46481049),(1360,20030210645),(1367,4474617616509751849),(1373,2003299470813699588),(1381,61966476),(1382,8776879538801800),(1383,3417358926372889),(1397,74373),(1400,1135437345850348567281177),(1407,17487018164289),(1413,8459665037886001),(1414,20218437193225),(1418,4582706887329611295),(1419,8949636802314815),(1428,19662508932622),(1429,1173570270384867277880),(1431,16270017083),(1432,43109365848),(1434,8326482261559),(1438,6556063871077508),(1439,8740414977567),(1441,6674126224921),(1442,4476028846138249758),(1444,12531010440324),(1450,4582213068229726239),(1451,6768202503454263),(1454,7048438648988265),(1457,8531211577296034),(1458,114340),(1459,2346201817042747686455),(1467,8742968261692),(1471,16312470165133),(1474,46481046),(1476,8949360035687976),(1482,22005416229947),(1484,8953905211867196),(1486,3826100919570059860),(1491,7473407418243204),(1493,50689719),(1497,23397530905156),(1501,25854794574392),(1503,17618139967633),(1504,8743226719769),(1506,29976777892),(1509,17131724417160),(1520,65383065),(1521,17626476934815),(1523,17626476936379),(1526,4582918421183233567),(1528,115345),(1531,4259434681573412996),(1538,31729721996),(1539,4602202074095644322),(1540,2183548465449037879),(1541,42979328574),(1542,34288793271),(1544,65631907),(1552,8465531026969),(1553,34290900673),(1554,3898613092931354137),(1556,8328098127892),(1557,13237654151786025),(1559,54345369),(1560,25303962918960),(1561,6838850027077269),(1578,23380216818196),(1579,34273579670),(1582,33200091784),(1583,17557086397166),(1584,32927468173),(1586,34418286756),(1589,17137093913748),(1590,8809174864835733),(1591,3807524265697766960),(1598,17140997254809),(1599,31319214733),(1601,896254645896069791254),(1602,8743630960184),(1612,55937177),(1616,31720020005),(1619,6891571704803900954),(1620,55465244191),(1622,8740409720346),(1623,48050824),(1624,8176613294420616),(1626,4295601049061874729),(1630,2374846651325789080742),(1632,30648126089),(1633,26218941065),(1634,8743636204600),(1639,78476),(1641,5922471102452356),(1643,99985),(1646,8400044861972),(1648,22006489970231),(1651,55936665),(1656,3418940147004976),(1659,32808217284),(1660,26267917514271),(1665,16799283110004),(1667,12185801661065),(1676,65367705),(1677,25953919129),(1679,34276210354),(1686,32808217236),(1687,4300821492955156),(1692,8777707397673111),(1693,78481),(1698,50675345),(1703,3419216906848264),(1725,4185825808144715817),(1733,56732355),(1735,16798202291368),(1745,13357531612319),(1746,8741420821203092),(1763,2292093903557392440),(1770,61953164),(1779,31721605260),(1781,20285686319620),(1782,11759152459977801),(1784,49888910),(1790,26267914632251),(1794,4620674625356528802),(1801,4401716974616345136),(1809,17615046121532),(1826,8315216172996622),(1830,8315629300930608),(1834,2301059779068472684681),(1839,5174429134292276250),(1842,4402421487757457456),(1843,11565311006345),(1886,3529349403372005657662),(1903,8736113188895),(1926,8390129546748496),(1944,15487834337940),(1946,34289608379),(1950,48053905),(1959,32805046917),(1961,26267917517371),(1983,4367980190951376034),(1987,30254925972),(2005,9859809325362184),(2009,8495335842613384),(2012,17556950860472),(2018,15966585571432),(2047,4475983136579615),(2051,16929735394966),(2067,28398218412575),(2092,14827492676496921),(2097,4263158917918775),(2110,9021856404531792),(2116,49888918),(2117,92324437),(2119,25854794034713),(2120,6836922119430797),(2121,8742592823282888),(2122,25543124622),(2123,14663329332881),(2124,31721608240),(2126,32408444612),(2127,17626474052795),(2128,16383207117454),(2129,54366862),(2130,4042275287327608890),(2131,7050021211508794),(2132,16265816644),(2133,27026076295),(2134,13353362459780),(2135,13835337804948),(2136,2347068377903649103002),(2137,41757838),(2138,65397473),(2139,9024342274187465),(2141,193345),(2142,34410422441),(2143,4476029670761226280),(2144,55932556),(2145,4439367835568378503),(2146,109201),(2147,6415121025106489),(2148,34288803526),(2149,211743),(2150,10351220562611727),(2151,59091664),(2152,66942647),(2153,51728549),(2154,32805065364),(2155,61956266),(2156,14937676148390),(2157,32274499755),(2158,199467),(2159,31858448013),(2160,28506688165),(2161,32677944036),(2162,22278554290709),(2163,22853739020),(2164,33604335282),(2165,157461),(2166,29175936695),(2167,17205419664531),(2169,32275028708),(2170,7085755747341444),(2172,8811376983487629),(2173,8178677569393288),(2174,8812409389659277),(2175,8777846443307177),(2177,17074301002407),(2178,22832767501),(2179,8742248823245992),(2181,17626477194911),(2182,8989087428081335),(2183,55939732),(2185,21043878585877),(2186,26130477267004),(2187,8985096327357593),(2188,196417),(2189,8601235772994156),(2190,1173121464878773270),(2191,193377),(2192,1107159247667671765697690),(2194,31183130637),(2195,8319481066590729),(2196,8777707397673143),(2197,8400046965308),(2198,55918233),(2199,34290893499),(2200,13081444705449),(2203,4602058582188187817),(2204,2292093903551363103),(2205,66952905),(2206,13237654829443657),(2207,65389249),(2208,19662509981206),(2209,213885),(2210,24274380306492),(2211,44648461),(2212,33468265108),(2213,4476399750772767),(2214,64072345),(2215,4476807771353143),(2216,2292129221737740344),(2217,25146769041),(2218,64072388),(2219,49114783),(2220,4151347050742367386),(2221,2292129434739424793),(2222,55915673),(2223,17144083741872),(2224,79001),(2225,4475987439157791),(2227,26267917779511),(2228,2165675699789123078),(2229,61953188),(2230,211839),(2231,196449),(2232,8740414975519),(2233,17143548969655),(2234,24266715723320),(2235,16524141221028),(2236,2165675699789123087),(2237,3418733988575288),(2238,50687647),(2239,2021313873752902159),(2240,4472889415843353),(2241,14595412521561),(2242,51304497719),(2243,26128994566715),(2244,25550483114),(2245,17626477227249),(2246,8777776389260450),(2247,8988677133927586),(2248,4494184054620508808),(2249,17626476175935),(2250,17626476176031),(2251,19662509981209),(2252,9857472863153172),(2253,220001),(2254,32805857988),(2255,34290918071),(2256,66940575),(2257,32274502889),(2258,7426232457638476860),(2259,19662509993503),(2260,54364305),(2261,32805857940),(2262,17556546614943),(2263,1163494918183321801921668),(2264,8460567150432424),(2265,34289608370),(2266,8989294401258658),(2268,19665732793887),(2269,49102489),(2271,13081847623334),(2272,22073471694875),(2273,63282830),(2274,17060085274),(2275,8777913827689634),(2276,215833),(2277,66928273),(2279,33469329049),(2280,185157),(2282,1000350921526468613207518745),(2283,51304492575),(2284,9024343210291383),(2285,56716953),(2286,1034912775658813018116),(2288,93855),(2290,3139700604296855857684),(2292,59076255),(2293,8811376986633357),(2294,34274623126),(2296,8743236710462),(2297,50672264),(2298,7335878853892539431),(2299,17623909746744),(2300,8989020060222626),(2303,4620675243831819426),(2305,26298118095422),(2306,16387099430029),(2307,33609588378),(2308,32798240409),(2309,28636689046),(2310,1173121188927124502),(2311,4476739051877944),(2312,95892),(2313,95765),(2314,59076249),(2315,34426681015),(2316,21998972203063),(2317,34288803470),(2318,2291247828820851767),(2319,28639063705),(2320,16265816596),(2321,13081847623345),(2322,19257708261896),(2323,30645766805),(2325,28639834772),(2326,40446085),(2328,25854790888985),(2329,3027449752200130366532),(2331,25146769038),(2333,8422146373936299),(2335,8743226719766),(2336,195393),(2339,25854785908249),(2341,17625670316183),(2342,24266715197488),(2343,11979542804607061),(2344,4617465615406617124),(2346,8988945424144015),(2347,32797451427),(2348,13248581618389529),(2350,17626462253239),(2351,32126883466),(2352,17625670340761),(2353,17625667169945),(2354,51304494647),(2356,28368792755),(2357,19318913398840),(2358,8950050333473947),(2363,95884),(2364,26328300023856),(2365,23380216818244),(2366,4265429346580024),(2367,19662099985433),(2369,3608801138037805592),(2370,74261),(2371,4265427729658390),(2372,25923647748156),(2373,34274623129),(2374,34290918075),(2376,24274378209340),(2377,2996167613205465097),(2378,6836920374336134),(2381,8742592823273640),(2382,5921439235773062),(2384,49102481),(2385,4620463864881197257),(2386,3418732770896904),(2388,40446097),(2389,8398297149500),(2390,4169151857939541654),(2391,24603604110),(2392,4602449116050059426),(2393,78993),(2394,8777846453801656),(2395,6942886612505222),(2396,7434745706555),(2397,66946747),(2399,49888921),(2404,7778343090235),(2406,8949636798644799),(2407,1043991537519855418902),(2408,2183055401591517705),(2410,65389264),(2411,62505679),(2412,31998451342),(2413,56966798),(2414,47270109209),(2415,51032408635),(2417,51304526398),(2418,6836922120737924),(2419,38871685),(2420,17075377129621),(2421,23038102395966),(2423,51430864984),(2424,48318100),(2425,17211468653722),(2426,32946379498),(2427,290681581417453893118873634),(2430,54626443),(2431,25147043463),(2432,26130477269564),(2434,4330505730185798208),(2436,8987298845259418),(2437,7047339814490758),(2438,13081841052814),(2440,51304526446),(2441,55465242143),(2444,17557083487415),(2445,33618519735),(2447,15696547383949),(2448,31729980037),(2449,16930540704406),(2450,17625667178168),(2451,26267917541967),(2452,13237654560997929),(2453,51304524910),(2454,3534680502528812543513),(2456,17626476148383),(2457,17061146143),(2459,15598912056),(2462,33201667738),(2463,64078549),(2464,19670831480345),(2466,26129804083772),(2467,12710232039674982),(2468,1097437019286539520254084),(2469,65352328),(2470,38401764895),(2471,2292128882443198026),(2473,31998184590),(2474,9019316715675661),(2477,12667106699409),(2478,59091573),(2479,8989158439760056),(2480,13353360624772),(2485,8670293209736358),(2486,16864778488452),(2487,31729989260),(2488,6836920373286022),(2489,33200091796),(2490,7588327066953617988),(2491,14663329329809),(2494,17556546616507),(2495,1995857725152438591620),(2499,50615578143),(2500,4186426006747558548),(2502,4474473593466399),(2504,14537478889829919),(2507,34410429609),(2508,17211460253338),(2510,1807455655720794354397269),(2512,17549017048218),(2513,13238067549745208),(2514,8740416812575),(2516,2291808919853232183),(2517,6677213244959),(2518,2365785584796439774370),(2520,109210),(2522,62496391),(2523,9024343213699241),(2524,3418733584072218),(2526,47270111824),(2527,33483489975),(2528,40441989),(2530,8328098115097),(2531,34288812731),(2532,34288796347),(2533,33483489982),(2534,17626476176062),(2535,92324377),(2536,19662099984910),(2537,109243),(2538,6673313575444),(2539,4475093415652895),(2542,17143949522615),(2543,16383071587487),(2544,43114330139),(2549,34275423922),(2550,3417358926102041),(2551,2292093903012917303),(2552,4476745896717849),(2555,8330916687892),(2556,4476807367376410),(2557,34288812751),(2558,8740407098905),(2559,9059665564516539),(2560,23450417674300),(2561,95897),(2562,8743636201492),(2563,9857680237408788),(2564,19323208351257),(2565,17479212528247),(2566,17615852960293),(2567,31719973413),(2569,47276933720),(2570,27017947271),(2571,8326479900180),(2573,29493690908185),(2575,34290918081),(2576,27833745050),(2577,67224209),(2578,34284602015),(2581,8989090389262523),(2582,529875341137308364835844),(2583,2292093904229543992),(2584,81556),(2585,49888915),(2588,8740415765559),(2589,13766481484425),(2590,7332188635868808),(2592,25550470798),(2593,33750622404),(2595,47270115353),(2596,26128994564155),(2597,31998155911),(2599,6836920374337156),(2600,2365785303046307806370),(2601,81548),(2602,7083486392946823),(2603,55911045),(2604,29046938245),(2606,42966744120),(2608,54366897),(2610,9023791707545769),(2612,17556950054583),(2613,49096844),(2614,26146317842492),(2616,15966585308808),(2618,26130475169852),(2619,67224277),(2620,16318107055770),(2621,55932569),(2622,13766481745545),(2623,11704359483916),(2624,9023158443348540),(2625,34404386956),(2626,31853726340),(2627,6697148184820784),(2628,65874060),(2629,6203733590430247),(2630,17623369205864),(2631,16241434845221),(2632,8601641915870372),(2633,34405959820),(2634,12426134022531080),(2635,47270109257),(2636,9024343484254936),(2637,25953923217),(2638,27832184479),(2639,603190032627275759820555400),(2640,11758256689549838),(2643,14663737762980),(2645,67224217),(2646,8668024525903510),(2647,185127),(2649,1211226879289382419394722),(2650,17557085577895),(2651,8809174870084250),(2652,20217629527567),(2653,20218434833926),(2654,20217226874383),(2656,3500680253165605508),(2657,20218434833935),(2658,6489131755068493864),(2659,26745580834855),(2662,4602519490029769378),(2663,25923647756380),(2664,4476743355236923),(2665,1071570772190887427606),(2667,4582212391654687295),(2668,17071109663),(2669,3826102565609973824),(2670,25147043494),(2671,12955629018979905),(2672,4474699529753),(2673,2273100658525699920039),(2674,26746785123855),(2675,2291984841444441622),(2676,3031776884938793496),(2677,15829951401609),(2679,16378902418055),(2680,16036109831814),(2681,59093199),(2682,9059457927827623),(2683,15349182973993),(2684,3717731402918428687),(2685,34290130107),(2686,26198391443512),(2687,49099404),(2688,34290114235),(2689,25952349841),(2690,55915125),(2691,30645766793),(2692,61164169),(2693,19662107328025),(2695,34290900667),(2696,30645766797),(2697,31316855437),(2698,34276210329),(2699,14539888233579039),(2700,7048441742037636),(2701,12804818029197),(2703,31853726349),(2704,52784793),(2705,4265288415329817),(2707,109215),(2709,25952349872),(2710,15421669438041),(2711,8671741968487078),(2713,7778343100475),(2714,17626462190652),(2715,17615853013034),(2716,15192074811),(2717,8177645701632135),(2718,92324432),(2719,17553716247736),(2720,66974433),(2721,8986470982169741),(2723,9023439091300913),(2724,8741901857540244),(2725,30784706186),(2726,8316176096614425),(2727,33350342356),(2728,5921439236297348),(2729,8177644760814215),(2730,17488500085946),(2731,14937676148402),(2732,3825467605035296825),(2733,25953136823),(2734,50691241),(2735,8177644760797319),(2736,34275423914),(2737,8390115428980815),(2738,8736113454640),(2739,4476030498768777392),(2740,31858448010),(2741,17616926754872),(2742,34157218490),(2743,8742248280051849),(2744,4476745898278425),(2745,17074704208552),(2748,8668436978551961),(2753,2180901626505864466473),(2756,8323796319769),(2759,12428826978315801),(2760,8742042127143080),(2761,997783795896049221142),(2762,8671741968469127),(2763,2722084898887963251206),(2764,19493323295),(2765,13378461434423868),(2766,8742039296493716),(2767,21998972465193),(2768,60141781),(2769,2182033472508149274),(2770,8742248823246024),(2772,13237654554444343),(2773,34284612289),(2775,4476741737528857),(2776,17614213505579),(2777,34426707127),(2778,4349860167108878505),(2779,2346201816080003907097),(2780,17556547420862),(2782,34426708663),(2783,34291178679),(2785,33737496202),(2786,8354461990884038),(2787,2292090394560708118),(2788,49114793),(2789,14522127028359),(2790,16792699097748),(2792,7470651114056232),(2793,13237654147853849),(2794,6674528890393),(2795,26267917517343),(2796,9019316173556233),(2797,13237654560993321),(2798,14868009003144),(2799,18973426985476),(2800,2292093693768267320),(2801,8495814055645838),(2802,48053913),(2803,54357663),(2804,4263983551901215),(2805,984109663875323186975876),(2806,19662106279438),(2811,66970337),(2812,34291180215),(2813,92324440),(2815,95889),(2817,17211874989755),(2818,1182828026610087633712802),(2819,4261783857282585),(2820,26128992731707),(2822,55939737),(2823,45665790484),(2824,92336737),(2826,17548210688662),(2827,4602484373706075810),(2828,115413),(2831,25545963059),(2832,2310120247047280744077),(2834,3826100923738925065),(2835,16799417837709),(2836,17626476960958),(2837,16106311734922),(2838,4475983137628191),(2844,17623906076732),(2845,2292129427896170521),(2846,4476807771352601),(2849,50675353),(2851,25146769049),(2852,65352342),(2853,65355417),(2856,59089049),(2857,66928281),(2860,2039044390767062559),(2863,67236577)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33709,get4 s33709 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33709 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5df4e073c28e05067c79e067514336a914100ecf7e4be402b00a8039091caa609145573508d3a352810e2f0446f11b85555b1ca968ea56234b49865573c46ea4f4a1325a8a1152bcb1a6044f4f3de8f4d4fdca5a52b48072a588054facbd68bf4a231d58a21368c376368536b0059491432e1ea2354e3333c96c6b024c97588873a573484724a90c916cc7a289841af97281ad0c0ce32211425b16c8301025c25a025470f1c393e911dcb922ed9945119c46611d8c964fd495b206881e256532b4caa3fd434c73a0ce45bf1e194fe16f43bb0a583ba19142df33c82de2f045bf16f8786a6e936a0f28312169a9ba1e183724344247091809511eceb611e59d779a99d35f9a9f53a1c7463a141af0c2879206b58bf35298bd06bc46606b493f33c893d672ce6a8e38cf297959c719bab3d66cce6e1a48ed91d7c75e7d259a30369a9d664cce63475973043a89d65bcd76763593764d85f1659e38ea59594b1d1874a5a859474ed881e9ef810d3f6c4e66ed4d2f34a8d2e3f640e709f80e60b65613196961164de49e17b592734997b911bc3720db846d647e80227a443f2fb843d646ca7e43848db1ea990ea19810e236590f1ea811606e8a660d558cf72c9dda2779ded613d84e8d658c73ed8f71613c79a299a619088cc1e088516f1a48f7a3b48c7a323916e8daa63560fe28aafd57e7357810e8c757d304ba4825ca57cf0eda369438c65a935a80d3ccc6923cc501b098a9cd064c192036901a43857af09f82d9434ccf24348bc15dfc69688b572f2c08b061c4463f1db863d1a6c69a3e087765df417b1cf872605e57273459efd5c5e23ead456a72fe8c0e3b6569f3de97cd256c95a0435693266ab69289c96a28956633998f7511dc47ea5b8475584c7462a287ceb1e8ace59855e78f68a6699855db382a30d568d132afd558b8a9805905eceeab1d8b162a296eeafda3e244c91363938e568b6a2863d1a8ea2f68cd205e4e878b3865a93c4c433108e867b784ea6f74e8713884e67124c437169f0a137a0c121cc8723108e854fac7564fa41932a480da06454d70db8372a389152488548f9499af1522c3e67d054836de9eee105a0cd519d3c60f683e2519544f513948213184ca7145483709a021513deea7ac84d26f9543f7599d061279d91106c41a51384ae50f544f5139ed91b0c6c29ad547f1aaaa3d516c3f251654770288c22a1654676d084ae6c9545b2f9a971514ca3a28f8c4946bd1ae809a6aa70a51af46b9fca1349c15513c41a1289ea150fdfba127a011509d42612b84c674f542773884a27375423752849e75d541ba9b941aad8a025506e81a1289eb5252c81a207894a043510f443941a50884a21359e89508deaa12f9e71506d10ea0784e27265403500941a70684d670f541b13a84d280054037fe9c2e136a0614ffc5b28774c7f3518c7e37b53f73208bc14fbc142b1553df0dd93b54f3d3ce7ae9f9a1279ff94f3d3ce7de84c679d53cf12b84a27a553cb7949e561289e5d4f1d3c67c9849e7cd53c713184ae7c853b7354810e5b153b30f480b662e53af05096794eac0e277148db06988d94e9c0e2757539fae18b0d4e5c2ee72fa6994e3de2e784888678745ab2e185a94e0c60a768537b0bf8715356cd5a39ea9f5459d37a4599d194ded37a77083de73e537b0f983fa739537777082a26b5531717b930a0c7802e5a4429b0a6ac3e4c586de750536f1ab86aa04a536b16983c618e4e0716d8e054d8cb5e2d98aae3e9471f3c1871d4d6cb1a3ba86763908e1294497754d3c7d242a90b64d1e2da8cda4054d0c55254246574cda18e19b8656580519b0bb873a46687cd4cfcab63998f7a951533b0a4879e06b50431e690414cdd336576a18e57953374cd96f619a972d4cdc65a863970d3dacf7636d8f694cccc066608902870a1a611488d516ec5ba3814cbb2fe845232e532f2ad88c94cacefe3c0a31ea285317b0f9d9d14ec3720dd85394bacc222f59381389d2ea6c44bf72a88bf63898ecd30dc2ee30d531343c8f21378d10a2fd8de14c3cf8ea554bf72fd8bf28ce402300881214c1cbca334a68e31952fb3998aae7dc8bf23b752eb7d68416797419f0a4819e0d64d8b1e481ad079cefa1cf87ce8a881e642d4d7f35f8d723629a7d35fda8e35f9a79327c6ba32752e34608fa14b5c60a08552c341999214acc4da69448ab2bd89ca87088aa24652ab0dd89d22738cea3018bc1498c67e425904d0fac3ea182922b3099005418d06241da22547fca4628c88d224188d545ec15e45e51f72f583e63088c69463c3e20d7517b2bf832545cc5da0c951432ffa1e543dd0f666384be65b50f713884ae67550eb64382a263150cb309a9864298d3542bd0ae43290ea13584aa70150eb70484a271350cb42b84da12984d27f050af42b90ca6ff84be70750cb13a84c27df50af7089f8e12ea019428c9ca2c3506f0cf91312f7d14e8e4a4b11bfc7d688c8f451bec6fe1be49732f7888a43290f625c50430c2a741) (ReplayFast.packedGroup 6 0x2c343471d58eea2c6827239689c22c98346283631f334a5ed8c5ce121e94def3a9a8e930fcc3e37b594f29c80594d1c50a14d8de53a9d1c24d191d12b9c24e9164a7700598b124cc2ee1d28eea3a9434709c89c20bb8a762158a2e2b9902624c83453efcfbe47057cf1f48f5f42a8f5e865a2da2b48ace653498706889853d8d66606395a5250c6ba38aa76d1bacf7a39986ba0cd8caa8c58e2a9af9c0a3d897cd09ac6ea286826a25087a5891ca72a6d620339999d238799d5803ce0a1e953971d3939560fcb12344a522845516f2c5983d1e9cb161e950f33de869239f916e925a00d357e246357810d3f7d0f296f47a73f7a8910cdcf7a11a431b1e9a57d078c73619787cd077c016536419715e816e26a81de07881960cd831a093a2018bfc7a64c062cb15b969189bc7a289b628b1eaa67a8ca50f343ca88d378c0e2791453b353877e14e8f8a353877e9e68de24ca4d871df8d863538539337ccde98c4d5f357ab6589adf760f89b991f1c73a1f161e38788059899c7565275d5f19895155f3d7ce75762471e8932988cce122c69776471a891281d62e2816227803a9823b257d388997d1219cb2e219622f0958059889cb1a01662233ba8f45884cefa1bb486726588653a9d0d26548a22470909e3a9620308ba89d87bd6323e49635878ca9a84661df470812d510cb2651061c77648e8e761618f016a18708190fd455c29e45586625e661770a89ac958ed63a7f256cf6b29d861059ce1281ca065b3979d82ad6ae55b5a872729a855abe0aa5334a0728196ad85ce2867f2613714aa881595ca8e595470f1c3a6815abd6ae5a5611b82c90b2670610f1d0ab450cecd1215698160ce8ad28e0610719794ad840e6ba01660f79209815582c74a582536b4da94b983bd5ca005966d830c73eaf050d309890d182ee04601660ab1d59535828cb26396a65a8c2604729e8e12647cb1a64760134559335800e1122908b5d7f2cb1aacd5abf96d8b5d6adcb1aa365ab36af9ab60f99ab17f1c0e26b65fc356080da52e5b8f2c68e1229e9b8d41ee78241e4de328f8de17efc07a23140bb04aa53a2ad80ba2315fbb16d87117e4c2f29365f7b2fb9f7906cc4f6256837613c81b14bac0a64ba5d4b8fc9d497dee3f27de5c4b29382d512cdede71284b27ef5f8f8a39bb5089c166089a6c1730dcc27a69b42105a0157e1cbfa10c8396006808aaeea9e1586ccd234c4be72f996197dee99a3d95f7302ca1857d1caa22ada1c17cee89626f5f2714184feb144cbb30e8cb9684c60a68450eb43a9a217c8c1ca01baa31367cd9e8164fff7e6a06212d9eb93a8cea23ff9f413a8df220f88ea27ae5f236bc83de6d55eff2238be97aadee612d9fc56dbdeaa6db5eb338785556dbe0aa2249b6d7aac8862229b7179cde728305ea36bc9b7612d9b2d789de2682d5e8f7a39ede6bc84227ae5e8f7a3840e1049b717a3e05e1059b557a2dfb67b484b68275e571778329389de563895e737b784b67ef5e5779583e60ff9af1723dc8612d9c8d795dede6dc83e27d65e4f0f88845789dfba12d9ed977fc88e4fa48a70db88a55b0d7da5b05df7972a16576bdcea71b9de24fa9d1d0d6e5ca0d65d6b1c18e021705a8f6a38481669c0766694ecb4778645053c14e031c1be3b280c5759e13eae18f6d757ca3a28f9d4b312a75945ed17a63a5cdf53e94aa0369571709ccd22114ecb02f81bd3acc3c6709463730e8eca3ac41cf02d806e0738635730dcc26bc841e7b75cc310284066dc5cbf73a91f71339de52facbea01a882e8e891f5726c6fa4e75c930dd8cf2ae15c7f01b81ca0af5c5b1399c556f5cbea01a83e2028888a6f5a975714ccea8d1435f01a835d713c00220b48bf22193e9229cc0e4ed43ef0fb83a118dc2be04888a622f8635709c28a0115c2313b9f5d707cd6aa625c134fa9f5d701cc066604eb33aca9c56ffe0ae6de9f5e0d9a0cd352cd4a2275be701baaa16f2c3e27d75bc70988676ae35b93196a9c169bd53a03694ed41cc74241c56ab1549501434c2ee434563b384a9f9582c73e53255c369b94a1325cc9657094ca1cf94e5570da6e5704c9758296aa58a874a0368c95582da6e58e87565825b872f2a2d16e0cb8a0e15b5b2e3a1c56c9ccfa3c457eb0389e3d5f7d7de38497e96c3c0e27795aff239815ab15972d6a7dc2e7ae84b27e64fdb7798fda73a5a9b70b9eba139a0616a3c06e9a45a87442999169fc3ee79b48833a0888169ec75a9fc5a6f53c80da5555a6b1fa9df1429c55280944cb7fe84ca7ae5073099867641c87cd362c30a3624d3330983a24298d31677c01e6774a273498a25693dd1a0f89ce5691c8565635a1715695b567ee3ea41547cb615a1761f2518b1579189677c8ea41e518b19c918a99459db5c98911651ce4a19798674628e99604c26641c49af1ce89ad49cc6ae49c48ef25288ed327ce2a327577f3c3ac05195c7b21954973015897140dce7e40d463329386314bec52292a447720684751ddc776)) (q (ReplayFast.packedGroup 6 0xa9a2aa382803e4ad947a6c58a6e155a7a64f545571ca87a50a9c2a604385560a98bae2e48d1e35e42a766b928266b897e00f86223e88bae2e48d1e2ed803e38d810e2058ba200d93c225d8cb61fca10a83ca0fe20782a6518942e277888e7359b9a08ea6150a9cc520a9481f00f912e52147f3344928d188cbae2e4897e347803e4f0a5762578622344948651793d29de8ef61caa17244d46232c5803e188948651793d244ba77a3bd9311188c03e4a68b162a18b4644da28696f9249155c98a354447725eaca1010c686170403f66b804200f810e2da9281010c03e01087f2155925a188847648745574a9803e01087f20438bb62ef8b923de98be1558f06b148732496924aaea968648e915a48746232a2874aa0d984247b8f46348894a256895e05d906e2d44043188920d00fcbae2e48d1e1fc907e0098b925c583961ae803e496872e6c3403f0098b920e58d7a0438b3220789ce010803e00d967a1bea40eae4a5769088fae17490515c5cbae2e48d1e41fa2d62eb8b923478d7a009804200f803659ea40e95d8fae4ebe03a8098adb1389eb51fcc7f20098b922b685660e54adb1fc8ada4eba40e2e48bae8bb53af0438816206a13a36ba4092b6c816009881e2eb8b9215983962b68d1e37289151fcd3ae009804200f80361fc967a86b47f31fc8f82205810e4eba13a89f87628e047f35c587621fc57174eb8026010803e2e4803659e910e20086ba0e553af2eb8b9225f8d1d188c6226674adb4b3a40e6f3462325fa8061af810e2eb8b9234793c2257881664c8abea79802600d80424eb8b3263e97162b683160b2a6e64c5aa1266186223eb9a361cc928201692a648e8a722c4a4395c5cbae2e48d1e043984641f810e2cc98fa009823a9a59316661a131437c72eab2507f4a3855a49650538019ff680ba03a1818d120854fd392090de7e584be80e497f043897e354cd522524e5f1d0a9a5394c16e26781368f2832923aca865c5ac2108ac22a08e802a9b8a9fd216ce2a5a985fd18bc32aa0a9eb10fbc7868c4436b8baabf50d8c6a21e8820f0eba1b239f868a327856a23a85ae898420b01f88d9027c3620da861d013c09e082804e27082660838fd23fe905202790820608e52444862e21683ed394d07e4148e52397859e0fb861d49dc2562a999321ab999e370a8b220582d249da76131cc2f2a10810e31c64471a4878691187bd16fc69216985f21e185beaab96a592bc786220a2b17c8c38e7c864ab44e914e44da28644ca2da9ce64a715c876e8e0649fa1981a66f8649747380a90c1d5d60d282920a28305924c5fea8499b17acc1720894943384a7e111acf7a11a889e2509eb1922c72643464870f79f5991dc2921dc8355696e312169869291d519b2c587264664d571ae8e66880a9f63558b8e0e395cd321c6ba32150dbaebaae24798e0a8e490da696523f48fa19d049c79a049502b21589622a0826240aa92d920d0de12884d67fa5f6f22888b229a5e93b1c9f6e7c684be7a45f6f12b84e27fa5b8b7db83e26e25c8312f9c816e8dba213884de6f05ba36e884ea73f647b2398919442c7ea442a47391c84c6a47647373884d673f646b13aa03972fdbae6ed84c66e8510b72f96ad23ad7e623a4cdf2cd9a864428b0a3378d1d8efc5d68ef645f331812a10164538a3a8fe7e3640f13e84f625664073ba916d65cc5da0ee41a306899718ffd5268ff94d9900c95e20e63ff551a66656b63fb2b39a793f0d4fe3f0635f28080593f0ceb28d7420f083820a3f063cb081a3c96c8db228ae47831e0a57d8fdc76e99157af03eaa7503cc0f25eb63eb17f81f617c63df525950e54294c245d94ed198c67a198952d8f3e8761515b977c4a0861039b950b6ca3a29882d96c8c23e210a82a8565a7f1d699895b3ddde3639de1471d1c6aed44075b384066b0841e73e43db0f6a3ceaec9a7d0f6e3ce6c183da6c863cf6d4abb27ad49eb29f89e96b5ce423ba8e12a679775101d6ce10284066b563c72a28262a4aa88d8efc5d28d563ab3889e698e9c0220b563a31a1a4b989ecc529ba913918fc28218f402300b802189bce4a89e424309082ca01d807217f61371d886b28dfa3120f2851e9ee851a124895a8c65f870de836e64d4c4f313a7117c8ce2a17f5c7f3238c15707c37a92b555f5ae955d6bfc37a2e5836e2ee8e3617c5a6b272a40d1b6e1a61b656af69a9d75049c12684d93f123ac78e89b463758296ad110c8ea6bf41cf11081cd111c44618d5307307930514ec57614e515719b91556f9ea127e159cb2f29c1d284cd26284410b606810910ec43a7c859a710b99a5070c1c26f9580b05b9809118c46271f4633296863111dcbbe11d547729299c94c5e4224c541932a48191330c95a33053cb0ff94754c1cd6a4c153c74f193c9321ce063218ed9069c1ba04381a53c3cf0e9cc639b3a7aad26f363831fb87fa1ac8fa18deddb2775861274757cf1d297cd8dbc0e277e4f5f1d28f5d8cae5de9324a0f0569b26) (ReplayFast.packedGroup 6 0x5378d96483894255243473848eea8ad82168769176552418f062918255fa27e56c8e424a1897a56388560b994de0d1818e55282fe908820621e805aaaea7ee19e9505063ca961ca875668e818d0d1ca961db8762085954a9c6866a1ca86c10b9e8620d8a8a50b4c23a072817266741cb0c78b0a0ca8ab237086ae47282d1063ce422c9818a09899f2479897a6918a2d062d5a6062818e08581ca1a6a4a5072d5a6062818e4bb8215063d5a6063872aaff981d063c38a5ba818a06396660728d06602abfe05b98a260781365658fee208988a2a4862662c9df23e098b60d182e5189c18a0639666392866a2c88625072c38a5ba818aaff816e607832a3bd874e08181ca62d861e62c99ba189d3da629461f3e0aa69072c18a3cda3ae07291e262ca286280a8ea2c698a50e2da8a06243631de90510b9ca02629419f08b81a64a9418b616818a585975e06796ea0b9946e0d8838a607873a1c88aea59980fe1629dbe80287a262d438b0b983621a4985a06296161e1a312868a9ba3eb84ee1cba0250d8d85a06296165d7819e5ba82e662c86720d89666a7091da607a1a262d4363616818a5d798b219c961606796ea0b9ab321a3858a7fea0061c88fb2868981d062c19e5ba985a29d8f620b98e6e616ab92607872206796ea0bb873a0eb868a0a2946e434a32e153902240c95a642791f20d898b63868efa884858e3d184860ee8d2214f912e068818a0e2a399067c2e60bc819e56942e70b996ea0bca56656942e70859622616966619695e2616966619682720b998b6396872ea7342e7616967a15482fe196874251a94723c187961c4858ea2e865a09c874242a90b286590828e4965293f861e18982ea0b98c2a0298a16a5e82aeacb82b559ed85a1b5865a1d0a3021f598b6604879662caac2399a9f61cb84fa802562369d95a503fd99e1af80fd1b2c23a37098d609f86ca0b2999e01b8d79089c17208955cf667823a3eb82760c7ac929a58b0a01b91c9522d25a3b654876489486128849e65f548767a84ae65d547b7d49b6a824836682654774f09cbe75d9ce286f9475010c2fe0bd804151dc4ae74f54630c5a1f9517dbae1359bc150bdfc254253f712f9f814f9c5ea303aa0e0b253d70598eb14f4c1fe1c093094f0e4727799cea1339d754efccf62eb464b39b8fe21924027009a6ed08ac02608a462f009862d16fc02616f537f009a4ad0c1c0260c15353009a1214cec02684b532b0099b2106bc02606b4d570098d553f0c0263f041ab00981a94c9c02660350f300990f11bac0261ba4c870098c854c4c026889453b0098539219c026219419700981954b2c0267de52bf0099d49089c0260894eb30098eb14adc0267244ecb0098ec94a9c02677d435b00983594a6c026659493f009893d4a3c02667642df00982dd119c0261194e330098e314a0c02651d4f330098f3149dc0265c9525b009a38d492c0264ce4d8b0098d8948ec026702521f00993293d3c0263d3520f0099b4511bc02611b51df009a5c9368c02636840ff00980fd237c02623751cb00993f546ec02658851b7009abd5456c026b0b512f009a52935bc02635b507f00995cd41bc026890484b0098849414c0264724fe300991dd061c02606142530098251328c0263284fdb009a56135ec0269b04d5300991b9347c0268c64cf3009a2b132dc0268fc4bdf009a3692f0c0268564bbf0098cf12ebc0262f0404700980451b0da621f89a1d072ce8a009a5660be816e0caabfe5f88572188a39a06585de3e88801071c1c6859418f1ab823a0b2818e072999d063c0261b0999e49d9a3637080fe2eb818e2edea3e86b4baf17fab3aaa793ee443418f0638b8a4fba935063c18ea884ba31388ba26d883de6c64ba310383e27d24b932e49f0a12b9fdd2e4c4e212f9e852dacb6a10494892dade5e0fe9eb9296e05e9219edd1dddb961dd84121059b651dde4a27b343131dd8fa1054c4e213a9bd102fc0262968a4e02f831205480452cce60a5584a9f84f8e663ed4a1b2af8ed9273ca4a295a1f925fc16605c897d262cd8e73e497f009a5ca8444977109aa21252c94a7bb9bea13a9f19252c94a716a0d5252c4e2252495b0558321252c4de717481f022807e206dba23f6471f0dd837a0bf871d205cb160ce855a286821d1fccf0660846230dd836e3a745573f891e5082e8a6082a8610a9c04e594411f1379e85043e9226c791b60e5403f2a282621d0865aa0482b500dc7261e940272e48ba20a9803e6c58a9e25f8cb61fc8816043a352673802600d811e2908556188881a8599e3a7859ade22393e60059325206c97e1fc8816043a3521558bae2e48d1e41f9d9613d8de11fcc2a600f92b6155810e2068fb68648fa9155c5560a992b64b2455718882a620599321fc8a868aaa7a638285564af47f31888a860a99b1629087f2205a2aa382855644e914e847881e2f78a3e9e9937e8fd9351207c2a66c58a9e1888a86205a2aa9e98e0a15593bd1fcec22188c816))) (q (q (ReplayFast.packedGroup 6 0x99f8059368e862867820682e41d31cb8eea52e94921d2abae3eea27207491e22b4949a427a2863c9ab9212a86ee5274cf3268aca25f894a130ae0121958c2a4cd4c3f6488c3e12884be67f4c3f67a84aa6944c2b455963528ac9422448d1a86f8cf21698a29250d5a605647173a78dc64b344e7a63915d03dc0f69908045133cbba400449f03480450f2deba81a8dd23719e8e817a0622da84e66839c2d0c9c9a285a908638f8aaa5f8812a0c98a9a870a5fa0f28a3e2458172a8faa26244a8862c1849eadca0023f084ce1c58883636a4211c5d67a2819479133c9a28008e3e28fab722a68aaa0c9a1c2245aa3e2448b06a21aa2605ca16a42197e204aa5fa0f28d6613384ee1418716377967a281962281444cf250851e1c58a0630a449f2a68aaa87089a2245aa3ea89817297e836e2908a3a4d1849e034852e13f8941127d61e35e43cb0db8a4228e96161b485c62458172a8faa260118eb20349346548432738f8a9a2aa8a4228f908685a89a2359849e0f282fe0c9837612384ce1b495e21e1972e193907a05c8eb1133cd66268a16a421849e0f28326123837638f8a3a2aa97e204a8a4222084ce570a42258780d213b85161ef44cf2908a3a908848e0dd82fe093822e58780d213b85160f384ce49d8f0a7ee4883268a16a4218e3e5f88a3a359849e0f282fe0c984920dd8aaa04a8a3e2cb852a14684f622095c21338d1a93b88fe2d9997a41b48830c9852213d87bd0c9cd66268a16a421849e0f28e3e2aa97e204a8a9a2908a3a59b9afe2208e9e0bf8326677907a5878b021c584fe14280d1220c16685a908635989a212783ca59b82fe38f8a9a2d9831e2208dc63ff96226bfa5fe587488385a908635989a212783ca59b82fe38f8a422cb910e4f38d1a34588fe1e194fe220906d127e3d2a189abea29a0022d9807e368850a4f343cb38f8aaa2a689a24a381720f2a2d60e1815a2e297ed0f2d28e05990865f88e3e2aa967a04a89a2ab483ca6bc9b2e1279b423718b650f2d28e059aad238f8aaa85a90865f8967a30f812a5708c963e195ca1549cc27a6a90eac894660f287ad3e1d0865f88e3e2aaa16a59e8c3e04a8f854a3e16a42197e238f8aaa59e8c3e04a8a9a26899de8e68efe3e1cdc636f94825724eff246815a4b34c3f38f8aaa2a68a3e421a16a2688d4e3e1a78eade8f661b48b022c28efe41ea9226bf817216aa6da4a34c3b30e8c3d4f3c6d258893cd245e1a62488916a428b069e04fff3ff971679d84e27ea571712b84be7b256eb1c19b255a9c05a3d8ac12554567b1cb96731ca953559bc3ee1b444b743d992269484b665f566764099aa4fa9a49588d336195a012588565b05c81420dd96161b4a1ea3f888c6956883e4ada1f1594d9b666f8f1e66a5633665998e3c7997d588d15687b48ef850802223b561f093822e01156170a286d1573daf62da95ce2e883fe1089e59578c5a61b455cf2e89af66bb83fa6b855a7169972d133d5ce13395a66ba44cf13384d66bc55cf6d39afa1319b75572d4f252594c2542950e436aba2ab855a71389b41336c6be4a641333368132122558f0158779548ca3e9b553bf28c9c4930ccc324ef54b71cb99c551cc5a61a385ed51bce6e286546b750860a75153f73808f114b2cf7a48e4da73698dba4b2453f068853d4f2cb3221792ef4a195654b9ccb6a7d5287558896a55651db7409cf27189ac225c9cf5456db3e7cc9fe27bf9fd514fc3ae15a853d44bcdc636fa4c537bcb161d28ded40bcee64564a9f2a7a6f93fbce5a4064f632c6a2293d3cd4e3d34deba828059370ce568c74d972a1a40530acc2a365a02a1289fcd365c4d64fd4c2b8279fb612aa0092c9c49a0c283592a4da6663d84d26824a773798dea32a8fa9250e90a0e58bfa379493336f8dc63b4487b3ea91ad1decbd22218c1e8ee46c32f4888e4f2461f26fa095067c61e06795c91a6c2f225f8321187c61e58c872e18796321a6818a52d816e1de965a1b0a11644da28644c909a2c582ee1ce8ef626b86ee3cb854e1218d0642b477b86294b51a6c61e58c832e1a69672aa0a0ed187d4b65f8869a59c818a21e961e1de82161d38ef61ca94b605b93da0ca965a0819a5e187966d21eebfe52d477b1a1aa0652d47575a98e2a17c469b06795ca1a6818a52d8b169d286c3aff961d1a6cf362cf8361189c22e069419f4b982f2a29a8622b9816606745bf1a48e6e16985f617c808a16f4363063818a0d897e215545970de836e08e86be17b45574a1869a56d8626280805a5598aae4d88b62908855608586921e1ab9216587bd155c20652d8a7e155a309189d5b64a195665528efa1c98626085869ab1e94b51a6d5cea554627189a42a52d462755995b6280805a0e2a3d2537438b2c6872624c4363063818a3e9a8460d841c72d88b6629081c6a2943633e9956656d95b209d8e4252d867656c9522a3b8347a18902e016418f06297e256d818e0b494b5063c18a89f95b24a1818e8678b5e0168346) (ReplayFast.packedGroup 6 0x51e9e89032dc8a72384e20324243789824212f84e27a042437f684ae7c040770f184ee8b585060f4944a1f980760f1850213b856615c85761faa1a632e842241c82420e58b860b6843aa758aba20a85d20c442db14085060b698ba658a6a6a5a89bea21442386999a66c397ea8db93a67f180e271d9e121b7843d0f4c0760f1850214184ee159857215d87e61fa83d28698fa210899a66c397ea8db93a67f19baa0389c7678486de63f843f78b813241690c1108d0722af82426f9839651b8a1a2e193b10f4c3c613ba2d5072dae612f9af9032dc8272240770f184ee8b5856615d8f9a4608cc6141a5ae1fa87e60f18f8e01d8b3e063850213b85728699be2565897663084b22e18b8e0f480ca07284220389e2d108ccc65a2a36e7f193aa0389c767908f1a0cca24e1088e8e5619a7a5c341cb3318b2e2b18b5621c8d12694407713b857201d92ce683806e07240776698076072443b10eaa3201d92cd0c4c63e0c440730ca80720c843c713b843e0f19c06914407301c8bc10f1c5762b083c610f850213b8372159857215d87e61fa92727759f8e76c9ace30183965739b5a0069cb20b283d20a897564c9949289994bd10fc566a8f83c614185761fa993e76c9dea64e9cea242890e7779dda10f9de28818eb68d18ce251885fd10fc06a10487790f1c7ea15996aea8f843e0dc817235ea42200b83c64c2443f13b85665abaa3e5889a0e4f3850615c85764de890a24396ea033932e10f857e5be819e54180da55f56fb5be84ae7408d7673d56fb7588d76755537b15984eea7a82065abaa3e5889a0e4f38d0615c85761f987ea095890e5ba9b5a3d6a922242937a2338ee6b1299ba50b56eb5ab807e4f5c3724f556af13b8566914966f5738329588c4ee15987ea59b8aba5aba4526f996215abc7ea59ba1560dc822559bc4ee8f99c0610ea451585c22658556238699c0665855cf301a44d49ce4760d5828e0f44c5b1059b2915fe24a7569bbe12baa3e73e44b30dc80824f542d37e9a05e12e84ae70eaa3e7b1420305991825f88376080a1be13d890a15984ee908aca22d7812a28e8a42034961d080c5660b4820212c97e213b84f646083761fa816605c812a15f8fe2a568a4a29796220348bc115fd7e2460812a0dd816605c93160c5961eae5962112ccf8e5f8809613b87e60dd869a1fa91822cf818e3b98b0a3e1831e15f8206b0c82d23a28cc604aaab2573971217c8e0a12c8b1a31642031f983761a687ea46080962cf8f8e06397e23a28b2e15984ee33182022a692f248fa19e04a831623c890657390a28ce8ee63e18e0a15f9dc212cce8a5a28c5294196fa8ad9745080c4fa1fa91820258b3e3e3818e5f88e8a33184f613b84b259b831e58882063e1857e17c8e8a3318e0a49c812a8c195ce5c48e9a77091a2080973959bc2fe0c5966d588c37605981724608b2e0c78b0e8f58442b288b5e07d812a28e8a4212744b368a9a2e35a9a25054c1526a6411f12c811e12e96215a9de7670084de7e6566faa4838558ddfe683484ae7c5562312b9bdd585cbc20c84b932e49e7125cdc3e7109b9e70c9aae25c9c35054c15270f84de7b255e312f9c5d572dc0212b9bd1569e4521ad8819557c4f21fd552313b95cd047c11e70354ff12f9e51522c4ae7f4547b51e84be12b9ef151ede7e1389fcd519c06e01f82c94ffe02691a9c29476d1da73f53e78b5a28e51d8dc64ae53cf6b184ae6b0535b1d187d642a90b68b6a336a09a2cd318ca8a318a79d4d1ddf279184e27425337382900d4a3c66e33552831cd89a1455d2464869236a4e92690ead9fa0ea4ae3098874a1f5a41a42a90b22b8a2da8e49f563d0477b35d87793fbc65a3fb464b53f8649433dc1e52250870f5955d41ed6ae76c46c301586c141cc5e24f941cb08e81c9406c78669650032c69ad5361c5763614f8738096e930cc37630c4ecb1ae9f21295c37a37f8bad11bd3fe11b433b1cb8339259ca564a0419325981913acdc1e4334da30dc8eb1324df662338c9241b4cf31cba2a1268c72677549931cb93590c9c99281187b6a0241d39d88059025c9a285aabee02590865f8956a55b8da2afb908602597e255ba16a55a81d20a783265338cf20168a9a45d984a54d8e3bae4951533cd08602597e2533abee55ba16a55a8eea074829e0c98e128ad9516ae48627adb94cd0e2c68a76c40975f8a16a2688f864a48096a189abea29807e189409733ca16a3e18eea1cb9292074829e0c994e2b1e952e1a29002553838a5e08e1a0168e3a16383ae2a68096095802a3b25003074829eae483253e1ccf2074829e0c986763908f861cb901a3baa41e8a794caae494c53e1ccf22688da3a18a00286782061cc89920164cf3afba16a07489a256e86761cb8cf2a18a19e081805a384ac1e9fb9102a0591ce8ab96a533cc1d20a78326074abee85a95ba1cb94e619da9c25549072ae49531074c9a2b2897e285aabee4218cf226894be52e83261cb8da20748e3f3828e12)) (q (ReplayFast.packedGroup 6 0x50f86b21aa87e2030815e521978a10e947611083161728ce60a6a3464909f8a5878d8e0fc83d1110e2d6030831e17e9b5a01040c33e280065218e9e5e2a2d603087ee17f85f20c5946233986f64fd40c31f8a2d636e8f9636a8f8a108800634586ae1aa868611085fa0c780422e780c10fcdf8a10183f202d93c5110ce9e05994865e285ca518870a3c48bba587a3dea778405108c00605b8e9d103cdc68b543f7655991613899390f7d5ca70b431381884c270b41db6c69b1212f9b0904ec0661de412f35d958d031caa2433407777e84ea6ee40071f98566001895e04e831201da1a6248a886a888b8a24483862c1888101dc12e15d80c6076821601d87ea1f9813a0c4881a050837605c864a3f890363e841db1fa8312104807615d857215980c654181da1f9a37a1389cee1849cd90c4c13a15d857215980c654180761fa8cea8d183dd04ec57615c8566031950601d87e61fa80e207683de04ea4520c488322e085490c4cea24f39a4e1038311031cd12031413b15983f9031c7ea15c856601d800604b80c604e81da10883df0fe916504ec61a53d40c715c8566001812ea3080c653e896a54040c71fa856601d800625781da03191668699c0623340c715d8ac215c800601d85661f987ea8838b828d18eaa33a8ce215283fa2ada8c2257a452a7b8832243813a4cb8a46518a86203141db7719d2e11083f60f7aa1273f412f0018076159857215d87e61fa8f8e3e6818e344895e867805a04b8b1a542950eae88a7a3ba81da3c88d763ef412f867805a2c686621b68c5638490023a591a231da286b07812e081a42255446db2d78aaa2ac8cc67f0908604a9b5d198c6da2d78ab286c866252e46db867805a2c68c5629e8e1219e81dab2894bd186c96e540435f7dca53906dc86a06d894d001c566001835e0fecc0618f435f186800601d87ea45986da0fe8c022f184fa13d835e24286df0c8a4ee0beaad10d7de2271c9cf6749835e78246db001857686d83fa001461b00185662fb861a18f83fb914890a0fe463f10f8395186c00615d9c51108c56615d8ac28d843fb7559dde12b9cf50e7c23aace41f73e68ac2883400707d800601d87e61fa839d0eadf72046418f2cf8f8e063439f159a1a60db857618faa2263098fe2e28bc611080e213e81420e1975690885d2587809a0e79d1a76d9dba7709dce7669dca308880a1868df633483a90e7e1a60e79de274a9e0e78c9da678d84222028cd23098df60ea439f0fe9d1e0e79d3235a821518fe1a6565457f15f9dc5181c49a2e28baa04344431109dc515fddb213a9bb10fdddc674b83f66b6444374b83fa78b443f02280820ca400715981f600183c717a98c20ca40071fa856607d800601d85761f983c620785d20e5863a2fe843e8de84221d78f1e7734423108839d10fd70e0858d1288d442318493810f1e1a617d83c67719dfa7799e1274b9e4272e8612277a1a61caa2aa5c097565c743d38aaa17d0f1e1a634486da5d498ce1caa4225c840073a281f601d87e61fa854e1ec80066c3907a747a37a13e84f619f9dea71ba9ca42340073a280064ea9dc674684fa13d84ea7729c6a6ec80a663f9dc235a9b85001c566001839e184860a7689dfa1758f1e780439f7489d2e18180e213a9d166e9aa2217482032e2a4220e140073a285661ec867e423904a86e800674b84ea6e998c23c79d35001c39a40180060298b7230982024e9848a1b7a36d080c4fa13d9c7907dc0761f987ea1eca2d613e84f607d8e8a10482020e783c673b9d027189cda1849262a6143c71ec84e277e83d274b439f01d87e61fa87b2747a37a0e79ce9080c7ea104807608087ea01d916612c881a1598572230812a07da2d60dd856615c87ea5198abe108823a9bf41f707d8819080cea22e8831107de2d608084f613e8076159857215d81720f181f610f81227ce84b110fc87612c8906ab7843e73f9c7678f9e1274b9e2e2f4835d10fc43e7409c627369cfaa61a95e672443f1389de27479dea71b8d6a4fa41f78b584f608084fa01d857215d8ec207d844210f84b2241aabe7ce44b373d9e1e1389ddd110c0768b5837613d814205c849e080857215983c63b081f613e85762f0844210e939d127ca4e29189d6127444323c9e1a541443f28e8a4203441f705c814213d837601d856615d8cc6ab98386908843e10e88fa11088f207d804687aa87aa2a443f29389d6a2a804510ec2fe9ff8b0d104dce677184e276c43c701d856615d87ea0f184122da8a5aab78d9d104c7ea15d856601d83c61049ce6138a07a7d2aade0f9ab05104c7ea15d856601d83c61049166ab79cf5104c4e210483deac1aade7da442385596150f1cea22e89ce60c4dcda0fd9ac1080e2d615d8f8e0c482020f143d3184839f0e7867d080cb5615d8f8e2cf818e3e684fa1599182a798cca34482025daaac65d242031598f8e15d8b3e06385725ae820231043c72cf818e3449e1d0c4cf9a01d856615d87ea459918233142db) (ReplayFast.packedGroup 6 0x828873e45543bf00e985e4828a8a4a8a872af3923500ed1fa49f83be1089296109928a00e921aa29a862414aa824d887324a8895e3ba843a25e926900ec4264a2927e0ef925600e92a23ba874a110926a10e895e1134443109928a49f83be495803a4a8874a110844fb28920a0988339110c97a49f443b2038812349a5d624d403b0ef9256108929649f91fa0418f7e4829012491a9c2194865a00e8d5e48d4427025927d108c4264a884224828a960ef92562028442392923610e805a2c68e122789102473ac12112e1a249144430ef9256108920a19d880a2c8805a10ec43aa93921910ec3be0059255109c3be495842248286763a2927e2028f360258e423e98b22a3b8059108ce8a0ef927e106c09609d43bf49f841a48d83be4a88f8e8e843bf89f9296460925e2a380964a2a2fa4868b2a271880e3908422482826228b91e60efa6564b69269108d2f28639e61106d27e20289c6203a27e4a580964a2841a0168a7a10892a2a12930e3e3921a4828b5a2d98b2a201925e25790d6919442349fa27e4a5841a0168a7a271880e108a71a486442389f9296106805a29e91fa271880e483ac864919442482441b89f929647e89c6203ab564bc92a24828a969c69442486920e4914403303937d022c402022844a106408b0228402108a1a6115845a10a91fe11084c9108c5de100c08a100a1a5106e1a6022440302280922728c120db8a4628c84221009332114844e47f89d22918a4a106992213d84fa1278c4a1258bad106c43a69484c263a4403108808a024836e2bd89d6190841a100847e22b80fa24681420114403022841a190861210880922728c120db8afe2748a4a22d85d632c8cae30c842622a9a0615c84020508b5a1ca872e1278fa61488d6e5f746431088443022890e2918a4a106868641984424aa4613108808a304836e2748a46292864210686121a1906649d93de31246130228612190841a1988a4e8578092304836e27489d628c84ca241814201197ae03e85d632b8c3268184023c799fe64498d235f82a2067464302289ca30489d22918a4a28c9332660845200191fe1b19df238d8645184c08a2728c122918a3217a85d21909332184998200191fe77c86471918f1e6a5464763c84ea6a44643292808a10880920db8af627489d6291841a109847e22b80fa0118142246906649d84433128daa2a4442702286622928a4e10885d219185ea32b868668196521098d123c79a12085442719299fd108c08a2918a32109843210b91fe2358902132844217a842263b45d702289ca22d85e230489d217aa1a61a185d632b84521068c3210086ae19099fd1abc4d619244cb11084ca45e468729189ca28c808a4cca1a61068c8a4aa441b6488c3e2438419198d9e668884d6198890e68a466368884d2639464b022a1a61538092304836e27489d62928a3268a9a1a30f844263b890605080460ee97ae32b843230c99b635f92d5190c08a8698d060248c120db89d22758a4a28c8c3e11098e2241814267d80460ee97ae32b843230c98de1909a01186c23a30a46132fe8eb1132d8ee13598e1110c4424ac99e9110c4d213a99fd10ec4be12e98ed108d8ea3c798f1100d3be69499ea43a9a5635c819d022c08a2bf831d022c5de0228402265899a267836e2bd8a32108891e059961e10e8442132aa12a89843232c849e15c85221fb45733ed9a9669984d668244cb28c8402267899a1778af6108891e0db816658785d208e85ea10e844202289962758a462928a4e234aaa63b69312181aacea1584a730a8d09110d8feaa9858a001955d10ecaf62478402266899e28c992230f98feaa9858a0019a6612f9955108c5d217785ea100836e2748a4628c8c0624295ce10888d23288eb233a841a6484423100890a2669c064b0841b10698ea12898e1106c4ba12999e9100ca4628c88caa8488c50f7c3de12e96a50fcc2227b543c317a83290a6c29a13284de1349e950a6dc1a70b84c66f441f766684c6682415f7419d921319ded031cb9a2e180c5030c0068b58e9e0a6890e64c816e0a681f6057a2d600180c23e58dba3e291429e98e9e2438ba62e78b9a521978a3c4946227f817235e8a3a28f93e631283f20f0a3dd0a6e2d60578dba3e58f8a0308bfe00194863a7978a38d8bba37e8dfe05b9462ace87e21ab86aa05c8d7a1c2a3de0fc93e507dc0068b5815e36e80c23a7816e0958bfe3458a568878e2217b92764db94d5057c0063a7816e0018e9e8b580c2242841a243a5ea3388ac245094865e2946207d829a3d69f0e88789fe3e8a12628f9f8a3dd815e1f884026a395050a6e2d603080063a7a5ea33894865e294621ac81721fb876e4c541f70018e9e243a4561b28f59057cd8e35d81f5030c006057a2d63a780c2521978a1fb85fe5188b0a3d49992ab686f617c41f71d4a01e12b9ead057c6aa19480c20018e9e8b5890a106815e06381f67e28d8e7389d3e12b9079057c0063a7a2d6108890a106816623f890e)))) (q (q (q (ReplayFast.packedGroup 6 0x52aa27652942e708c94be1df92063998f82611a83e48794aa06787fe2fd994d08cc2320cf949108cc23252882e61ca949e481920d0cfc23252882e61ca949e1d884225d5a7a619486b2526805a69f94b90b9c2325288426344819e0b9876231b84223e5865252e9b8e0cf42e708c94a2481843a0b9949110ec426344819e02594b2a6c949d109c426470843a527a2da932949a08c94a2654a2fa524443b109843a52a844211294b2474a336470a2da3baabf62858a823cf94a6348885d112c23289f94a1110d1c28b694ba9888d22161a5ae52c443b10991d28cd91c28b6843a52ea64e0678096b0894b110ec23252887623ba92069e5819e84d89a652644273baa68aa3a8f2610e94b108cc03a52c809606784265268232524874a1cb8d121568fba52e8a020168b1a83da8e910ecb1a84044278c291f242e874600e94b2025981606744231fd80061fb433f9e9805908cc03a8f494b1060c65e662403b00e81821cb82322c5833e9d2a296382a29a016a2e2a0195110cfd4c61d1a8721668a728d794e108cc33e1a98abe08c8ea60a0823a2809796016872e6ada491100cafe7dc8bc10efc726532433f08c859a0a08b1653892929d2995a08e868e55382e251c84029044233582874a904a39e382872e36594e1060cb1600e94929d2949e4da8a02016a2e2911949900ec03a060949a1d1a8721668a728d794b9060e57e8968732016859a29ca872b25952d00ec7b22cf8f3600e8faa06082320ccd54e097c72677c42332c58182166a9a21cca57e527418300ea46e1e2ac8e3cd87b22cf8faa8c4ab9213d872e429949500ecd823a286022c58eea002ac9652792021c9873e0798a025bb8ea64d3805a3838e169a28a72845a3e244c8e568b68f46334912242485521a0400f1cca49d002c1824a5800a00380135f08059003c1824a5800e4a8800a08c803a2c7880a27188122c48a7200492460bb8efa446911643e91e2279a4ca081a29248d40130049256002803a29c81824a5800e4a88232271880e9c6917e48d4183004925600392a2002823200e8b1e2718812060805a2c4825e1a58332aad92450ccc2ee3be911e67c425f00e800e4a88a8608c89c6203a71a48d418300392a2390803a2a18012495800a08c8b1e271880e90f923609c8fca47ba8f69329245004c03a00392a208c800a20280124a58a020168b1229ca1169eba74a44d92364918c765d9a411004c01608c400f002800ea019245003c232003925600e89c620482ee2c78b169c88ef644c9116afd90228dc400f00291fa237800e491803a4a58a8608c89c62048b169c895a1003ea2a002c00e48d800a4a8803a08c920a2a28b1e271880eafd8c3644c9246201929689792561cba7d9003c00a4a8803a08c920a2a289c62048b16afd91329c88449002c03a48283be49a825e05d800a8e1a1464a28aca497400b48283be003800a09781823fd905e3fe907605d926a08c803a9fe92363cd8b1e2df8b7a00489c6204913244d995249185a212287862c58eea44583323d28d220bf8ad67688f86753425f08c803a9fe923647e89c6203825e1088e424a5842644c833e654925684d9245109e79e00e44230988a8a2c78fca44491ee44c8f3e2b3a88d097c23200e8a8a2c789c6203825e56843bf08c826200e8a8a2038b1e27183be4448e424a59952491a19610881769fe923620284263ce8d2234991a693f928a2b4abc648999a2497a2e635892550efc03a2a291320ef8b52258925d109c23200ea7fa48d82622a28b1e271880e20482ba813911224d9256390896a4a5a77e4a2442300e82322a28b1e271880e204902a49783be0ae825e25143bf08c826200e8a8a47e900a44ca1162d4a402016425f098a1964448f3a9e8423300e89c6203881248683be49a84264958b1608c92a23baa69e4a2825e49184224828a8a9e7a0a244c913645292360aea28642ea46e05da942251925e348872e52da68a4898d068b2442309792468dd9219097c4220979209108c426495872608c92a21cf8eea00e921a2a29612b1d836a48d929619b93fa489425f08c92a210992564868422b25929508cd21a08caca6482423310992560ef926a486803a20388129e791320ae82324a2896a24d893a34881766139372491abaa48d4233109925600ea79e44ea39244da28631d91320ae8a8a2c583be49a921a47e880a203881210e817624ea942257925e1108e0a93da30e016924620ea21e210825e08c8d89110c03a202933e27e9296854805910ec426495803a9e79132486843a491abaa8bf923510ec03a2c789c6203814a91b92962019235109c43a491921a109929600e83be49a82f211092a21e08f82482a28a2a287fe4a2444300ea2fa48d89c6203ac864828a8a510443b48691fa483442700ea2fa48d82f22c791fa271880e1a78c72482805a201919e92344230bc9ea6478a28602aa2ba01643bf48682f20efa84249543bf486990e4a88926486803a271880e617920a2a283be) (ReplayFast.packedGroup 6 0xe7c0ba0ca42df13c84f60d5404b10d8e8a15e856e7ae824a65f9eee1af8db63718dd23ab8ec67b99ede0b79f72046804a01e83f10b7dede7b9895e6bc845213b850203380ca255959a24a9cdd0b5e2d673e84ee0ff9cd9092deda3769eed091c57a15d856e53c422b3ff8dca8169ec212b9fa107edeaa58d401b1948019031cdde3b48e1e4ed407715b863d007c076775401b15b802200680c6a88817200783164c5401f008801a00780c6059817215baa2238784364c5a2d60fd85da08b837613e84f213b80464b28a0e0b789660e7410f15b80c6a88823a05c9315031c3c2206401f0068096008857a15d856e30a80c641c809615e857615b82464b3801e353837613c8f6e3dd8dda91e8cb5031cc2a10daa22007861a6d285ee272a45603182fe87c40c7176a4d26d2930a91582f687c401f37e8e360928aa6887a456a53801e17081fa8e9401f3c187063ea9e91006c096008857615b9c1e6c7801a380810e38c8f061c180c63ea801ea889e91031cb0a70782ca2598c7a0319196a21a56a98f401b15b9b1e707802200682d6a88822a17fa3ea13e84ee050807e18180465df85b64968bae0e7cc7aaca42d700682ca707802215b89229b7a1a617f92ce023894a37482d62148aa23b689663bf42d715b8ab695a90ce398849204342cb3758dda3b4422b15baa228b5401b008857615b8c2a00681b2007cc2a6c792cea8385d20b2401b15b9c1e025857606c82d60918396006801e08a86050b5c4f213e9c1e15b8f7639c8e7a38c810d091cfaa25241b3a88823a17f402315e857615b8dc636b853a0dd84f213b8cea1618c2a10d81b228e8a622978a463dc824617580222e785aa6c7810e1688f86b10424715d856e14e837613b8cea161824630a41b315d856e14e837613b8cea1618c2a06c82472ff8c0230189f60e741b315d856e14e837613b8cea161843630a8dae36f8dc615e81b21758b9e3128a3e2998a4a00885aa6c7810e1688f861c089cd008c24a88782460b58396915802217b93d275a88f5168c5d62e7853a33a8dae37181b215d856e0dd84ee161843630a8dca6c7810e3e1870223d89f616845d715b853a0dd843649d89d21759b1e16d8e021ad45d714e837633a9276274856e10d8a5637e8e22175aa3e51885ed175c56e15d853a0dd84ee33a858630a8dca168c9160e7458736b8dbe37189325158573992925a3128d1d14ec53a371856e59ba90514ec57615baa3e14e8c2a0e7890e64c453b15b857615e8dc636f853a15c835253c457308e883514ec53a15baa3e3728dae36f8dc615e8d16346890e15c865649689324a6a64a02e8d1e2908776312850213f9f260d584c2781457364c839e155cabe336453b3728dbe371857a15d856e2e5836e2eea5e2707853a243823a97480ba49487764d2865a4ab453b0dba9050f7c3de6a744cb65297c9130d4ea1d187425a344bf814a06e1389ebd125d5c26d9448b04a95c26b4445b7c49e6e0ff9b05076d15236b84fa2e4845a10583e6076445b113845a0ff81ca6bc445b79484be114d48e10583e66c4444f7999f0a0ff9af90c4c44e0c484c213a9f990c4dc0212f8311113dfaa70f84ba818444b05084f27594443020940910ec4fa7a4442708c866e19694e90e2da6e527435375782310d1c2320988266531433f1cb95c1094c2520cf83460d48f7e1c9a0a61ce92163cc4353094833e2cf835253980960d8873e28097d10d4c7261ce9dd50d1c2520cf86d60d1962e2684347094833e3df87264a0a0a61ce94c50cfea828f487b22cb82f2025a8a6a18a1120d485564148a4e06e8ba648c929e499a1621c987361b8425308c82526e4865a0cf94e21c98e4a88ca1e10cfc2f2a29a86208190524a4a762a0b8059094c232094952e48cab121a694c5094c2328f482525388ef61c986760cf91065378346382918a0e294c10d1e67e0168e1258ea066315868a530433f1c987b2539873e0258fa6829425308c80968cba19642a873aac4972a56c42330b994a204594ba08c94be481936a8d087aa52682521978e4a0d141170b994a208c94be045a51a3de825e5274117109949a06782e6528833e52c8b1608c94be399843a5278ef61c987368d2a1968d394921ea811652a896aa9e9136452a28642e8f2a1f4a432382a9d2194a1fe187443b06782e6528833e52c823252f8e661e58439109c19e0b994a20cf94b208c94be39987a2109949e10eca9ea808d2204494a9109c2e6528833e06794b23bd8726280983e016433f08caa8252f42e708c94be1df82e652c8f8e89f876aa9f8b662d88b5a1aa94ba527809622e94a61caa90206742e708c94be1df82e61ca84225279a3e172a4210b9c23252f877e0b9a792897819e52e842234486520cf805aaae8e1252591c63c9433f34482fe08c94be3c18b36428a4ee23888f223f94aa25aa0b50b9c23252f949e0b994ba0cf805a14e965e067433f0b994ba2a18ef62c5823252f9fca474a3362d1895e361819e1ff8b42)) (q (ReplayFast.packedGroup 6 0x83f9dfe83c40cf7c49efa79b83666c140c77bda0a6138a0e902ee8060e1406301d801a15b8dc636f8dae372807aa8880c61128d16243993205c823a02ea91a15e856e359923a32d84fe3d992be2f7886221b812201880ce0439cc5018e0be836a0ae0188119031c07601e856ea888576371952aa0180c5047c3720f3906d046d4821de410f7c79efa7c1845a04e40cf12b9159031e1be1eb8a067bd948a82940bb0de84cd01ed99e01d405f715a9067bb84f613b805e2f59c9e55d9f5d01dc01a15d856e30a86d201d8dc681a856e15d801a30a86d202eaa2201e80760318dc67ec84ae7b340c715baa223728dc635984f613b890e81da07e7259f4e82188be7b340bb01d8dca36b8dc601e857a15d856e81a80ba13da38681fa08e725892a1cb955902ec3de869aa0e233833e6ab84ba6ca407701e856e359807613b80ba054a1a6a8380ce0319f428179b560d9a055033df4a8209b621b0a071031c4ea6ab9bf270e836670c40bb15baa22104407b15b8dd236f8db2375807613d807aa88a3ed01ec152869aa0e25ca08a13aa06901dcffea888311006c57a15b801a10d807604381da01e81b2031839e08880ba36f8ca604a83e102ec4e212b837e02e8dae1418b920f99f2d02ec4de12b857a15d856e02e8502033811a1148dca255959a570848a6cea9f26ae411b15e856e04a83f202d8ab63729fbe04640bb105812a047899a02e8ddd047c37e04783e66fb42230df857a15d856e0dd84fa13d84ee0888dbe3728cea496822a570812a1229ab265a892a96c955908acab6161422313e84e215e857615b82220af8ddd088cca6570812a6e640c70df857a15b83ca12b82220dd84fa13b80c608a8dde2e88ca604a422b0dd8dbe33a857224c42230df822a3ff96a62578dbe02e8c5a0b441b301e807607683820df801a3a2856e1afa06a12b81b208a8ffe5a98dbe36b890e0b49fae0889f9d06cc01a01e86be01d837e15d837613c85563d3849233a84be54a8a0501ec0760df801a15b8dc601e86be06c407b37681da01d8436006835e01e41db091810f0258076006856e04381ce3de872e280854e1f690b68cd81da5d8a1165d641db43797068459701073c1ce1af872e81a41cf073837e15e856e076872e7119e920f0ce8a3598dbe36ba0da8338c1e2f580ba3199b7a458805240e41db3a28d6613d84ee0768dbe1cb9c9e83392ea7d741db13e84ee13d81ce359872e82fa0d68369c9e7099f5d073c37e3a28d663728dd67a484f613b872e8359c9e8339f5e2f8a2f1043c0760df843600681da3728dd6376810e0f08ffe12d99422e4839e0f984ae13884520739f2d0f0c1da0438dda3758dca01d837e10d801a15e856e0dd80c60e782bf0f08451031cdda3758dca03182bd043cdda3758dca1af810e93041db01d837e006856e07686be1118dc606cc15204381b1111c6be81a84ae1389fb21af83761558cea82241db01d837e10d801a01e84e20d78462076853a37783e213ba2690f8c4e212b837e3ff90f66cd84460f89f2d14ec4ae36f853a16844171059f2a0f89b31105c4160f99b09168dfe21059b3d14ec37e13b830d118c4e212b857a15b812a2ad8ca61188dae02e853a0dd84ee33a925a161cecea978d1d14ec37ea4140bb24380b9118cdde13e9fe90d7c4de138837e15e856e3718dd2114812a0fc8ab611883e67d299b66fd8eae0d7446304aa0823109a823ab80ba1189f6d114c4e211484ee6e284160f99b19114c4e212b837e2e484166cd407b01d837e10d801a0f2839e3718dd201e8eae3748dc601d843615e856e359812a0fc845221d80ba20c84625999f6d114cdc601d837e20643f313b9a0e650439f0df857a15b8d66699839e04a8876329a0ce0fc83e6708a9050fcc8326839c12727439f0df94826de84466f2407b38984ee7a884162e4407715b80763748dbe375807a7bba1a6a88892101ec07a092407701e801a01d824b1cb824501dc0760918e8a3599eba0929ede7bb8ebe36d8dc67ba9ee67b88bce3078cd24c18c66457904a44a8d3624a9c86140850a7979ed21d1900501ec07601e9d09031c57a15b812a26680c501ec07a093823a006807610d857a15b8dc6012812a0468ab61048dc63af8eae58c9f71012cdc60e780490b5cdc637482d501ec01a01d804a01e83f274243ff14081ca2e4844e0ff94fd0fccdc60e7cdd20b59aee6be8ebe3c79b01076c50636c81d90afcdd6372895e548822901ec07601e86be17f82be1af8dc604342bf006807601e86be7b3407b0068076012843615e856e04a8ab632982be0e7895e0fca64a01e88c50fccdc6104439f0af80760069ec2376839d0afc0760e78dda0af439f15e856e04a8ca6006807601284360fc807a0e743f315e856e0f0c99a04a407b15e856e04a8ca62ad807a046832a00c890e37784fa34f90f64969f710afc57a15b812a3298ab610d8db63af8eae17e837a0f088a201e82be0468a6a02d89d29348c4a38c43c315e856e04a8ca6) (ReplayFast.packedGroup 6 0x15d856e35982fe0bc83168b5837613c84f613b83862e28cce006abf20148c960469dd5014c8ce0218d7a3f8a8a900ccdd23718dda36d802215e857615b8d6600c808e01480ca2c182fe0bc895201784b28b59a0e04a84f221d9dae01d9d0273b9c6224a96c1032c56e0088dc615d857a00c808e0078dd2376a2d60fd8ec2017824613ba53a04a916602c80ca7db88b239b9659032c56e15ea53a02c84f20dd8dda28a405313d805100cc56e15e80220258dc6017a53a04a8032032802f371a2d60fd802d032cf7a3718dda15d8b062c28912209883e018402f13c8b363748dc636d80220c7aa863c1871200ba1f21768c15023c01e371802215b808e0bc829295782de014c832014408f0078dd2371802215e856e359a2d613d84ee017a53a04a829621d9dae21d802201b8dc68b584f636d837615e856e37688ee13b84f23b084b20fd801e3748576359872225089127db883e3a08e7638c80767409cee718892a5f696b501dc4e271d9d2e4fa9e2d017dac26b384e26b640537a881ca13884ae6cd402301d805213e84f6017808e372802215e857607c9559023c94a017cdc620640532068dc6391402304d8951007c09600780622e5857a15d856e0328022014805e36d8dc63748faa02384f213d84ee0b7a12a0a38e2a305a56e033810e59e40cf0188dd23718e2a3058086092813211382d613a9aa9023cdc637484b64b38b3a0188b962e3857a15b8e2a30580f60218ec63ab83aa04c81ca0b58249017c05e5c2801d017c022032801e017856e2938b3a0188b862908a66a71828e2e5857a15d8d662529e9294e814213d91de021807e0338c8e2fc86d217f405f2998a622908052008806215e857615b8dcaae2a93204a86d230a872e125405300880ca0078b3a0188bc62e58b8615e857615b808e699805e04e8a4229982860a3a9c67d7805236b8bfe300a932043a2aa1b4824eace40537bb894a7a4a53a13e84f66dea0da7278052463405f0188b8a017894a0e19e91017deee0188b8e15e857615b8dbe36b8dca2ffa0ce836a92201786d20e783c104ec0621e4a61a13d8d1a7a4408f007970a15d8faa0188b8e2e5801e0328dd238a8dc63058dda2ce8a4e0a1828e04eaada17085fa02380460518efd04ec0622e1856e2e38b9600780ca37485763ea8e2a3718c1603d86320a18db6213810f0c2879206991920d640f7a4885fe8fa808e3628a4269c40cb15d857a018801e3018b960e4a49e13c8792012d67a6c3402354a801f15d856e00880960078faa032810e781401f018804a3038c060088b8a15d801e0b285de0caa42203d401f15b85760188b8a008804a301a1a604e801e93b8a0504ec0f6048e4220bfa88663640f728183868db40c7a44a1d1012c04a206804a025857615b80c666780cb1b484a5031c56e15e80620128dc636f8dcaa4184ee2ff9456930a16e194812a032404b0318049032c57a15d856e0c39d0a6b781ce570404b02580622e58b8a2e1857a15d856e359804a2fc8c0a3478faa03281227a4404b8b580622e2838605084ee13e80f619480222e5857a15d856e908a80658786d20268c8e305890620f8dde04a804a04c8e2609184c277541330188c8e1148249012c0623238e8a2f18d667369cfa012a2d103dc0622e2857615b80f68b5838610da80604c841271f8c2904cc2fe17c8f860fda1f103dc0f63769e9237680623028bf22e2857a15b8d66048c4f613b8386033899aa01812903dc0622fc809638a80cb15d8faa10e8ddd01ec72e55a4023025856e15d84f201e802237880ca3769f9286987ae03da8861c640f71eb85d290840cb15d806213c807a0088de23ea8dd21eb92ce12d9f9210d8e2a17c8c161bda1f1008c0623718c06008aad501ec06215b857601e86d238a87ae1b5850e14284f203880c68b593a678f9c7679085de171813272e906276a40c7346806101ec576a0187ad01dc716a414063006807900bc7960bf8f0e4b9401b01d80c6376aca204e8db6018801a1e5871e054401b059817201d952a031857a376aca204e8dd236d856ea888062006857600b80320de83720dd8bba090823a17e8e36b068122032a43614282da03d8e2611483fd03dd3563d592fd032c3760dc803206f967a03281fa389892a4d9402f05c80c615e8076376aca204e8f363748db615baa220188576359802e33388e63c08d0213c84ee3da8a4aaa18bc2026967a7789dea7479cea0f98d3100bc0760318ddab28813a01880f600b822503dc56ea88838612d8cb605981722cd8dda3748db6011827e07680f60888aba432422305c88522a9823e0b340f701180f67dc8aa621441db011a76a09084b62cd8912a2191b62c18f6aa5a850a03281da7dc82c60c741db15e857615b81b21cb8246556892a65a41b33899b6e53d41535df92e504ec0c600685763ea411b73b84e28399f627289b7e793a0e1031c06215baa227a484fa11284f201d857654a80c6043e80628140cf0339bfe1389b9a7299f76))) (q (q (ReplayFast.packedGroup 6 0x68de5048d1be2b4a3f9046c11a71784d6715411b13684d2835410f00684fa5988fb503dc01a16240af02b8bc103cc36e0dd910d02fc41a08ea2c266786beb24a5e22c29466472405302e80be03c805255a40f302c872a946953502fe42259c40bb55880ba55a8a020168a7202c8e665459252afd913286580be1af8abe08eac9621694ce9a6a20254d40bf55880ba55a8a020168a72afd913e461913a8e491368a18c7627080b23998b162c7951608c826602f820662a82ae27982aa38286520d4882203594f28c883365558b32559887e2238a2e1858d123cb8d926108d22533a35a95c953502fd56202e956a280805a29cabf644da28602c925202f953603c8f26344956611a805d03cd56a02f953602c8e664948e0a03c8eca67540f355a8a020168e0a02f953654582320998a72afd913a8e480b253c835233595564cf9566162983e3c5a8d62259cca243a01902fd51608c8266280805a29cabf644ea39202c8ef61e98e0a03c94f20d48cd6555933e02f40f302c833602fd83e55940bb5588b1e54580522a180ba54dac221e9913244e8e0a384914e8e4805a8a68a0a86a832a08c9556918a44a5b188922419a4102ec05290840b3003805a280800e01680f2558956e494956a02e8a86896a2ba08f932a8a694ce0bf82fa0bd9556382953621289ee31794f1003c0f25588a7255b8b1202c95169eb94ce003a871023d61e096400f023800d02cc0f25588b1255b80b28f094ce02fa74a3829536909916902cc0f25588a722c4a80602c953503cc09603d80f255640f711d80ba2aba9e503cc0f255b956634989263ba95624a18b162d38f9e9a7913205d892e0aea2da2699d7a5458732046930253340f303c94f2249956655b80f6043a3d290a8122533410f280805a249956e3ba951604389a6b25a86247982320d482068e482668cc40f355b9566349925203c94cea18a8a641481461e4967277a412308c870e048953503cd56655b813604e951603d86a22ab925204c95361c3823203c80cd051d252a18a8a6414807e14d81664a9413b5598602249832e04380f504dd56e5598d262498eea55892862c58b4e3fc913255aa2da26995164fe811a5334133249832e04681230bf87862cba42aae483ee16980ba162a1d22ab8e6e1a4901a2be814e1d58cc1046d56e5598d2624995624a18b169d28a1254d9566618ab92225410f54594ce55ba3ae47a90ee8e28ade2ab955a55b8d262d7895e24d8856460955503dc27602e40cb0598321003d25200340bf02f95362c6956e02e8692533a74a55880ca3e49566654a1dd02fc5be02ec0be0bc80ba07440bf55b8eea08c956a39094ce02f8262559801e3e98b5a45d955654da50e53c8e3a19a875a59540bb08c956a03d80be02e862503dd56a55b80f6025a862861956503dc052a1840cf089961608d8329032caae8ec40bf08c94ce55b8e425e095360bf8096014831d02ed56655ba42643f40b355b95629d2a32a533abca545407701d81ee8f6408f0bc8ae501dcf061e6a3da02f9be1007d56600795365588076a9c805901dc052559801e54d95622a1a21e2ccaa65014d562081a44288b401f558a7a601695425588e8a5598fb60078e0a9e9805a2c58a8602ca115007c01e016a29a014401f3a28fb60079aa66a895665588b162a1807608180b20238b4502cd13644ea4aa31d914e55b89e290b88225458e4a847985689b8e9a3a4823253c95561948c4d023d5664a18b324f2a14614a85127fba042128a0dd01dc2fe558985243f928655b88e2984405300782322a58256559956286a8a0a2cc9556208a27a2d4401f3a28fb6384805a860825686a8b3283e401b007801a15b83f9007c01e006856e01daa222e280ba0144077667801f01484ee13c801a15b801e01d80b218e85d202340b3177808f18f9b820ca40778df8063177a421007c05213c84fa006836e15d856e018801e2e2807602386d23deac51023cfda30a857d01dc05213c84fa15b801a869844a0e18dda048405f77c8f7a1b48c2a76c40536c3857615e967a0fb801e00cc796ab0402f18da9ae82a402305c93d5006c01a37180228b5401b00c8dae00b801a018801e2e38bfe150a921006c01a08e802e17f85ee37f80322ff801a44b82829058e3500bc01a1a3802d00cde92008c02200684f213b868e86ca3b5008c01a00880622e280b9006c01a4d1802200c805201784ee36f801a2439e1678e9ade0d99d39017e1be13c8376372857a15ba53a24380b20bf8a29014cdae00c802215b854e0149a0e20c854a1e193e5014c0222438dca36f80320069df24f388ce15e857615b95c21c883ee0e24033006802f00880620078d4e1128d1a8b5401b1038022014808615d8096371803200680d60dd84f213d84ee050849e00b8ec2007a1f23f8ab861c18faa39b864d014cdc68b584f613b856e15e8db63768dc637480320358d6623384b247681b201d84e24e3401b008813e2c280320358dd23718dda36d857a) (ReplayFast.packedGroup 6 0x56c00202da1bea49800702d800686f895aab4400700192b902dc15a070815a00180b613c83869cb8b8aa889345056c00220080023f486aa00080b6a8d934502dc1ca001856602d815a252a1a624741cb0008081070c00637841bf000880106dc4d62b641b34dd9cb5069d7e632d98c505cc172a49941a86f890a23f8d1a345a926506837663281be1be81b20698d4631f8c3a8f341b3a3281a505ce926506a1be23f890a2438d1a34581b205c96ca0bf941a0dda9260508d6641b8d4630e81b607281c282f9eee6dea0ae8369bd67d741cb80c9b527ada0367cf9bd680f41c31319b067bd9f1e79b87ba2f941bf07d9a6506dc376726852212741b3a49941a86f837624288fe3468d165b283da30e81a70bf906d063d4ca84694c5061cbde3ea41670008fa5058ceea955415f02f819d053d2e61264137946a85504bd3ee1fe408f058834a0239351047d69a84196d5046cbf24ad8a561c440df16580fd030c01a4f040b777c80b67fa84ea70540b712e95e102bc72e20540a733a80a68d1a251029cbfe86d40a311f83b6120838e2ef846d020c11a4ff40575758185010c456a83400300180821fb80020108b02056a1d217180c1010c006010992e000992a0598142015831602087ee01f83762c3ab8633e813a17793c2738890e2429d7e760961e08b81b602880a636e8d1a761811e2218bea74440a7001818e8e040a364a992e359a3462b0a16265b9d85020c056001804264a992e0598002050ac5633e8cfe3b84057000816600180a201580821fb4057001816600080a2015804272b81421f8ac562e28baa3338cf6a889d8e0f580ae3598f9614885167199d12a6180a641190c602d88463739d8102ddd1235983d675c9d8a7618de62f2a2d2871890638d9d7e276a1c902bc1660288002050ac562e2aa2233d8006010805676280aea84842e761827a7448bca063800601087e275c80021df85223e89c663a2821902bc16600180421f89d7272ba1768f9816e08c40a300181660378001020c2021104043001816600080b602b81420c7a4221268baa01093c20208b8a11085f6a8880a20dd8d7a0ec847e3adaaba1df83d68f9a4be05b87b238d923e3e88d660b98562aa6906a1358fc676c9dea74783ea76740b7000816600180b617a93c25bf81a502dc1660c580a200081420dd800658780b6056aad2126ab864f0812e2e285de2c3aa221fb852229440b7001876202d87ed04bd956135993902dc0a28f982560598316000837600185de442814e1ac86aa451815e24388fe2428cea68f816e02d812e4b88cc691781360f4412f36e8c92101aba250b40b76b384c66b040a3000816600180a203093c286f96fe1fb812e0b0816e9f586aa070812a94e918202da38236a8545069c5e61fb41375b384c62629cf504bc006000816602880df4f080af908a1bd028c002059800602884421778201028c056a8481421ec87eeb158b8a33daa2209e842e02884d678b9d2e148945a71d40a305087eeb158b8aa88842ea84805633d827a1ec9de274785225169c6d015d6fe51f87ed000c166001a1ae04d890e242800275d942273a9dde7679ddaa8f947e0f587ee76c80566b3845e10b9de27478bd22218d8e308860a1398c69015c3d6777805622280ae74780a218281b102bc3d610c9de204b852e77a4003001a1ae059890a2438136509aa3e51f83d61fb80021289d5675480ae6b1888a0379d0e10c9d5a04b852e75840df01580a251a80de3f98fea41290c60e98b6e20b40af0f5845e10b9d5a7438bd22218d8e308946a31a915e458904a4319c4e0e94003001a1ae059aa3e0f5890a2439d7e76080ae3598dba36a9d867638bd22218c1e1de812e31a80026b2915e10b904a0e89d1102bc00664aa1ae059947e75c992ea8f83d630180820db9992069845e10b9d1206f80ae71941bf001a1ae04d9d6e1829d8630881662429d822439d7e2218bd274f87b22dda19a35d904e7639096450a1c619f41a7001816686b890a760947e75c81362439d7e75b87eea8f83d66b2888a0698432744860a028805606ccc460e641a76b283d6761847e04b852e7634167001816606981b213484ba74f41b38829d75069e1ce6eb416700186de0599de676284d26f0416705984ea517416775d84da6ed41532f080ca5874137030816607f837a04d813ea8f947e00187ee0bf808201181521db83b21709b5a36e8daaa77847d059c0c2174831d04dc0c21748329030c00604d80c23a79bce0549171010c1fe1c08042a9585c1030c00604d80c24f08dfe0018bfe05496fe0c7a2be97440c304d80c2176a86104dc37a0018136059978a03094863a782f287e869a38087e2069416706c8136001a1be16d814e05941b304d81520c841a71d98772a4841671fb86f21dba921054cb0a2bc8afe1c086b5053c5ca908831e0e18baa01041478449be20498a664be4137442813504ecf06ae14137001910e04d86f21fb4137001910e6f383862eaaa56a484133)) (q (ReplayFast.packedGroup 6 0x2f68a025b58e0e16f96b21cf81e63d08f4619b8e5634a8d2e5a0a5ee4158caa0eb922a7d6405753480565f896d9015c0365b8816e93b96b2aea80de5714037039803606096d60008e125b680565b98e8ab0888ea44d969a8a180aa88696b1060c036534800203980365b6825606080565b98e8a07f96b21cd8a1e5a641ff0bfa551060d6da06095c619da79e45290baa2e41834c78026534405716683425b582561cf874607f96b25a68e0aae685a68aaa1a617e403700080e63a280563ea80360609892088873e1d197fa5eaa2a655e422359186762a5a5c666291e647c987e095914e42e832a9d187ce6428e0a3c7ac4e852a0e9060c0560398036088aa4e0604223384822207f8599088d436593a78a5ed830656141ff2a18b1636587b6a1741836219642505940e9e7817aac797f656297a500de25a95faa5a1cc8182b2381fe0898e12166803660141ff61f98925fe872640f418395f873289681fe5ea987e060989107fe57e1cca25a07f8222089c59a6214223197889aa0b41ff16697b5015c0e6015a25a95f831a945aa5a1cc81fe08887265dc8a365fd422308897a68c59771088c65e088a2f65fd4223197836907fd7fa5ea966a61f405703981fe8d08055087c0023ed9df1015d7aa57c867608797721e6938a015421f2a1938a0da8732015c05654641ff07f821e5fe879a507805655e421f5078e4a197a4fa61f933a55e41ff3a2ac2223a914a38490ba67081fe5fd93ba4ce953907fc0021e687f20bca3963c3a85628f8cb6ad08059039ec3203981fe086d7e2534420319d8e4aa0ba4fa081a4225ac41ff00086763a2a862081807607fa82e0258fa6071805907fc1fe8f497a507fe8620818326b0797b6440a2ae47381f702a980501de862081a8a601fa34207d97a64e2ac1e01d9102925977107dc002a188206a29807e19d80be8c1a82e504897e01d87325fd872643840e700080be8c196425718e12a1882060c9ac1e5938c768d091a2ad495f1033c00260980ce61b80be58f80e661d867607d987a07f96d2a1882068d097a2a0b825661a41ff00080e661d80ee55c41fb7798a9a6a141f700080e661d80ce61b80be58f982607d96d2ad790da61a41f70008f360399826033986e0258fa661da862081a8ee0c99869039c002033986e609809661c80e65b4a8a607ce5aa078c90a1cb89b9039c00260980ce61b80be58faa8261e80960749871033c0e65fc80ce5b4a54255c40e7000982603396d20bc94061c980e661d8a861e9abf63828e12452986a42e82568aa81e20ca97a2021828a49240e7000982603396d2b25963eaeaa79e5e8914a42e93fa03940cf000982600580ce61d40e752d9735033d572000abfe5fc82ee609873a501819a466963e1948abe03980cd07bc2722a2865a641415b17e8ebe17b40db00081ca69d80da1b481ee07d8a025f8815a3a2abfe2c5a88e45290ba52d816e07c415b05680025e48652a70977a09881fa5ea928e8e490b252d41fb0008a025ef8b1a4e697920cb865232989b607e84ca5f28eea00681fe3798d061cbab2507fc65234885521bf41fb22781934cf8d4234e8d1d056c0025e48652a70977a4e68262085855e0568e663c181fa5ee81925eaa202404879600ca9f61cb8c9a874851e0439f36171a91680541fb0009792157815aa70aa025de41f707d97e257e41f700095ee194919a07d41ef69d81ee4e895bd07bc1ee4e897e25a841ef07293a200081ee5a541f7aff95e907cc0022a2978e5e6976e2c58ef6a9c872a085a556006a74a341979e3de808107bcfce9e740db4e89a7607280da07b81f607c95bd07dc1ee0369a7607d8016280960107dc1ee03681ca07cc66ea2b82569e993da4c5aa3ea8d93a907bc00203693a25a580ee2809799036c0025f893a269d81ee5a5979257b978e2c68a8aa23913631d80da3949785036c00269d95ee2c681ca036a50a8f141ef5f893a269d81ca07c81fa2c681ee07d41fb07b95f507dd5fa29c800257e85521cb97ce26b9d760879df258195ea1cc80323c1810d07cd5be07bc66e1cb9db1056d7ca19b8ae27ff80da348815a26197a9076c74a3d787d5074c2621d28339072c1ca5c197e253a41cb53aabfe00096f60749676005970e5bc8f565a181ca57441d34e894e9072c0de53a41b72908a66321417300092dd04bcfaa77c406b11f83b22f040632c28321001c17206d4003000800631b80624d180060bf81ca0188cea86d83228d1812e300890a13e84ee01a41cb01892b906dd3ae06d91f67bb41b706daa8d01ade2a78e9d3a7859e4a74283e601a877906fced23b78e6a3474063072806206f83fa6ea41bf0189e5610884f206f40b786983fa5654063072aa222e280b60e193ee018842102dc1d202d87de171870a00141d30728bb5073d58655ea87254641cb000856685e41c35f992e5056d9265f240b71088762001c00602d83fa159815a1aa81bd056c0b6001aa3e573802aab4800246b400705680060009419) (ReplayFast.packedGroup 6 0x51865a07e414701d811e044807e05181fb5838fd608c414701d80da044aa82040855a1cb959e036411f0368112aa08102156819603395c6196a79e1cba49901dc0ce01d96e2037c0da033807e5ac82fe0448f0603780e6344872e69a811d01dc00201f8112359811604998025838076853a49e0518fb610f92b901dc2f20448b3635980da01d8d121cb81f901fc112083a8a6a18807e23681120838202040aa8204180da4b1942ab0c8075080c0da08382020658112aeaaca6529420f08080ce5344203083821a04080ce0448106571aa825b88196036ac3208096d5086c0ce083931e06580daaea80e657180260238981065c0de033969a065820f8e58111065c0de54640cf04480de036819654680ce040aa82acc97b1033c0020378196546811203680ee5ec8e660719772033a9f5074c742b2c41cf15681ed065c172036411304581125b993a25614113036811603781725ed40df0008d6603781123eb8e46036411303781165f89585037c0da03780160368036037c0da39f80de8d080e606580de044a3425b880da040872668c95c62a2a591065ea025ac4113aa0a3425b840df03680de041aa82592a1a2600855a92240df39f8602036810206581c6037878e033cd22036aa0204480cd037c1ce58380de54e41cf073873204081d254e40c73b980c5074c692036a79e45290ba4ee94b60839719073c0da02b8101071c9ae1ce82ee1c98ef6466855e5a1a34a865909a09aa281065c00235980da3eda42e60081ce1ce87a2829417309c87420ce413725a860e8b7a5b9045c19600080da071813604582fe0c881723cd81e24d8419708d819600081d205c81c604582fe3cd93620c880da0788215074c17207182362ab82420748eea036821a3a1424304582fe0c7879246e423700080da3cd81723e98e45071c00203681723cd95fd065c022045417b845a79e59041730458f3603680960138171045c00205e81160658f363e98236071824108dc0023cd817a0458fa60659362036897a03980da00581ce77c411705e81960918115074cb3e3cd80da08d836207480e5045c0022ab80be5f8a9e604580da039874a09880da086833a92297fd091d3a2090c002065a8a605e8f364d88b3e036836254e872607fc90a26e4197036872e06541cf03687266004197000817a3cd81fd05ec1960068179065c0023cd80da02582223ea825e600417b036817a1cb9d7505ec0da0258a0204081965fd94165038b1605ea74a590ac965b54197065824228086ba03687be1cc832a093809608f81cd090c0da02581961ae87be1cc816e073c10229c8f3654e967e073a3c25344197036855253d935e065422735c86ce016416b2809881008c7864b48021057ceea031c72e60f40230318692008a9b904dc002025815d036c00204d82f24f883220c790521cc8002089810205a983a166983604d8a02891a872036416b00081364f8820904dc00255580025af8136090983a2808002089810260a8b1289193e29d2a7ae5f5978639b87868c48692031848e05a8fc1090c00203b983504dc0025af813660c8242aff97d5090c002089810203b9836280aa7260a4137000822604096be03b983603796263998f7a04d97d68c9968504dc00208996be03b9836399813508fe56605b89aa5d342372638b5d089c0025f89555036e3c25e1408f08da5cd015c55a4d6404f0408a02013a8d28e780560238102aff8039023c08e38285bd023e79e44da2861cba601015d886593ab925d18b1629c8fce2d2404f040822608f804e052964e50d97b63188206561808e0ca404f08980da0158a021b5a51a1d08b1e593943250e98862a2a79e00f865a31881ee06691320baa196013abd9036d7b64e2846a036951908fc1020898a0208fabfe546423f3968746a1c834e29c9641089c0de1658d5256180de280805a84591328b6a30a5464223005803504bc00204b410304082265fe410300082225b682ee60b8102624872608f988eac49646843823a5ea8e7e1a387a2209aaf2008a91108fd57a000982e1c98ef608896da0bb873a28080de61f96462c6822b8cb926e922422304098928e59579040d57a04093a25b64103000957a60b8102acc988d040c0020bb957a3be982e1cf8f365078222591823ea7087222ba9dbe9998a2238686525cf855a5ea909e163822a062828a1bb85f617b81021218e1e229853d08fd646081989208997fa8cb90268e482621d2a47e2858cbe0aa866e035973e08ac2265fe989299997aa8cb903247c9ea6623a19642a874a5ca94460624227aff9579088c0de55e40c716986921e183ee97f80c6123961d086c55a55f40e7039821a5b64183000ab9216240e71cb80020398b3e06081ff3eb9df1060c0ce03996de00d96e2015969a280a1a25b596b229c87fd039cb16015969a00d96e203394d203795c69e791368a180e6a3496b257690f1039c72e5b8969a03795c69e791328b696e63ba91368a18d662c5931a4c8a22aa3a8e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x55380fa8858ee61c98d12955405703e952e060805655387361c8a0a5015d52e06081be08c80fa19695aa2a295b201595e656e418308c952e56a8182065819f1e4954d065c73203e865a2a28369060c73208c80fa54b95aa56c81ce538412356c95aa065823206791328b6a19606081a654b81f61cc81fa5388122a8595ba1e5954d07ed90e1e495ba932954d07dc23203e95aa2a281be643805656e41bf03e94e21d09e05069c23256c95aa067913286580fa06993025389e061d2873a56ea42e55341a708c8732af38786538aa16553419f2b2a5ba009896a8519591060c23256a819e060818744ca5b9060c0fa08c865a54b81861cca1961e7823203e865a54b94e206087c1067d5aa56c819725a896e564a1460094183a858182553418778187b677c417b2cf8362aa095b105ac1468518141000c002069410f000810d056c0020d4407b000807902fc00202f402f000802d003c00200340b300080b1014c00201440bb00080b9017c002017401f000801d055c002570414f0008a9d051c0024bb41430008b3104fc002225413b000936104cc0025cc411f000a219045c0020844113000a855041c0024934103000925103dc00203d40ff000858903ec00255a40f30009515039c00254d40df0009561036c00253340d300094f1033c002559409b0009559024c0023ed408b0008fa9021c0023eb40830008fb101ac0021b4404f00087ad012c08a2bf8af22c2801a01a890e01280823a7404b01a8d163008902012a1a60218caa7d1804e49680fe36a8e2e347a1c2218a1f610b8c49021c00201a890e00680420228b0a2bc8afe025887a020c2fe1ad406b000801a010808a025806a9b79bce2668c1202488522808faa020406b00693c2000808a04f89060068042025a1a60bfa1ae92f8a75012c36e0dd804a01a80020db83760de80420228b0a2c18af22bf80964b39e923ea8ee2056406b2438dc6a414043006804a010a1a6030804a010a1a6022890e3008d1601a8e9d012c0f22438621010c04234580c2000804234e8d16022804a0f58f3635980920ac8bc202683b259e9de677a961a747404b0bf8089010c0423468c120304043022806a01091ae2438fd1010cd4e000808a01a8042243910e04f89060218cb62c28de65a4845e10c8c828708bae8ea8e2216485ba8ef804628e8a4203481a2012406b0558d4e053404332d808a42b8e9e3698daa024804201a8e9e0248af22bf8bc203e9f720ca89f2870404324085de010842a17185e28d9927651480ce8d5a1c1033d45287d408b0c8808a243890602580ce0db8c1286980da03780e62ef8bde00680022bb8afa29d8ceeaaa80fe3ea8fd103fccaa1ae90cd039cd46033a1a632089062438131037c002050813a4ad801a3518a75036c0ce8698c120db808a0368142ae192b63c28c820ed93b651440db0339f468698c120db808a243809600680da0008c820618fd1036c00200680ce7d18c120db808a24389060258df23798d4606140cf24380c1022c90e03380c2272808a87040cf23e8b0e023c002149407f1a285fd01dd4c683194c9013c6ba06f403700080964d8402701f8036009804e4e4a396560404f08880d9009c07600995c601396b200d807e0368726039a7f60408a8aaea87a65a68e0a43c96e238496d601d802657180da01f8036039a7f6040804e5ac8a8a1c987a638282568d58a3a864407700d802601f804e036810603b810201d96b25b88a861c9808e5b5a00e8a6408f01f8106040803603b802601d96e22a1804e5ac80da1c9a31501deca601f40370238076036802600d9895023c07603680265b7804e5ff807e02387368d08215023c0da01faa82040807601397fe0238216033abaa06740cf01d8026b2596dd023c0da01faa82040802601d96de01397fe0a4831a0678a8a0da866e62b9741009c07e013807603680265ff808e040919a26b865215380ce08587a21ef40cf0098076036808e0408016625804e5ff82ee1cea77205a408f000802601d80da01397fe01faa8202f9896ac4819d009c0260378096036808e00580cd009c0da01f80ee005802503bc59635440270099581037c0260139539009c0020368096040807e01380264ee80ee6008d521ba8a02583971a3f38179009c002025802602380ee033c0da1ce8096040807e26b968659286ea15495dd023c0da1ce81025a192c5009c00203b80261659429009c08e009823d01fc076045989a01f8096040407f045804e601807e036962a50d9686005964e62780fe561407f04580da5b9958601f964e013980679eabaa5ed407f045a25a6218b1229c8b4a44da28601fac96627407f04580da896988607d804f033807e0368222013abfe560407faff807d033c0ce000809601d811662681265b7aa8203b9895033c09601fc07655f404f01380d901dc07601f81121fc93b901dc07604780ce01f96b204480da03780e6a8796e1047c11201fa57e1e693a254e407701d811e04480da01f8196) (ReplayFast.packedGroup 6 0x1ac0160ef400300680023a2812d000c01a0008e0a3a28e12016a29a77c809209b805d006ce3e000ce8a006806a00080beb298131000c186055801a000818e0008232061801a2a58116651406b0618002055817e0068e8a03f806a063918a53792f61d0818a0d8807681440ff0618156006800203f818f462821503fc0be061801a000818e03f818a53687422ec40ff061801a0008a86af494de5398c561f287321cd80fe532418f3cd87462ec83624bd94dd061c15600094ea061950e06394c24bd8fee54080be08c418f061950e05594ea000817e06380be8dd950253b8a869f7418f05594ea0008186543874605f8e8a08c806a9f8a0521e494ed061c002006950605594ea4888e8a06194c2059aca6643950208c94fa25aa11e88fa5b9061d4ea05f8e8a4bd874254080be01d806a8144157000815602fa3d208c8186530ac0e6f194ee868950d061c1562cf801a00081861cc87a22ec8361061c0020558b3e00681864628361061c1568f480be00680023a28252868954a02094c9055c01a3a2821d046d50253b950e59f94c1006c1560068002063811a1a3abca7fe855200594c1046c002025815606381860068e8a08c8a960659ffa808a02617885ce02280c27fc981a1e8a1be8029f7e1b98119065c2322a58156025800215496aa36587a6046950d061c15600680960008e8a06381960618329065c01a500829a81a8daa573808aa44ab7d063c67219d8232005abca530418717985de513417f19c865e53a415702580023a2817e055a06601a829e08e81868a69cd2392805a29eab52468a28606385c681281ea88c8b227f280663bbabbe875859d055c00205f80963a2815601a85e2061818f0308d0652b805a0129931061c29e549803a0059532b2994c505fc67219781c9055c09681a801a7fe80020f180c27ae8dba817840a07288ea540411b025981aafc95463b9916d000c0b200080960378a8602e981a1e980e5000c0d204080b23a280ce315800203c86660468156007806a01e816681480fe036874e0394157040823a18b411b03480ce3158e8a331815602f80b9000c0d20338c5602c8e8a39f87a203f80e6046800205f81561a3995e667aaf2a3e9466368415704a81566dc417f02c8e7e0338c56040aa4208c801e19e8ef658e8866016400302c87a239f810205f8cc6ab98bf2000886694d411b03480ce3158e8a8328cc6a908232007867a99f8ef658e805903fc2fe356803203f8f0e045848e805811a808418388ea7c21f3400f00d805a3848182a188206b078c7644091a2473800e05987f204080aa490416701d8699003c0be08c80962cf8036003836205986763a58b5a3148025060c05a02f823200d80da0608992539418302f823200d80da19d8096537805a3848a9601d818286894c6392855a1cb9865060c0da09494c904dca9a02080be08c803619d80962cb8d121cb9de66a182f2532a0c25398076094408302f82320258036ac480820168a9a436955201d8172344872e5448cde779408302f823219d8e1299b407701e80361ea87a2020873202f83461e5833a02f82320d180760168a9a063407719d833a01d408302f823202594deac48796552407b02580ce02f823200d87aa1e8879603680f20398056009a70eae9405702f82322aaaa4642f89b100dc03656e807a1e88082553805602f825203e408300d95ba868807b54b805602f823203e865a00d95ba025817a4a4855a01e954e1c887c608294e101ec05600d95ba025817a03e812605c94e100dc05602f8232025817a4a480fa156808200d952e196a302538869a9d4819d00dc0568f48056025817a00d959234980fa15694e201eac59020d29203e87321d2869a53840373cd805625e8035015d5aa03e807a020952e04895ba015954eaea8232b2980565538ef6020952e01e95aa03e94e29a6939626b902212aa2869a24057015a80608c405703e95aa01e808254b812256e8f060bf805656c8a8a19682669f6a79e538913a452879a4fca39242e8d4e0ad94b61f6a6fa61380d6542854e39c851a3c38465048d61200e408301e805656c8082553981a04b408302080fa56aa79e44ca1968cba3c2538408301595b256a80fa08c803a0a095ba0c694e2606954e46689ae194ac2a4d0405735981220208092015408303e855a0488232020954e1c890d204d94e1020cd66868808104dd5aa04882322a28d660208092015a42e0604123359808256a95b203e809204894e204d954e05dc1d20714137020809204894e256c80fa90b817254b412303ea5160cc408356e95aa03e803a56e808256a95b203e829e0158122564896a04d818696e954e05d913291baa2e5384123020829e01595ba03e8122069874a06594e1069c29e0208122069805656a8a8a56c80faaf394e2098a59d069c08203e81a6781850a1f041a703e87b604c419705d95aa56c81a690b95ba065818725a8a2606141a703e95aa2a295b2553818256e8136065c1ba5644183)) (q (ReplayFast.packedGroup 6 0x118eb611788c217fa6167dc8afe0788321011caae96a869239b8049010c00200a80963a2817ab2f8aae96a8046010404b66c81e20c8832a0be997258740471a4804639b872e0788d120c8832a77982fa58780a60ee85d2914404711e9c1d010c002025872e04f80f675d402f010802a2809a3208c804600880065399212000805a84591368a191328b68a723a2800a00b94ca0da99e20d39bfa1c987a695c866e0898e563938e1633494c206394dd011c002001802a68c8a02016a11644ca19608c808e010a32e014802e93f82e201185ae55480021cb993a37b8a0e038404700a9a3208c8006280805a84591328658042014802e93f82e20128b161a48a7244d8c767e1828a39b99360ee843e0328045014c02200a404b00a9a3208c8a020168692010802209880028459132865a32e44ea3922cf8006554811a19b928e95281da774a7aa00980d610780860818ca606c4043000872e000802a280805a84591328659a3208c80428cb8b161a48a7244d8c767e1a1a239b9df276c8f7a19b954a53b98ae16c8a4216b8c9e40b983d010c00200a8a02016a1a200194ca1c99df23deaa72537402b000803603f801f0008036005800600781165328ef601a8b3e77ca2560248e0a384805a012a2a9007c002005800604b94e6016859a9e9802d006c09600d800219d8006006954aa7094dd006c08204d800d000c02a00d80b2010801a007811e039872a0428001006c04202c801a86880e5006c0960338d1200a804200d810202c8ef61ca9de66d68ac24c9801a3018c022ff99ee01699ba081807d010c02a00d800603680b203c8042025807a0338d1201480e61ca874e0159de60098ac2ad28c52826405301080960338d1200a810202c807a00180da03c827200d8b2a041a7d616385b6014806629299d1019c2fe2cd8d5a24f405302f823219a8a963928bc60c0805a2708b1a384a82e2c89776019919e46891b242088068a1901618a8f220ad8c2e3bc8eee9689125010c02a00d8052007402b00180da04080b2399aa820378b1600a80e60bf831e081a1a2a0182329eaa3c605680d6034a9f600c84fa355402b010809a00a80ce02caa82037872a1ff8d1202e9de629b8a721e88cde016404302caa820378e6600180da01080f2280805a022a756039408ba8080b1010c0b23998042a8080e5010c02a02caa8239980420a086a614c80ce0378b1600981424e1404300a80ce02caa820378b163f7823100ac0b2aa0a33e014400702a860200180b2040815601480ba00780fa010810202c82f2916802a1ca80e63c1825a06b404302c810205580de180ac9608c8a8a0998a020168e6601480ce2c580ba0bc8206093822e010a77a44d913a44f8c768e4918627a8f1e382808a039879a4108f064fca6fa79a98da1728cf634882ae0aa8d9a05680d6153907e034408b18080b204081561ca80b9010c14606a8169001c006010aa8205f404302a8042022a862551a22e1c98736081823a6468231022c126001404300180aa2cf808a08c80421fc80a205280369e2811201640a300180421fc93f21e680aa022823231882062cf814e33d80c201680a204440c300180424fc8b3e1e6814e33d808a08c80aa31882069e28036028ce661fc93f21e682f2916802a3b58b25010c08a08c80aa9e7913a44f91864538c62081abaa0018042552990e1ea953e0288036280805a0319662348a9bd028e78a847aba604c8059010c2329e7913a4538c62081939200da78a847805a3828042282408bb29800702a800608c80be896a57e0168732022ac9600d408b1978e1266288ea56b40071cb80aa439800603095ad001c0aa099865a0488a8a9e7abaa4a7913a45295528e490ba0ad87ce1f680d61cc854e68599c6543808a00da78a0018059022c6ba32a80a1001c0aa3188206096a79e44e8b3e280803602288ea82c80063828a427a78d89030c096a29813a07f95b502ae3c203c80aa3a280c2025a8a607c8179030e3c203c872e059a3c203c952602a8a02016a11645290bab25823248c82f2030821647581ca057981634495321cc9de639997c60538ed6450a8f206d8355030c0f2280805a845914a42eac9608c80c252d81c9030ccaa1ae83d6280805a84591368a1814a54c8f623838e0ab25823229f81622f68d063598e8a48c922e0bc8b3a0028d0e030838e2598e063b68a3224f8c1a06141678f080f254980aa280805a84591328b6ac9608c8a7e2c68e8a48b800a544872695c87a62f68e0ea9c82160599532966a222079a3e2334842619b8e56063ccaa061e5ee7784167280805aa9c939208541130bc8b3a3c193f24288cfe0448a3ead08cb502ac0368f0817e549ac2244da28605980f20bca76277c805a02280aa049951105fc2f20cba76200341678f0872e03c4157aa0816504cce0a86a802504bc34253940ff3a280fe3a28016536a2ae8d09546022825d03fec3203f4117a0182320bf8e8a9d8a1a2049805a11ca78a07780ff005800d) (ReplayFast.packedGroup 5 0x44ca79e549aa820138251002c0020038046005800e0078012000865a002aa82a70954600fa35d005c012001829e000800e1d082fe1968022005400f0078b36001921600682fe3c1800e01690a200eaa8201d8a9aab0a7d633f85b6ad081c100ec0120008006536831e0818c61003c01e00680060048002276800e536a426318400faa0800d006c0120008006532abaa536aa82006401f0048002196801e3ba87463968cf1007c002004865a00194e640795520bf802e008829e005c3460058e0a0124017004a762007401308ca80608c801602f8022001a3fe08c80160088002001803a54c94e655492f6160801200d4017005805200d40170108002001801601581165324057008800600080165318e4a1978ef61c9a4fa37a91a9014c042280805a03ba11645290ba2af8e6608e86be21680021cb805260f8d126058ee677987328799661014c02200080065378216a018582552404300180be5368022549805200d80ee0108189014c00602f94da0058001012c72e060401f000872e007403f196874229f8b2a9dca11607ba836318803e0ba9132422a19602782a5007c05a008800200a801e010804a544ab1205d8036aa09525012c01e0008032aa08047005803500ccf060009df21e58032156810e75d404305c8001007c2620a78b1a0088002010801e9f68e5e3848036aa0818a0cd805d007c022085809601795260cd801d010c29e008800219d865a10980360cd821500ac05a29f829e0088002002802e00a804219d865a109866e00d922e54c821632a8eea025952645ba5560d3a2c67788e0e3858dc1010c02e00880028bd87ce0d890aa025952698995ad00ac02e098802900bc02200087421d2953100ac33a000402300a8e6e000800600b8a021a49a3201682322c68042536927a011802276c866e540804a5518ef61ce82ee08a404b0bf85a6ae68ae60ee8151008c02a010802e00087260089545011c0021cb8046382802a68c8232001802e01094da0988a020168a7e2c686920009db26b382a264789ea56b90fa868a1968a09545011c02e010802a280805a2c68e0a68c823200194da09880d64038206014808e39b80020118eba391404749e84020c7404300a8a020168b1a68c82321a48e8a0008006025817a01080d601192169789c1e09882064cd40470148aae96a9a321a48e6e011812a0129ca9014c24e01b8329012dcce0a2808e0ea8fe22bf9312176831d011ecbe2aba5aa68c86920238e6e))) (q (q (ReplayFast.packedGroup 3 0x380120ca400303a8001005c56a000400b0028321004c22e09381a2000400f0758001002c2fe0be832a8e6843e5738396aa590ad001c16e000c022000800600294c6011800e008800a00194c6004800200595269e791320ae801a085801e0668ade0098a021cb8029009d2322278d4a0648d225479bda009401f008800a005801a085800e00194c61cc969e00b401b008800a54980020038006531801a00b872e00c401b0008022001800a02b94c5005c022002800653180120a783460008b3e025aa820d8802e0ce400f008800600294c6004829e0009512ac4a32e00da196) (ReplayFast.packedGroup 1 0x1a4ee0c88af22bf8062000801602d95a5000c0060c882fa93b800a188a39a0038002001836e01c400f)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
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
  have Z247:=m.sepC 5 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z482:=zl 9 0 [8,11,13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z738:=zu 14 0 [12,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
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
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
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
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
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
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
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
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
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
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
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
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3412:=zb 9 0 (by decide)
  intro h8 h16 h22 h62 h64 h78 h80 h87 h90 h94 h102 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u109 (R u102 (R u78 (zu 45 1 [44,37,13] (by decide)) 78) 102) 109)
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
  have good : Claims4 f s33709 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 9 3 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1000,(zp true [31,62] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [28,35,59] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.1.2.2.2.1,(zp false [5,20,27] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z179,(zb 41 2 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),Z179⟩,⟨(R u87 Z1180 87),(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u102 Z1981 102),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2731,(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z455,(R (zp true [7,11] [16] 0 0 (by decide)) u8 8),Z455,Z455⟩,⟨Z1360,(zp true [11,26,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R Z2204 u110 110),(zp false [23,54] [40] 1 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,19] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1509,(zp true [19,26,41] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk109.1.2.1.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 0 (by decide)),(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.1⟩,⟨Z1023,(zp true [38,41] [32] 0 1 (by decide)),Z1023,Z1023⟩,⟨Z1772,(zp true [31,38,59] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,27,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 47 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u87 Z1198 87),(R (zp true [7,28,41] [] 0 0 (by decide)) u8 8),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2021,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),Z2021,Z2021⟩,⟨Z2818,(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u90 Z499 90),(R (zp true [7,28] [16] 1 0 (by decide)) u8 8),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1409,(zp true [11,35,41] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [29,39] [40] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z749 u16 16),(zp true [14,59] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,(zp true [19,35,55] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R Z2456 u64 64),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3234 u64 64),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 26 0 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1041,(zp true [47,62] [32] 0 1 (by decide)),Z1041,Z1041⟩,⟨Z1847,(zp true [35,41,55] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2661,(zp false [6,17,20] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(zb 55 2 (by decide)),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1246,(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),Z1246,Z1246⟩,⟨(R u102 Z2079 102),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2852,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1437 u26 26),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u22 Z895 22),(zp true [26,31] [16] 1 0 (by decide)),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1608,(zp true [26,28,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u49 Z2505 49),(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3297,(zp false [20,23,30] [] 0 0 (by decide)),Z3297,Z3297⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨(R u22 Z1105 22),(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1882,(zp false [3,18] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2678,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2678,Z2678⟩⟩,⟨⟨Z380,(zb 61 0 (by decide)),Z380,Z380⟩,⟨Z1306,(zp true [11,14,31] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2880,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z605,(zp true [11,31] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1456,(zp true [14,31,38] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨Z2294,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z2294,Z2294⟩,⟨Z3096,(zp false [17,27,39] [] 0 0 (by decide)),Z3096,Z3096⟩⟩,⟨⟨Z972,(zp true [28,38] [32] 0 1 (by decide)),Z972,Z972⟩,⟨Z1636,(zp true [26,41,55] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3321,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 11 2 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.1⟩,⟨Z1004,(zp true [35,41] [16] 1 0 (by decide)),Z1004,Z1004⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [28,41,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z186,(zb 42 0 (by decide)),Z186,Z186⟩,⟨(R u87 Z1184 87),(R (zp true [7,26,28] [] 0 0 (by decide)) u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R u102 Z1990 102) u110 110),(zp false [9,53] [40] 1 0 (by decide)),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [7,14] [16] 0 0 (by decide)) u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1365,(zp true [11,28,38] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u62 Z2958 62),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [14,31] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1515 u94 94),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R Z3153 u126 126),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 4 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1028,(zp true [38,62] [32] 0 1 (by decide)),Z1028,Z1028⟩,⟨Z1781,(zp true [31,41,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2645,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2645,Z2645⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 48 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u22 Z1212 22),(R (zp true [7,28,62] [] 0 0 (by decide)) u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2046,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u80 80),Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1413,(zp true [11,38,41] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk43.2.2.1.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R Z774 u80 80),(zp true [19,28] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1585,(zp true [19,41,55] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R (R Z2460 u16 16) u64 64),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3241,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 27 1 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨(R u87 Z1083 87),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1856,(zp true [35,47,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2666,(zp false [6,20,53] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z331,(zb 57 0 (by decide)),Z331,Z331⟩,⟨(R Z1275 u26 26),(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2085,(zp false [17,54] [46] 0 1 (by decide)),Z2085,Z2085⟩,⟨(R Z2861 u64 64),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,59] [16] 1 0 (by decide)) u8 8),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u90 Z1443 90),(zp true [14,26,28] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.1.2.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3073 u64 64),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 Z929 90),(zp true [26,38] [32] 0 1 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u87 Z1612 87),(zp true [26,31,47] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3307,(zp false [20,23,54] [] 0 0 (by decide)),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z139,(zb 33 4 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z139⟩,⟨(R u22 Z1109 22),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1887,(zp false [3,53] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z395,(zb 61 4 (by decide)),Z395,Z395⟩,⟨(R u90 Z1341 90),(zp true [11,19,26] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,39] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2884,(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R Z614 u80 80),(zp true [11,41] [16] 1 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1464,(zp true [14,35,38] [] 0 0 (by decide)),Z1464,Z1464⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3100,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3100,Z3100⟩⟩,⟨⟨Z986,(zp true [28,55] [32] 0 1 (by decide)),Z986,Z986⟩,⟨(R (R Z1649 u16 16) u64 64),(zp true [26,55,62] [] 0 0 (by decide)),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,17,27] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3325,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z1009,(zp true [35,47] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1731,(zp true [28,47,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z190,(zb 44 1 (by decide)),Z190,Z190⟩,⟨(R u87 Z1188 87),(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R (R u102 Z1995 102) u110 110),(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2787,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [7,19] [16] 1 0 (by decide)) u8 8),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1382,(zp true [11,28,62] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk43.2.1.1.1.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨(R u90 Z2982 90),(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(zp true [14,35] [32] 0 0 (by decide)),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨(R u22 Z1521 22),(zp true [19,28,55] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(zp false [18,20,23] [] 0 0 (by decide)),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 2 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨Z1032,(zp true [41,59] [32] 0 1 (by decide)),Z1032,Z1032⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,55,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2649,(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z275 78),(zb 51 1 (by decide)),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2054,(R (R (zp false [15,57] [46] 0 1 (by decide)) u16 16) u80 80),Z2054,Z2054⟩,⟨Z2834,(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1421,(zp true [11,41,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [19,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u87 Z1600 87),(zp true [19,47,62] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [3,27,53] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3252,(zp false [18,30,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 28 4 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨(R u22 Z1097 22),(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1867,(zp true [38,47,55] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2670,(zp false [6,30,53] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z336 87),(zb 59 1 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1280,(R (zp true [7,41,62] [] 0 0 (by decide)) u8 8),Z1280,Z1280⟩,⟨(R u102 Z2089 102),(zp false [18,23] [40] 1 0 (by decide)),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2866 u64 64),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z579,(R (zp true [7,62] [32] 0 0 (by decide)) u8 8),Z579,Z579⟩,⟨Z1448,(zp true [14,26,47] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3077 u64 64),(zp false [17,23,39] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(zp true [26,55] [16] 1 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1616 87),(zp true [26,35,38] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R Z3311 u126 126),(zp false [20,27,39] [] 0 0 (by decide)),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩⟩,⟨⟨⟨Z165,(zb 35 5 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),Z165⟩,⟨(R u22 Z1113 22),(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp false [5,23] [40] 1 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z405 u80 80),(zb 62 1 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u90 Z1348 90),(zp true [11,19,41] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2176,(zp false [23,24] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2888,(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2888,Z2888⟩⟩,⟨⟨Z618,(zp true [11,47] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1471,(zp true [14,35,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3104,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3104,Z3104⟩⟩,⟨⟨Z992,(zp true [31,35] [16] 1 0 (by decide)),Z992,Z992⟩,⟨Z1658,(zp true [28,31,47] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3339,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 5 (by decide)),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.2.2⟩,⟨Z1019,(zp true [35,62] [16] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1755,(zp true [31,35,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,27,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 47 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1193 87),(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2012,(R (R (zp false [15,24] [46] 0 1 (by decide)) u16 16) u80 80),Z2012,Z2012⟩,⟨(R Z2809 u23 23),(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [7,26] [16] 1 0 (by decide)) u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1394,(zp true [11,31,55] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.2.2.1,(zp false [27,54] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u90 Z2992 90),(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z738,(zp true [14,41] [32] 0 1 (by decide)),Z738,Z738⟩,⟨Z1572,(zp true [19,31,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,20,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 24 1 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1037,(zp true [47,55] [32] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1833,(zp true [35,38,55] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2653,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z2653,Z2653⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(m.conC 3 (by decide)),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u87 Z1235 87),(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R (R Z2072 u8 8) u38 38),(zp false [17,20] [46] 0 1 (by decide)),(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,⟨Z2844,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,41] [16] 1 0 (by decide)) u8 8),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1431,(zp true [11,55,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk43.2.1.2.1.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [19,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1604,(zp true [26,28,35] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3262,(zp false [18,51,54] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 31 2 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨(R u22 Z1101 22),(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1878,(zp true [47,55,59] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2674,(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2674,Z2674⟩⟩,⟨⟨Z344,(zb 59 4 (by decide)),Z344,Z344⟩,⟨(R u90 Z1286 90),(R (zp true [7,55,59] [] 0 0 (by decide)) u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2093,(zp false [18,51] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨Z2873,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2873,Z2873⟩⟩,⟨⟨Z589,(zp true [11,19] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R u90 Z1452 90),(zp true [14,28,35] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,6,17] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3087,(zp false [17,23,57] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨(R u87 Z968 87),(zp true [28,31] [16] 1 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1625,(zp true [26,35,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3315,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z175,(zb 38 4 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z175⟩,⟨(R u87 Z1176 87),(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u102 Z1973 102),(zp false [5,57] [40] 1 0 (by decide)),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 62 5 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [11,26,35] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2196,(zp false [23,30] [46] 0 1 (by decide)),Z2196,Z2196⟩,⟨Z2892,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,62] [16] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1503,(zp true [19,26,28] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u62 bk45.2.2.2.1.2.1 62),(zp false [17,30,53] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.2.1 62),(R u62 bk45.2.2.2.1.2.1 62)⟩⟩,⟨⟨Z996,(zp true [31,55] [16] 1 0 (by decide)),Z996,Z996⟩,⟨(R Z1673 u94 94),(zp true [28,35,38] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,18,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3359,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 9 4 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.1.2.1⟩,⟨Z1001,(zp true [35,38] [16] 1 0 (by decide)),Z1001,Z1001⟩,⟨Z1678,(zp true [28,35,62] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z181,(zb 41 3 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z181⟩,⟨(R u87 Z1181 87),(R (zp true [7,19,55] [] 0 0 (by decide)) u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u102 Z1982 102),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2734,(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z459,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),Z459,Z459⟩,⟨Z1361,(zp true [11,26,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2205,(zp false [23,57] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z2942,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,26] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1510,(zp true [19,26,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 1 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1024,(zp true [38,47] [32] 0 1 (by decide)),Z1024,Z1024⟩,⟨(R u102 Z1774 102),(zp true [31,38,62] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 10 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u87 Z1199 87),(R (zp true [7,28,47] [] 0 0 (by decide)) u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2022,(R (R (zp false [15,33] [40] 0 0 (by decide)) u16 16) u80 80),Z2022,Z2022⟩,⟨(R u87 Z2820 87),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z500,(R (zp true [7,28] [32] 0 0 (by decide)) u8 8),Z500,Z500⟩,⟨Z1410,(zp true [11,35,47] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [29,51] [40] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk43.2.2.2.1.2.2,(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨Z750,(zp true [14,62] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1579,(zp true [19,35,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R Z2457 u16 16),(zp false [3,23,30] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3235 u64 64),(zp false [18,27,51] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 26 2 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.1⟩,⟨Z1042,(zp true [55,59] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1849,(zp true [35,41,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2663,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2663,Z2663⟩⟩,⟨⟨Z328,(zb 55 3 (by decide)),Z328,Z328⟩,⟨Z1247,(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),Z1247,Z1247⟩,⟨Z2082,(zp false [17,30] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨Z2853,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,55] [16] 1 0 (by decide)) u8 8),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u90 Z1440 90),(zp true [14,19,55] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.2.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3047,(zp false [17,20,51] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R Z907 u26 26),(zp true [26,31] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u87 Z1609 87),(zp true [26,31,35] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.1.1.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3298,(zp false [20,23,39] [] 0 0 (by decide)),Z3298,Z3298⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 33 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨(R u22 Z1106 22),(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1884,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1884,Z1884⟩,⟨Z2679,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2679,Z2679⟩⟩,⟨⟨Z383,(zb 61 1 (by decide)),Z383,Z383⟩,⟨(R u90 Z1335 90),(zp true [11,14,35] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [20,23] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2881,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z606,(zp true [11,35] [16] 1 0 (by decide)),Z606,Z606⟩,⟨Z1457,(zp true [14,31,41] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨bk45.1.2.2.2.2.2,(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3097,(zp false [17,27,51] [] 0 0 (by decide)),Z3097,Z3097⟩⟩,⟨⟨(R u87 Z979 87),(zp true [28,41] [16] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1646 u16 16),(zp true [26,47,55] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2522,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2522,Z2522⟩,⟨Z3322,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 11 4 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z1005,(zp true [35,41] [32] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [28,41,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2574,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z2574,Z2574⟩⟩,⟨⟨Z187,(zb 42 2 (by decide)),Z187,Z187⟩,⟨(R u87 Z1185 87),(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R u102 Z1991 102) u110 110),(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u80 80),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u102 Z2763 102),(R (R (zp false [15,18,24] [] 0 0 (by decide)) u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1367,(zp true [11,28,41] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨bk43.2.1.1.1.1,(zp false [24,51] [40] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u62 Z2963 62),(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u78 Z702 78),(zp true [14,31] [32] 0 1 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1516 u94 94),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [3,18,51] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨(R u62 Z3163 62),(zp false [17,53,54] [] 0 0 (by decide)),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 5 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨Z1029,(zp true [41,47] [16] 1 0 (by decide)),Z1029,Z1029⟩,⟨bk43.1.1.2.1.2.2,(zp true [31,41,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2646,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2646,Z2646⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 48 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u22 Z1214 22),(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2047,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [7,31] [32] 0 0 (by decide)) u8 8),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1418,(zp true [11,41,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk43.2.2.2.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R Z775 u80 80),(zp true [19,31] [16] 1 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1588,(zp true [19,41,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨Z2478,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2478,Z2478⟩,⟨Z3242,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z87,(zb 27 3 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z87⟩,⟨(R u87 Z1084 87),(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1858,(zp true [35,55,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2667,(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z332 87),(zb 57 3 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1276 u26 26),(R (zp true [7,41,47] [] 0 0 (by decide)) u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u102 Z2086 102),(zp false [17,57] [40] 1 0 (by decide)),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2862 u64 64),(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,59] [32] 0 0 (by decide)) u8 8),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1445,(zp true [14,26,31] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.2.1.1.1,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3074 u64 64),(zp false [17,23,27] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z932 u86 86),(zp true [26,41] [32] 0 1 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u87 Z1613 87),(zp true [26,31,55] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3308,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z141,(zb 35 0 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z141⟩,⟨(R u22 Z1110 22),(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1888,(zp false [3,54] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z400 u80 80),(zb 61 5 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u90 Z1342 90),(zp true [11,19,28] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2885,(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z615,(zp true [11,41] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1466,(zp true [14,35,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3101,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3101,Z3101⟩⟩,⟨⟨Z989,(zp true [28,59] [32] 0 1 (by decide)),Z989,Z989⟩,⟨(R (R Z1650 u16 16) u64 64),(zp true [28,31,35] [] 0 0 (by decide)),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3326,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 2 (by decide)),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z1016,(zp true [35,55] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1745,(zp true [31,35,38] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z191,(zb 44 2 (by decide)),Z191,Z191⟩,⟨(R u87 Z1189 87),(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1996,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),Z1996,Z1996⟩,⟨Z2795,(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [7,19] [32] 0 0 (by decide)) u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1383,(zp true [11,31,35] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.1.2.1.2.2.2,(zp false [27,51] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2986,(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u80 80),Z2986,Z2986⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(zp true [14,35] [32] 0 1 (by decide)),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u62 Z1523 62),(zp true [19,28,62] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,20,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 23 0 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z1033,(zp true [41,62] [32] 0 1 (by decide)),Z1033,Z1033⟩,⟨bk107.1.1.2.2.1.1,(zp true [31,55,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2650,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),(zb 51 4 (by decide)),(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨(R u87 Z1232 87),(R (zp true [7,31,55] [] 0 0 (by decide)) u8 8),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2055,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u80 80),Z2055,Z2055⟩,⟨Z2840,(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,38] [16] 1 0 (by decide)) u8 8),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1422,(zp true [11,47,55] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,18,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [19,38] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1601,(zp true [19,55,59] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R (R Z2485 u80 80) u110 110),(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3258,(zp false [18,39,51] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 5 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1098 22),(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1870,(zp true [41,47,55] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2671,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u87 Z340 87),(zb 59 2 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1281 90),(R (zp true [7,47,55] [] 0 0 (by decide)) u8 8),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u102 Z2090 102),(zp false [18,23] [46] 0 1 (by decide)),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2867,(R (R (zp false [15,24,51] [] 0 0 (by decide)) u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1449,(zp true [14,26,55] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk107.2.1.2.1.1,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3078 u64 64),(zp false [17,23,51] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z960,(zp true [26,55] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1617,(zp true [26,35,41] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R Z3312 u126 126),(zp false [20,27,51] [] 0 0 (by decide)),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩⟩,⟨⟨⟨Z172,(zb 38 0 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z172⟩,⟨(R u22 Z1114 22),(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp false [5,27] [40] 1 0 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 62 2 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R u90 Z1349 90),(zp true [11,19,59] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2177,(zp false [23,27] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2889,(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2889,Z2889⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [11,55] [16] 1 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1477,(zp true [14,35,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(zp false [3,17,20] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z993,(zp true [31,35] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1660,(zp true [28,31,55] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3351,(zp false [20,53,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 0 (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.1⟩,⟨Z1020,(zp true [35,62] [16] 1 0 (by decide)),Z1020,Z1020⟩,⟨(R Z1756 u38 38),(zp true [31,35,59] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨bk113.2.1.2.2.1,(zp false [5,27,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 47 1 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u87 Z1194 87),(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2017,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),Z2017,Z2017⟩,⟨(R Z2810 u23 23),(R (R (zp false [15,18,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1395,(zp true [11,31,59] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z2993 u126 126),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [14,47] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,(zp true [19,35,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3211,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 24 2 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.2.2⟩,⟨Z1038,(zp true [47,55] [32] 0 1 (by decide)),Z1038,Z1038⟩,⟨Z1837,(zp true [35,38,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2654,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z2654,Z2654⟩⟩,⟨⟨Z300,(zb 54 5 (by decide)),Z300,Z300⟩,⟨(R u87 Z1236 87),(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u102 Z2076 102),(zp false [17,23] [40] 1 0 (by decide)),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2846,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2846,Z2846⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1432,(zp true [14,19,26] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [19,55] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1605,(zp true [26,28,41] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3263,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 31 4 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨(R u22 Z1102 22),(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1879,(zp true [47,55,62] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2675,(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨(R u87 Z345 87),(zb 59 5 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1287 90),(R (zp true [7,55,62] [] 0 0 (by decide)) u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2094,(zp false [18,53] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨Z2875,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,26] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1453 90),(zp true [14,28,38] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,6,18] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3089,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u87 Z969 87),(zp true [28,31] [32] 0 1 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1626,(zp true [26,35,62] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.2.1.1.2.2,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R Z3316 u126 126),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨Z176,(zb 39 2 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z176⟩,⟨(R u87 Z1177 87),(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u102 Z1975 102),(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7] [16,32] 0 1 (by decide)) u8 8),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [11,26,41] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2201,(zp false [23,39] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,62] [32] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1505,(zp true [19,26,31] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z997,(zp true [31,55] [32] 0 1 (by decide)),Z997,Z997⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [28,35,41] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,18,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3384,(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 11 0 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.1⟩,⟨Z1002,(zp true [35,38] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,38,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.1,(zp false [5,20,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z184,(zb 41 4 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z184⟩,⟨(R u87 Z1182 87),(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u102 Z1985 102),(R (R (zp false [9,15] [46] 0 1 (by decide)) u16 16) u80 80),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u62 Z2736 62),(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z463,(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),Z463,Z463⟩,⟨Z1362,(zp true [11,28,31] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R Z2206 u110 110),(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2946,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1513 u94 94),(zp true [19,26,55] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.2.1.2.1.1,(zp false [3,18,20] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z35,(zb 18 2 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z1026,(zp true [38,55] [32] 0 1 (by decide)),Z1026,Z1026⟩,⟨(R u102 Z1775 102),(zp true [31,41,47] [] 0 0 (by decide)),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2626,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 47 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1200 87),(R (zp true [7,28,55] [] 0 0 (by decide)) u8 8),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2043,(R (R (zp false [15,33] [46] 0 1 (by decide)) u16 16) u80 80),Z2043,Z2043⟩,⟨Z2821,(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u90 Z501 90),(R (zp true [7,28] [32] 0 1 (by decide)) u8 8),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1411,(zp true [11,35,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk43.2.2.2.1.2.1,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z772 u80 80),(zp true [19,26] [16] 1 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1582,(zp true [19,38,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [3,23,51] [] 0 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(zp false [18,27,53] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 26 4 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.2.2⟩,⟨(R Z1068 u23 23),(zp true [55,62] [32] 0 1 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1850,(zp true [35,47,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2664,(zp false [6,17,53] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z329 87),(m.conC 9 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1253 u86 86),(R (zp true [7,38,41] [] 0 0 (by decide)) u8 8),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2083,(zp false [17,51] [46] 0 1 (by decide)),Z2083,Z2083⟩,⟨Z2856,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,55] [32] 0 0 (by decide)) u8 8),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u90 Z1441 90),(zp true [14,19,59] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3052,(zp false [17,20,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u90 Z923 90),(zp true [26,35] [16] 1 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1610,(zp true [26,31,38] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3299,(zp false [20,23,51] [] 0 0 (by decide)),Z3299,Z3299⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 2 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1107 22),(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1885,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1885,Z1885⟩,⟨Z2680,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2680,Z2680⟩⟩,⟨⟨Z391,(m.conC 7 (by decide)),Z391,Z391⟩,⟨(R u90 Z1336 90),(zp true [11,14,55] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2882,(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z612 u80 80),(zp true [11,35] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1458,(zp true [14,31,55] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3098,(zp false [17,27,53] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R u87 Z980 87),(zp true [28,41] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1647 u64 64),(zp true [26,47,62] [] 0 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3323,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 11 5 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1007,(zp true [35,41] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [28,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2575,(zp false [5,23,27] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z188,(zb 42 4 (by decide)),Z188,Z188⟩,⟨(R u87 Z1186 87),(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R u102 Z1993 102) u110 110),(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u102 Z2772 102),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [7,14] [32] 0 0 (by decide)) u8 8),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1371,(zp true [11,28,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.1.2.2.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z2970 u26 26),(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(zp true [14,35] [16] 0 0 (by decide)),(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R Z1517 u94 94),(zp true [19,28,35] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [3,18,53] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨(R u62 Z3165 62),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 20 0 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z1030,(zp true [41,47] [32] 0 1 (by decide)),Z1030,Z1030⟩,⟨bk43.1.1.2.2.2.2,(zp true [31,47,55] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨Z2647,(zp false [5,51,53] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 48 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u22 Z1216 22),(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2048,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),Z2048,Z2048⟩,⟨(R u87 Z2831 87),(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1419,(zp true [11,41,55] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,18,27] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z776,(zp true [19,31] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1591,(zp true [19,41,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2482 u110 110),(zp false [3,27,33] [] 0 0 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3244,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z88,(zb 28 0 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z88⟩,⟨(R Z1093 u86 86),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1859,(zp true [35,55,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2668,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z333,(m.conC 2 (by decide)),Z333,Z333⟩,⟨(R Z1278 u26 26),(R (zp true [7,41,55] [] 0 0 (by decide)) u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u102 Z2087 102),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2864 u64 64),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z559,(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),Z559,Z559⟩,⟨Z1446,(zp true [14,26,35] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z3075 u64 64),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(zp true [26,47] [16] 1 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1614,(zp true [26,31,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3309,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z161,(zb 35 2 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z161⟩,⟨(R u22 Z1111 22),(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1889,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1889,Z1889⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z401 u80 80),(zb 62 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u90 Z1343 90),(zp true [11,19,31] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2155,(zp false [20,54] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2886,(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R Z616 u80 80),(zp true [11,47] [16] 0 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1467,(zp true [14,35,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3102,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨Z990,(zp true [28,62] [16] 1 0 (by decide)),Z990,Z990⟩,⟨(R (R Z1651 u16 16) u64 64),(zp true [28,31,38] [] 0 0 (by decide)),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨bk49.1.2.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3328,(zp false [20,39,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 3 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1017,(zp true [35,59] [16] 1 0 (by decide)),Z1017,Z1017⟩,⟨Z1746,(zp true [31,35,41] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z192,(zb 44 4 (by decide)),Z192,Z192⟩,⟨(R u87 Z1190 87),(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),Z2006,Z2006⟩,⟨Z2801,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨(R u90 Z488 90),(R (zp true [7,19] [32] 0 1 (by decide)) u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1384,(zp true [11,31,41] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk43.2.1.1.2.1.2,(zp false [27,53] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u90 Z2987 90),(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(zp true [14,38] [16] 1 0 (by decide)),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨(R u62 (R u22 Z1528 22) 62),(zp true [19,31,41] [] 0 0 (by decide)),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,20,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(zp false [18,20,51] [] 0 0 (by decide)),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 23 2 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z1034,(zp true [47,55] [16] 0 0 (by decide)),Z1034,Z1034⟩,⟨bk107.1.1.2.2.2.1,(zp true [35,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2651,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z284 78),(zb 51 5 (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1233 87),(R (zp true [7,31,59] [] 0 0 (by decide)) u8 8),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2057,(zp false [17,18] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨Z2841,(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [7,38] [32] 0 0 (by decide)) u8 8),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1423,(zp true [11,47,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [19,38] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1602,(zp true [19,59,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R Z2486 u80 80),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3260,(zp false [18,39,53] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 31 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.2.1⟩,⟨(R u22 Z1099 22),(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1875,(zp true [41,47,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2672,(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨Z341,(m.conC 8 (by decide)),Z341,Z341⟩,⟨(R u90 Z1283 90),(R (zp true [7,47,59] [] 0 0 (by decide)) u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u102 Z2091 102),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2868,(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z587 u16 16),(zp true [11,14] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1450 90),(zp true [14,26,62] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3083,(zp false [17,23,53] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R Z962 u23 23),(zp true [26,59] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1618 87),(zp true [26,35,47] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R Z3313 u126 126),(zp false [20,27,53] [] 0 0 (by decide)),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩⟩,⟨⟨⟨Z173,(zb 38 2 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z173⟩,⟨(R u22 Z1115 22),(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨bk113.2.2.1.1.1,(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 3 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1353 90),(zp true [11,26,28] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2178,Z2178⟩,⟨Z2890,(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2890,Z2890⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [11,55] [32] 0 1 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1489,(zp true [14,47,55] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.2.1.1.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨Z994,(zp true [31,38] [32] 0 1 (by decide)),Z994,Z994⟩,⟨Z1669,(zp true [28,31,59] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3352,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 1 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.1.1⟩,⟨Z1021,(zp true [35,62] [32] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R u102 Z1768 102),(zp true [31,35,62] [] 0 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨bk113.2.1.2.1.1,(zp false [5,27,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 47 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1196 87),(R (zp true [7,28,35] [] 0 0 (by decide)) u8 8),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2018,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80) u94 94),Z2018,Z2018⟩,⟨Z2815,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1407,(zp true [11,31,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2999,(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),(zp true [14,55] [16] 1 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,(zp true [19,35,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,20,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3229,(zp false [18,23,51] [] 0 0 (by decide)),Z3229,Z3229⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 3 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1039,(zp true [47,59] [32] 0 1 (by decide)),Z1039,Z1039⟩,⟨Z1840,(zp true [35,38,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2659,(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨Z315,(zb 55 0 (by decide)),Z315,Z315⟩,⟨(R u87 Z1237 87),(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u102 Z2077 102),(zp false [17,23] [46] 0 1 (by decide)),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2847,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,47] [16] 1 0 (by decide)) u8 8),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1433,(zp true [14,19,28] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk43.2.1.2.2.1.1,(zp false [39,53] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [26,28] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u87 Z1606 87),(zp true [26,28,47] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk49.1.1.2.2.2.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3295,(zp false [20,23,27] [] 0 0 (by decide)),Z3295,Z3295⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 31 5 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨(R u22 Z1103 22),(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1880,(R (R (zp false [3,15] [46] 0 1 (by decide)) u16 16) u80 80),Z1880,Z1880⟩,⟨Z2676,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z2676,Z2676⟩⟩,⟨⟨(R u87 Z346 87),(m.conC 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1290 90),(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2095,(zp false [18,54] [46] 0 1 (by decide)),Z2095,Z2095⟩,⟨Z2877,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,28] [16] 1 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1454 90),(zp true [14,28,62] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3090,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3090,Z3090⟩⟩,⟨⟨Z970,(zp true [28,35] [16] 1 0 (by decide)),Z970,Z970⟩,⟨Z1627,(zp true [26,38,47] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3317,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z177,(zb 41 0 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z177⟩,⟨(R u87 Z1178 87),(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u102 Z1976 102),(R (R (zp false [6,15] [46] 0 1 (by decide)) u16 16) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7] [16,32] 1 0 (by decide)) u8 8),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [11,26,47] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2202 u110 110),(zp false [23,51] [46] 0 1 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,62] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1506,(zp true [19,26,35] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z998,(zp true [31,59] [16] 1 0 (by decide)),Z998,Z998⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [28,35,47] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3385,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 11 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.1.2⟩,⟨Z1003,(zp true [35,41] [16] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [28,38,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z185,(zb 41 5 (by decide)),Z185,Z185⟩,⟨(R u87 Z1183 87),(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u102 Z1988 102),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u62 (R u22 Z2743 22) 62),(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨Z474,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),Z474,Z474⟩,⟨Z1364,(zp true [11,28,35] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u62 Z2952 62),(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [14,28] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1514 u94 94),(zp true [19,26,59] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [3,18,23] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨bk109.2.2.1.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 18 3 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1027,(zp true [38,59] [32] 0 1 (by decide)),Z1027,Z1027⟩,⟨(R u102 Z1776 102),(zp true [31,41,55] [] 0 0 (by decide)),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨Z2628,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 48 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1201,(R (zp true [7,28,59] [] 0 0 (by decide)) u8 8),Z1201,Z1201⟩,⟨Z2044,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u80 80),Z2044,Z2044⟩,⟨(R u87 Z2822 87),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [7,31] [16] 0 0 (by decide)) u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1412,(zp true [11,35,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.1.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk43.2.2.2.1.1,(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u80 80),(zp true [19,26] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1584,(zp true [19,41,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R (R Z2459 u16 16) u64 64),(zp false [3,23,53] [] 0 0 (by decide)),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3237,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 27 0 (by decide)),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1082 87),(zp true [59,62] [32] 0 1 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1853,(zp true [35,47,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2665,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2665,Z2665⟩⟩,⟨⟨Z330,(zb 55 4 (by decide)),Z330,Z330⟩,⟨Z1254,(R (zp true [7,38,55] [] 0 0 (by decide)) u8 8),Z1254,Z1254⟩,⟨Z2084,(zp false [17,53] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨Z2859,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1442 90),(zp true [14,19,62] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk43.2.1.1.2.2.2,(zp false [53,54] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3067,(zp false [17,20,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u90 Z924 90),(zp true [26,35] [32] 0 1 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1611,(zp true [26,31,41] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3300,(zp false [20,23,53] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 33 3 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1108 22),(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1886,(zp false [3,51] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨Z2681,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z392,(zb 61 2 (by decide)),Z392,Z392⟩,⟨(R u90 Z1337 90),(zp true [11,14,62] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2883,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,38] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1459,(zp true [14,31,62] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨bk45.2.1.1.1.1,(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3099,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u87 Z981 87),(zp true [28,47] [32] 0 1 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1648 u16 16) u64 64),(zp true [26,55,59] [] 0 0 (by decide)),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨bk49.1.2.2.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3324,(zp false [20,30,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 14 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z1008,(zp true [35,47] [16] 1 0 (by decide)),Z1008,Z1008⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,47,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z189,(zb 44 0 (by decide)),Z189,Z189⟩,⟨(R u87 Z1187 87),(R (zp true [7,26,38] [] 0 0 (by decide)) u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R u102 Z1994 102) u110 110),(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1381,(zp true [11,28,55] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk43.1.2.2.1.1,(R (zp false [27,29] [40] 0 0 (by decide)) u94 94),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u90 Z2976 90),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(zp true [14,35] [16] 1 0 (by decide)),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1518,(zp true [19,28,41] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,18,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u62 Z3176 62),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨Z1031,(zp true [41,55] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,47,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2648,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),Z2648,Z2648⟩⟩,⟨⟨Z247,(zb 51 0 (by decide)),Z247,Z247⟩,⟨Z1219,(R (zp true [7,31,41] [] 0 0 (by decide)) u8 8),Z1219,Z1219⟩,⟨Z2049,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),Z2049,Z2049⟩,⟨(R u87 Z2833 87),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z512,(R (zp true [7,35] [32] 0 0 (by decide)) u8 8),Z512,Z512⟩,⟨Z1420,(zp true [11,41,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [19,35] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1599,(zp true [19,47,55] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [3,27,51] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3250,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 28 1 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1096 22),(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1862,(zp true [35,59,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2669,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u87 Z334 87),(zb 59 0 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1279 u26 26),(R (zp true [7,41,59] [] 0 0 (by decide)) u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u102 Z2088 102),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2865 u64 64),(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z565,(R (zp true [7,62] [16] 1 0 (by decide)) u8 8),Z565,Z565⟩,⟨Z1447,(zp true [14,26,38] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3076,(zp false [17,23,30] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z958 u23 23),(zp true [26,47] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1615 87),(zp true [26,31,62] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.1.2.2.1,(zp false [5,6,27] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3310,(zp false [20,27,33] [] 0 0 (by decide)),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 35 3 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z164 u8 8)⟩,⟨(R u22 Z1112 22),(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1890,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u80 80),Z1890,Z1890⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z403 u80 80),(m.conC 6 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1347 90),(zp true [11,19,35] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2175,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2175,Z2175⟩,⟨Z2887,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R Z617 u80 80),(zp true [11,47] [32] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1468,(zp true [14,35,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.1.2.1.2.1,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3103,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3103,Z3103⟩⟩,⟨⟨Z991,(zp true [28,62] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1656,(zp true [28,31,41] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3337,(zp false [20,51,53] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 4 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.2⟩,⟨Z1018,(zp true [35,59] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨(R Z1754 u38 38),(zp true [31,35,47] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z193,(m.conC 4 (by decide)),Z193,Z193⟩,⟨(R u87 Z1192 87),(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2009,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),Z2009,Z2009⟩,⟨Z2804,(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [7,26] [16] 0 0 (by decide)) u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1385,(zp true [11,31,47] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u43 Z2225 43),(zp false [27,54] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2988 90),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z724,(zp true [14,38] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u62 (R u22 Z1534 22) 62),(zp true [19,31,59] [] 0 0 (by decide)),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R (R u62 Z3182 62) u64 64),(zp false [18,20,53] [] 0 0 (by decide)),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 24 0 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1036,(zp true [47,55] [16] 1 0 (by decide)),Z1036,Z1036⟩,⟨bk107.1.2.1.1.1,(zp true [35,38,47] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2652,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(zb 54 0 (by decide)),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u87 Z1234 87),(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2066,(zp false [17,20] [40] 1 0 (by decide)),Z2066,Z2066⟩,⟨Z2843,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1430,(zp true [11,55,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨Z2242,(zp false [30,51] [40] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [19,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u87 Z1603 87),(zp true [26,28,31] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3261,(zp false [18,51,53] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 31 1 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1100 22),(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1876,(zp true [41,47,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2673,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u87 Z343 87),(zb 59 3 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1284 90),(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2092,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2092,Z2092⟩,⟨Z2870,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z588 u16 16),(zp true [11,19] [16] 1 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1451 90),(zp true [14,28,31] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,5,27] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3085,(zp false [17,23,54] [] 0 0 (by decide)),Z3085,Z3085⟩⟩,⟨⟨(R u87 Z967 87),(zp true [26,62] [32] 0 1 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1621,(zp true [26,35,55] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R Z3314 u126 126),(zp false [20,27,54] [] 0 0 (by decide)),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨Z174,(zb 38 3 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z174⟩,⟨(R u87 Z1175 87),(R (zp true [7,19,28] [] 0 0 (by decide)) u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 62 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [11,26,31] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2179,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2179,Z2179⟩,⟨Z2891,(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2891,Z2891⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,59] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1490,(zp true [14,55,59] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u62 bk45.2.2.2.1.2.2 62),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u62 bk45.2.2.2.1.2.2 62),(R u62 bk45.2.2.2.1.2.2 62)⟩⟩,⟨⟨Z995,(zp true [31,47] [32] 0 1 (by decide)),Z995,Z995⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [28,31,62] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.1.2.2.1.1,(zp false [5,18,20] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3357,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 3 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.1.2⟩,⟨Z1022,(zp true [35,62] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨(R u102 Z1769 102),(zp true [31,38,41] [] 0 0 (by decide)),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,27,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 47 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u87 Z1197 87),(R (zp true [7,28,38] [] 0 0 (by decide)) u8 8),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2020,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [7,28] [16] 0 0 (by decide)) u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1408,(zp true [11,35,38] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.2.1.1.1.1,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.2.2.1.1,(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R Z748 u16 16),(zp true [14,55] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1576,(zp true [19,35,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨Z2435,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z2435,Z2435⟩,⟨(R Z3232 u64 64),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 24 4 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.2.1⟩,⟨Z1040,(zp true [47,62] [16] 1 0 (by decide)),Z1040,Z1040⟩,⟨Z1841,(zp true [35,41,47] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2660,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z318,(zb 55 1 (by decide)),Z318,Z318⟩,⟨Z1244,(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),Z1244,Z1244⟩,⟨(R u102 Z2078 102),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2850,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,47] [32] 0 0 (by decide)) u8 8),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1435 u26 26),(zp true [14,19,31] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.2.1.1,(zp false [39,54] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z883,(zp true [26,28] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u87 Z1607 87),(zp true [26,28,55] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,30,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3296,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3296,Z3296⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 11 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.2.1.1.2.1.1⟩,⟨(R u22 Z1104 22),(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1881,(zp false [3,17] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨Z2677,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z348,(m.conC 1 (by decide)),Z348,Z348⟩,⟨Z1293,(zp true [11,14,26] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2100,(zp false [18,57] [40] 1 0 (by decide)),Z2100,Z2100⟩,⟨Z2879,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z599,(zp true [11,28] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R u90 Z1455 90),(zp true [14,31,35] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk107.2.2.1.1.1,(zp false [3,6,51] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3091,(zp false [17,27,30] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨Z971,(zp true [28,35] [32] 0 1 (by decide)),Z971,Z971⟩,⟨Z1630,(zp true [26,41,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3319,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z178,(zb 41 1 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z178⟩,⟨(R u87 Z1179 87),(R (zp true [7,19,41] [] 0 0 (by decide)) u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u102 Z1979 102),(zp false [6,20] [46] 0 1 (by decide)),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14] [16,32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [11,26,55] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2203 u110 110),(zp false [23,53] [40] 1 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,19] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1507,(zp true [19,26,38] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z999,(zp true [31,59] [32] 0 1 (by decide)),Z999,Z999⟩,⟨(R Z1676 u80 80),(zp true [28,35,55] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3412,(zp false [23,27,51] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
