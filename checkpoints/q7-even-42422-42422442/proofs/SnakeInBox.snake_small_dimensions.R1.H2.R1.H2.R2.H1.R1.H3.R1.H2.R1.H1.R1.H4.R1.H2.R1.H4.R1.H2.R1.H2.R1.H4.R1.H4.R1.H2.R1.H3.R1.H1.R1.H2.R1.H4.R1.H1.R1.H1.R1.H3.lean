import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s24759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298086838244058185752) (lf 57349) (lf 57349)) (node (lf 134152767963284) (lf 1062965521677123622) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728711) (lf 1062953976402378814) (lf 1728711) (lf 1728711)) (lf 16443547861)) (node (node (lf 3422724115) (lf 123157516910646) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998013082) (lf 17180647484) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810645) (lf 1044928579018129450) (lf 1810645) (lf 1810645)) (lf 1153060609204256988)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 1153022668803866632) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 8781713129760258621496) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 11879669925) (lf 122606285078542) (lf 11879669925) (lf 11879669925)) (node (lf 131405532684431) (lf 936830091722719252) (lf 131405532684431) (lf 131405532684431)) (lf 131407344877774) (lf 3260781))) (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (node (lf 101717107859607) (lf 1004417077522071594) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 1071986464424575084) (lf 8120967257) (lf 8120967257)) (lf 113643491687329514818043960)) (node (node (lf 1220755) (lf 123158187999296) (lf 1220755) (lf 1220755)) (node (lf 4228341791) (lf 639585917903945736) (lf 4228341791) (lf 4228341791)) (node (lf 141302345375905) (lf 1153022671488221232) (lf 141302345375905) (lf 141302345375905)) (lf 9482761497348356702400)) (node (node (lf 1810581) (lf 8855365006862502707272) (lf 1810581) (lf 1810581)) (node (lf 114912455614661) (lf 9002947931467330224136) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860028488) (lf 1062977062656868412) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3506497)) (node (node (lf 3288653839) (lf 1062965520066510862) (lf 3288653839) (lf 3288653839)) (node (lf 663625) (lf 792724804620124198) (lf 663625) (lf 663625)) (lf 132507192107241) (lf 3449251))) (node (node (node (lf 10201669766) (lf 9297978755151535980574) (lf 10201669766) (lf 10201669766)) (node (lf 66524279136281) (lf 950367285326413872) (lf 66524279136281) (lf 66524279136281)) (node (lf 761931) (lf 1071946878650122276) (lf 761931) (lf 761931)) (lf 9445854497302812360888)) (node (node (lf 10671546515) (lf 138552693194836) (lf 10671546515) (lf 10671546515)) (node (lf 35738222010417) (lf 1062937482117349384) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 8781587024572645507120) (lf 1990891) (lf 1990891)) (lf 3440913)) (node (node (lf 8191210140627843104910) (lf 9150593983432754987092) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443769540) (lf 1071944681774759950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 1153051260133146692) (lf 15906726091) (lf 15906726091)) (lf 3490125)) (node (node (lf 7583834161) (lf 116009886548010) (lf 7583834161) (lf 7583834161)) (node (lf 131956429430984) (lf 828759099197292592) (lf 131956429430984) (lf 131956429430984)) (lf 141303419314353) (lf 9297870665461944008728))) (node (node (node (lf 113260302033030) (lf 7822347315643144585246) (lf 113260302033030) (lf 113260302033030)) (node (lf 1531963) (lf 116010825252920) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 936839987327369254) (lf 2056403) (lf 2056403)) (lf 68727732019261)) (node (node (lf 101715631349911) (lf 9298059833138968330294) (lf 101715631349911) (lf 101715631349911)) (node (lf 1153027620231119024) (lf 7674638242969750470664) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 855785088431390776) (lf 16443613413) (lf 16443613413)) (lf 3473695)) (node (node (lf 19596607525) (lf 1004393985495842824) (lf 19596607525) (lf 19596607525)) (node (lf 1495254456089526340) (lf 1153029266276384782) (lf 1495254456089526340) (lf 1495254456089526340)) (lf 16980517101) (lf 3318163)) (node (node (lf 133603213631667) (lf 116009483075620) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406036) (lf 855785095008075832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846315699) (lf 8264961083723387158552)))) (node (node (node (node (lf 1204359) (lf 9150539907251877609496) (lf 1204359) (lf 1204359)) (node (lf 34638441930791) (lf 140752454991910) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023647) (lf 936856485370658884) (lf 2023647) (lf 2023647)) (lf 8121147495)) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656265465914) (lf 1062965523690389572) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778271) (lf 7674701312056231444522) (lf 778271) (lf 778271)) (lf 141304224686305)) (node (node (lf 3959644171) (lf 7822320312737077985344) (lf 3959644171) (lf 3959644171)) (node (lf 13893165191) (lf 1062924286098374664) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 1062953972912341052) (lf 16577781927) (lf 16577781927)) (lf 3211577)) (node (node (lf 15906201765) (lf 1004396184921784334) (lf 15906201765) (lf 15906201765)) (node (lf 8781650092566125265038) (lf 8781587009179482718228) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856946225) (lf 3285391))) (node (node (node (lf 13355786375) (lf 109961766567966) (lf 13355786375) (lf 13355786375)) (node (lf 135802505322675) (lf 1071972721200316458) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901657) (lf 140753461575790) (lf 8120901657) (lf 8120901657)) (lf 136905775554793)) (node (node (lf 14295441557) (lf 1572928) (lf 14295441557) (lf 14295441557)) (node (lf 106115691372703) (lf 7674512142180183867400) (lf 106115691372703) (lf 106115691372703)) (node (lf 9445746397716005126304) (lf 1044931877553012784) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 8855446071655795523656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614601) (lf 1153055654153191432) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 1099008059235991612) (lf 136904835899593) (lf 136904835899593)) (lf 3293509)) (node (node (lf 7449485327) (lf 140751649488910) (lf 7449485327) (lf 7449485327)) (node (lf 62128917192777) (lf 936839992696242214) (lf 62128917192777) (lf 62128917192777)) (lf 132507192074449) (lf 3219847))) (node (node (node (lf 2885804043) (lf 8264979101420431556638) (lf 2885804043) (lf 2885804043)) (node (lf 1405189058262908952) (lf 1044957720908464176) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 614427) (lf 1153049058962374692) (lf 614427) (lf 614427)) (lf 9445854496202495295672)) (node (node (lf 12282159239) (lf 138553498501216) (lf 12282159239) (lf 12282159239)) (node (lf 1441187618913452080) (lf 6789140484234552836104) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852597349) (lf 1153049059767681072) (lf 7852597349) (lf 7852597349)) (lf 3195157)) (node (node (lf 12953329823) (lf 9298276022413756923988) (lf 12953329823) (lf 12953329823)) (node (lf 8560262142083443769480) (lf 765690006005432334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 8781713142954398154832) (lf 16040943787) (lf 16040943787)) (lf 3490127)) (node (node (lf 16107700401) (lf 116010826072120) (lf 16107700401) (lf 16107700401)) (node (lf 1990867) (lf 936845490254381104) (lf 1990867) (lf 1990867)) (lf 9445818464107210014896) (lf 105563317338136))) (node (node (node (lf 3288457225) (lf 8855392005370522796062) (lf 3288457225) (lf 3288457225)) (node (lf 34638576115755) (lf 1098994319904112696) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 1098969576328626214) (lf 2056347) (lf 2056347)) (lf 14020088513050675347516)) (node (node (lf 101715094446217) (lf 9298113876334496874550) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 7010564463514253410312) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 140749836877880) (lf 16443547813) (lf 16443547813)) (lf 3195173)) (node (node (lf 1368103) (lf 1004399483054063624) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465414) (lf 1153052356020912142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7584211051) (lf 3473761)) (node (node (lf 16443187379) (lf 140751649669156) (lf 16443187379) (lf 16443187379)) (node (lf 729111) (lf 1071957877122252856) (lf 729111) (lf 729111)) (lf 13724936101522781798484) (lf 7822257240352062128152)))) (node (node (node (node (lf 2483200005) (lf 9150593950447406153752) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407757334) (lf 950360687853895722) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023575) (lf 1062963872007028816) (lf 2023575) (lf 2023575)) (lf 16712130743)) (node (node (lf 46730922074117) (lf 123157785346106) (lf 46730922074117) (lf 46730922074117)) (node (lf 35738356244535) (lf 1062977070374420584) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 7010564485504485965872) (lf 1843297) (lf 1843297)) (lf 141303956250817)) (node (node (lf 10671579283) (lf 113262583201856) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874309) (lf 7674701293364533772296) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 1062957271447273532) (lf 66528037642343) (lf 66528037642343)) (lf 3195197)) (node (node (lf 1941681) (lf 950360685974847502) (lf 1941681) (lf 1941681)) (node (lf 6510223439) (lf 828752502127525924) (lf 6510223439) (lf 6510223439)) (lf 62129722695761) (lf 3539313))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 140751649718314) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 792723698397610020) (lf 14564368537) (lf 14564368537)) (lf 141303956283625)) (node (node (lf 2080579607) (lf 1638472) (lf 2080579607) (lf 2080579607)) (node (lf 864796144299327646) (lf 792721504474628104) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942183) (lf 140749300006960) (lf 942183) (lf 942183)) (lf 3326211)) (node (node (lf 88521357615247) (lf 8265096221399022469198) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912455598217) (lf 792721504877281294) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 8560172060188781084734) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342663)) (node (node (lf 4228210703) (lf 950356288330924052) (lf 4228210703) (lf 4228210703)) (node (lf 123709085573321) (lf 801734202898137130) (lf 123709085573321) (lf 123709085573321)) (lf 132507191877809) (lf 3441021))) (node (node (node (lf 122891) (lf 7822284265248361283614) (lf 122891) (lf 122891)) (node (lf 106115288719513) (lf 1098994319367241776) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 8707628905994274553894) (lf 1810643) (lf 1810643)) (lf 16980599027)) (node (node (lf 10330428896601853558792) (lf 138555109113976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691323553) (lf 7674593206973476683784) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693605) (lf 1153055656837546032) (lf 7315693605) (lf 7315693605)) (lf 3375385)) (node (node (lf 123708011454623) (lf 9298276029010826690656) (lf 123708011454623) (lf 123708011454623)) (node (lf 15772278987) (lf 7674638246268285353998) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 1153051262549065832) (lf 1941613) (lf 1941613)) (lf 3424597)) (node (node (lf 1378164161762451474) (lf 116012436684880) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 102762974726248130400632900) (lf 1098975076840013872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445818463007429755056) (lf 131951596797976))) (node (node (node (lf 149536802717704) (lf 9298167906335885885470) (lf 149536802717704) (lf 149536802717704)) (node (lf 138001528610995) (lf 122609505796156) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389402717) (lf 792726996932493354) (lf 8389402717) (lf 8389402717)) (lf 141304224768245)) (node (node (lf 119309428072601) (lf 123157516910646) (lf 119309428072601) (lf 119309428072601)) (node (lf 125908377215173) (lf 828737102253850632) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 8707746009480191049784) (lf 7986815079) (lf 7986815079)) (lf 3326245)) (node (node (lf 12215181446) (lf 1004403881100640264) (lf 12215181446) (lf 12215181446)) (node (lf 114912858300615) (lf 1062937482922655764) (lf 114912858300615) (lf 114912858300615)) (lf 13503521126143666995278) (lf 3162467)) (node (node (lf 12416491669) (lf 950357389050527782) (lf 12416491669) (lf 12416491669)) (node (lf 581655) (lf 114359947362364) (lf 581655) (lf 581655)) (lf 16980549875) (lf 9150449835259330035736)))) (node (node (node (node (lf 1006706695) (lf 9298239960631389061144) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669491) (lf 950363986388828202) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 1062977066146562152) (lf 5973385289) (lf 5973385289)) (lf 2039929)) (node (node (lf 1243039678052057092) (lf 1523770) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356211743) (lf 1099008065611399276) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348688) (lf 7231952435987167510576) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1157563659344281792)) (node (node (lf 1269909) (lf 123158187999296) (lf 1269909) (lf 1269909)) (node (lf 99135754527527676485877828) (lf 1153029265873731592) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196226605860044900) (lf 1062963868517138492) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375425)) (node (node (lf 4228259883) (lf 1004407180038225934) (lf 4228259883) (lf 4228259883)) (node (lf 62128917192783) (lf 1062939682751217700) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510992464) (lf 3252619))) (node (node (node (lf 1677795335) (lf 7084369466302363254814) (lf 1677795335) (lf 1677795335)) (node (lf 9076653868811560468630) (lf 950360688256548912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 9002839860469435924516) (lf 16711885001) (lf 16711885001)) (lf 141303956185305)) (node (node (lf 10268893331) (lf 1687630) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 855771899257929736) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 8560172052492199690288) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 105014032031887) (lf 9298167932724164952142) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107668971721) (lf 855771899660582926) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 1153051259730493502) (lf 7449976939) (lf 7449976939)) (lf 3457353)) (node (node (lf 7449600039) (lf 1062972117538930708) (lf 7449600039) (lf 7449600039)) (node (lf 123159329751240) (lf 936842191719497770) (lf 123159329751240) (lf 123159329751240)) (lf 141303419347153) (lf 86871619387416))) (node (node (node (lf 647183) (lf 105563719991326) (lf 647183) (lf 647183)) (node (lf 16711688377) (lf 950360688390766642) (lf 16711688377) (lf 16711688377)) (node (lf 1827019) (lf 828753594928267302) (lf 1827019) (lf 1827019)) (lf 16846250171)) (node (node (lf 10330573028832560988168) (lf 7379535399074901999670) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 141300197695665) (lf 7674611221371986198536) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709733) (lf 140749434224690) (lf 15906709733) (lf 15906709733)) (lf 3522841)) (node (node (lf 123708011454617) (lf 138554572243056) (lf 123708011454617) (lf 123708011454617)) (node (lf 12249124504285802479684) (lf 1062927584633257998) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 13429788193594314408036) (lf 1153055660864077932) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424599)) (node (node (lf 16308953267) (lf 17181597856) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 936846589766008882) (lf 134705007206597) (lf 134705007206597)) (lf 16846332147) (lf 6863008534118911098904))) (node (node (node (lf 149538950479880) (lf 138549069316126) (lf 149538950479880) (lf 149538950479880)) (node (lf 138001260109995) (lf 130856849883196) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305045) (lf 7010591503803715354666) (lf 15101305045) (lf 15101305045)) (lf 1153060609606975724)) (node (node (lf 7969822190145161576596) (lf 105565599039546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125358554284229) (lf 8560117987306438590472) (lf 125358554284229) (lf 125358554284229)) (node (lf 6912794663) (lf 8781587028970692018232) (lf 6912794663) (lf 6912794663)) (lf 3244331)) (node (node (lf 1400875) (lf 1071979315988381704) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 7674638249566820237332) (lf 131405666967695) (lf 131405666967695)) (lf 131957436268774) (lf 3211625)) (node (node (lf 101167016476820) (lf 1004407181648838694) (lf 101167016476820) (lf 101167016476820)) (node (lf 1827033) (lf 134151156957244) (lf 1827033) (lf 1827033)) (lf 16712114405) (lf 7822320290746845429784))))) (node (node (node (node (node (lf 155655) (lf 113259898847256) (lf 155655) (lf 155655)) (node (lf 1499191) (lf 1062972118746890278) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 1071961175657136190) (lf 2023635) (lf 2023635)) (lf 9298276040563618513108)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (node (lf 1126002723126591642) (lf 17181696060) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2072797) (lf 1062942977796046890) (lf 2072797) (lf 2072797)) (lf 141304224751857)) (node (node (lf 2080595987) (lf 131953878499386) (lf 2080595987) (lf 2080595987)) (node (lf 15503794375) (lf 882780298319200264) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 1153051259327840312) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 1450155) (lf 1004392886386851854) (lf 1450155) (lf 1450155)) (node (lf 8781650092566125297862) (lf 1062930883168141332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1974385) (lf 3309933))) (node (node (node (lf 9597689991) (lf 100066161770526) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 1044951123436044330) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 1099008062188847212) (lf 6510288921) (lf 6510288921)) (lf 13872496543862660726840)) (node (node (lf 14295408787) (lf 131954281152576) (lf 14295408787) (lf 14295408787)) (node (lf 4228309023) (lf 7674485120582419595272) (lf 4228309023) (lf 4228309023)) (node (lf 9445746397716005191888) (lf 855780690384879664) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162371)) (node (node (lf 120957017735316) (lf 113263120072776) (lf 120957017735316) (lf 120957017735316)) (node (lf 128106595147973) (lf 1153035862943596552) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 1071984262045827132) (lf 132506789404873) (lf 132506789404873)) (lf 3522881)) (node (node (lf 7449485351) (lf 1062972117136277518) (lf 7449485351) (lf 7449485351)) (node (lf 7584096337) (lf 828753601639153702) (lf 7584096337) (lf 7584096337)) (lf 141303419363565) (lf 3473785))) (node (node (node (lf 109961364447366) (lf 100066161770526) (lf 109961364447366) (lf 109961364447366)) (node (lf 66524816023577) (lf 1004410480854859824) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007709) (lf 140748494700580) (lf 1007709) (lf 1007709)) (lf 9445854497302812229816)) (node (node (lf 12282159251) (lf 1736788) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047702584) (lf 1071944681372106760) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 133056612319460) (lf 1153035865627951152) (lf 133056612319460) (lf 133056612319460)) (lf 3457297)) (node (node (lf 8191210140627843072142) (lf 123159530176596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7969930299079227113608) (lf 1098966279539032078) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 8707908152260916215888) (lf 15906726059) (lf 15906726059)) (lf 3359055)) (node (node (lf 925745) (lf 122606956314666) (lf 925745) (lf 925745)) (node (lf 696403) (lf 96767761154096) (lf 696403) (lf 696403)) (lf 132506789224625) (lf 86871619387416))) (node (node (node (lf 13825597574) (lf 9298086841542593069086) (lf 13825597574) (lf 13825597574)) (node (lf 34638710399027) (lf 950373882933149752) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728667) (lf 1044926379994873894) (lf 1728667) (lf 1728667)) (lf 68727329366077)) (node (node (lf 101715094462601) (lf 109963377180726) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231119008) (lf 8560081958509419560968) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 936849882932019256) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 160535408844804) (lf 950352988990685192) (lf 160535408844804) (lf 160535408844804)) (node (lf 1495254456089575492) (lf 8781587005880947834894) (lf 1495254456089575492) (lf 1495254456089575492)) (lf 16980484325) (lf 3375457)) (node (node (lf 1089973376620322962) (lf 1044951123033391140) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9002984002601856041108) (lf 936849888300892216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056519836713138) (lf 9150404799263056248856)))) (node (node (node (node (lf 1196166) (lf 9298113859841822457880) (lf 1196166) (lf 1196166)) (node (lf 34638307680295) (lf 950356289807319082) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 1062957274937262148) (lf 1826967) (lf 1826967)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 109963645616186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 173731159187514) (lf 1062972120760156228) (lf 173731159187514) (lf 173731159187514)) (node (lf 1843423) (lf 1153025969620500522) (lf 1843423) (lf 1843423)) (lf 141304224686273)) (node (node (lf 1302683) (lf 9150485886046581620800) (lf 1302683) (lf 1302683)) (node (lf 15503777927) (lf 1071931485487333384) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 140750239547452) (lf 15503777959) (lf 15503777959)) (lf 3277113)) (node (node (lf 1941675) (lf 950356287928270862) (lf 1941675) (lf 1941675)) (node (lf 8781650092016033906830) (lf 1153051256911921172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856913489) (lf 3457393))) (node (node (node (lf 10134610055) (lf 113260301500446) (lf 10134610055) (lf 10134610055)) (node (lf 135801968418983) (lf 1071979318270083114) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272277) (lf 140753864228980) (lf 15101272277) (lf 15101272277)) (lf 136905775554745)) (node (node (lf 14295441557) (lf 116561655005256) (lf 14295441557) (lf 14295441557)) (node (lf 105015911309471) (lf 738678308946083848) (lf 105015911309471) (lf 105015911309471)) (node (lf 9445746397715736690848) (lf 1062946276330930224) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3260675)) (node (node (lf 10551960982613777399822) (lf 123158724870216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147913) (lf 738678309348737038) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 140753326932028) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)) (node (node (lf 4228210727) (lf 140752454795278) (lf 4228210727) (lf 4228210727)) (node (lf 6510223433) (lf 1071947981517602854) (lf 6510223433) (lf 6510223433)) (lf 132507192074417) (lf 3375485))) (node (node (node (lf 2885902347) (lf 8855274911780210950174) (lf 2885902347) (lf 2885902347)) (node (lf 12953526455) (lf 1062965522348212272) (lf 12953526455) (lf 12953526455)) (node (lf 1007643) (lf 1153051257985663012) (lf 1007643) (lf 1007643)) (lf 2056315)) (node (node (lf 1253401) (lf 1835104) (lf 1253401) (lf 1253401)) (node (lf 106115691389105) (lf 7674584199774221926408) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258149) (lf 8781713125362212110384) (lf 7047258149) (lf 7047258149)) (lf 3227925)) (node (node (lf 15100813471) (lf 136353669906516) (lf 15100813471) (lf 15100813471)) (node (lf 8560262142083443753096) (lf 7010528438015769264142) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 1153051260938453072) (lf 16846250155) (lf 16846250155)) (lf 3539279)) (node (node (lf 1466419) (lf 14161281084) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1044931881311469616) (lf 1728659) (lf 1728659)) (lf 8892402629997261095088) (lf 109961363914776))) (node (node (node (lf 5435940873) (lf 9150539910550412492830) (lf 5435940873) (lf 5435940873)) (node (lf 94905178124558541550665754) (lf 140751649833016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956932425629850) (lf 140748628918310) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050675216444)) (node (node (lf 119307280490633) (lf 116560447045686) (lf 119307280490633) (lf 119307280490633)) (node (lf 5704851525) (lf 7231925392399170682888) (lf 5704851525) (lf 5704851525)) (node (lf 15369543845) (lf 7674701319752812838968) (lf 15369543845) (lf 15369543845)) (lf 3227941)) (node (node (lf 6912663591) (lf 828737103797354504) (lf 6912663591) (lf 6912663591)) (node (lf 100948774286038799349235726) (lf 87970862825492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7584211047) (lf 3490145)) (node (node (lf 12013838485) (lf 950352991003951142) (lf 12013838485) (lf 12013838485)) (node (lf 680007) (lf 140749837697080) (lf 680007) (lf 680007)) (lf 13724936103172250566740) (lf 8264979098121896673304)))) (node (node (node (node (lf 4630683653) (lf 9298167903037351002136) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091763) (lf 1004403883382341674) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002143725928598) (lf 1071971071261786192) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577880247)) (node (node (lf 1243006692703223812) (lf 131953878499386) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4362592315) (lf 1071984268823871592) (lf 4362592315) (lf 4362592315)) (node (lf 12986944728738600517712) (lf 1153019372953288752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303956119745)) (node (node (lf 12550660251) (lf 9298113881832055013440) (lf 12550660251) (lf 12550660251)) (node (lf 44535120437257) (lf 8560145008904202862600) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 1071964470836232252) (lf 66528037642341) (lf 66528037642341)) (lf 3244349)) (node (node (lf 1941669) (lf 1004403881503293454) (lf 1941669) (lf 1941669)) (node (lf 7583965263) (lf 90170691387428) (lf 7583965263) (lf 7583965263)) (lf 62129722695729) (lf 3277173))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 140752455024682) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 7674638258362913259556) (lf 15101272265) (lf 15101272265)) (lf 141303956283577)) (node (node (lf 3691192343) (lf 123159127523406) (lf 3691192343) (lf 3691192343)) (node (lf 105565935583390) (lf 801728703729385480) (lf 105565935583390) (lf 105565935583390)) (node (lf 942187) (lf 7674701315354766327856) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 88521357582479) (lf 9150539936938691559502) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107668906181) (lf 801728704132038670) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621465800) (lf 1153029269497610302) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375433)) (node (node (lf 7449600043) (lf 1004399483859370004) (lf 7449600043) (lf 7449600043)) (node (lf 132505178595529) (lf 828755800662409258) (lf 132505178595529) (lf 132505178595529)) (lf 141303419347177) (lf 3506557))) (node (node (node (lf 122887) (lf 8265006123018195828766) (lf 122887) (lf 122887)) (node (lf 136902151184567) (lf 1099000916437008432) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810635) (lf 6789194543922755797030) (lf 1810635) (lf 1810635)) (lf 16980599019)) (node (node (lf 10330573011789929414664) (lf 2031736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197744817) (lf 6789167505832317108232) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 828760191998033970) (lf 7852564549) (lf 7852564549)) (lf 3408153)) (node (node (lf 12953329817) (lf 136354475212896) (lf 12953329817) (lf 12953329817)) (node (lf 15705161931) (lf 1153018271159943182) (lf 15705161931) (lf 15705161931)) (node (lf 8389501035) (lf 1153052362060709992) (lf 8389501035) (lf 8389501035)) (lf 3473749)) (node (node (lf 1378164162030886930) (lf 122609506451536) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 102762089264516544363790356) (lf 140749300826160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1990771) (lf 136349643374616))) (node (node (node (lf 149538950201352) (lf 123155906297886) (lf 149538950201352) (lf 149538950201352)) (node (lf 105015911211163) (lf 129756532932668) (lf 105015911211163) (lf 105015911211163)) (node (lf 761941) (lf 7674638261661448142890) (lf 761941) (lf 761941)) (lf 141304224768237)) (node (node (lf 119309428007049) (lf 131953610063926) (lf 119309428007049) (lf 119309428007049)) (node (lf 125358554284229) (lf 7010591485112017682440) (lf 125358554284229) (lf 125358554284229)) (node (lf 7047274567) (lf 9002893914660080746552) (lf 7047274567) (lf 7047274567)) (lf 3162407)) (node (node (lf 15436529831) (lf 116007604027400) (lf 15436529831) (lf 15436529831)) (node (lf 131405666967755) (lf 140748226986004) (lf 131405666967755) (lf 131405666967755)) (lf 132507192090831) (lf 3228003)) (node (node (lf 16443187365) (lf 1004400584578973734) (lf 16443187365) (lf 16443187365)) (node (lf 974871) (lf 127554087092284) (lf 974871) (lf 974871)) (lf 16443662549) (lf 9298023787849274884120)))) (node (node (node (node (lf 2617319431) (lf 131951596797976) (lf 2617319431) (lf 2617319431)) (node (lf 105015777091751) (lf 1004407181917274154) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 1071984265401319528) (lf 8120901717) (lf 8120901717)) (lf 66528306077753)) (node (node (lf 1243039678253408260) (lf 109964048269376) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 4362592287) (lf 1099008066416705644) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 7674674293757002055728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1157563659344150720)) (node (node (lf 1319061) (lf 131954281152576) (lf 1319061) (lf 1319061)) (node (lf 99135164195684672269221896) (lf 8560226073697495678984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040712) (lf 1071971067906097212) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408193)) (node (node (lf 3288686607) (lf 950367283044712462) (lf 3288686607) (lf 3288686607)) (node (lf 6510223439) (lf 1098968479770247204) (lf 6510223439) (lf 6510223439)) (lf 13577312605488510795824) (lf 3375481))) (node (node (node (lf 4899151881) (lf 7600878300367170224158) (lf 4899151881) (lf 4899151881)) (node (lf 1515577) (lf 116010288382000) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 1153022670682914852) (lf 14564270233) (lf 14564270233)) (lf 141303956185273)) (node (node (lf 10671562903) (lf 123159530176596) (lf 10671562903) (lf 10671562903)) (node (lf 35738356260921) (lf 882793497022201864) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 1153029268558086192) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 105014031999119) (lf 123159127523406) (lf 105014031999119) (lf 105014031999119)) (node (lf 119311039013001) (lf 936836692953399310) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742763) (lf 1153052359242137662) (lf 7315742763) (lf 7315742763)) (lf 3375437)) (node (node (lf 7449403407) (lf 1098994317488193556) (lf 7449403407) (lf 7449403407)) (node (lf 131955422773448) (lf 1062942981286101034) (lf 131955422773448) (lf 131955422773448)) (lf 141303419347121) (lf 7084261376612771282968))) (node (node (node (lf 5301854223) (lf 9150485867354883948574) (lf 5301854223) (lf 5301854223)) (node (lf 16711622809) (lf 122607492366386) (lf 16711622809) (lf 16711622809)) (node (lf 2056415) (lf 1153022670817132582) (lf 2056415) (lf 2056415)) (lf 1135045111048913082)) (node (node (lf 10330573028832560971784) (lf 9297996782744185028662) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 141300197695649) (lf 6789194527430081380360) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443580645) (lf 7674701316454277955634) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 1008911880453079192) (lf 138555109113976) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1495245659191197764) (lf 1071934784022216718) (lf 1495245659191197764) (lf 1495245659191197764)) (lf 16175177963) (lf 3359067)) (node (node (lf 12550824083) (lf 17181696160) (lf 12550824083) (lf 12550824083)) (node (lf 134704470204565) (lf 1062947379332612146) (lf 134704470204565) (lf 134704470204565)) (lf 16443662515) (lf 7379517368183718068248))) (node (node (node (lf 1204243) (lf 102266795671606) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 134154579509308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980386013) (lf 8707691958588081111082) (lf 16980386013) (lf 16980386013)) (lf 1153060609606975708)) (node (node (lf 7969822186296669536392) (lf 109963645616186) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15302557893) (lf 8707691939896383438856) (lf 15302557893) (lf 15302557893)) (node (lf 16040927463) (lf 1153035866164822072) (lf 16040927463) (lf 16040927463)) (lf 3162419)) (node (node (lf 1342130966965346314) (lf 1098994316682887176) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 131405532717255) (lf 1153018271562596372) (lf 131405532717255) (lf 131405532717255)) (lf 1080995317913796814) (lf 3342697)) (node (node (lf 134152768077988) (lf 1004410480183771174) (lf 134152768077988) (lf 134152768077988)) (node (lf 1777863) (lf 17181179964) (lf 1777863) (lf 1777863)) (lf 16712114389) (lf 109961363914776))))) (node (node (node (node (node (lf 155659) (lf 8265096191712208519192) (lf 155659) (lf 155659)) (node (lf 34638441930803) (lf 1099000915765919782) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728663) (lf 1098982773421408318) (lf 1728663) (lf 1728663)) (lf 2023543)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 1071979319612260414) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 1071950177185005610) (lf 794719) (lf 794719)) (lf 141304224751841)) (node (node (lf 2080595979) (lf 136351925076026) (lf 2080595979) (lf 2080595979)) (node (lf 13490512007) (lf 936823494652952584) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 1153052358839484472) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 15906250923) (lf 1004393985898496014) (lf 15906250923) (lf 15906250923)) (node (lf 8191291231262545068174) (lf 140747420958740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946281) (lf 3342701))) (node (node (node (lf 10134560903) (lf 102265185058846) (lf 10134560903) (lf 10134560903)) (node (lf 105015642841255) (lf 1062965521945559082) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 140753327358060) (lf 8120901705) (lf 8120901705)) (lf 13872496542763149099064)) (node (node (lf 14295408787) (lf 136352327729216) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405495) (lf 1152999579059339272) (lf 106115691405495) (lf 106115691405495)) (node (lf 8302034753247350751392) (lf 882802288551755824) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3187075)) (node (node (lf 1302559) (lf 9150539933640156676168) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 1153049057083326472) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 140753058463804) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)) (node (node (lf 4228259855) (lf 1071979316391034894) (lf 4228259855) (lf 4228259855)) (node (lf 794705) (lf 91270203015206) (lf 794705) (lf 794705)) (lf 132507192107217) (lf 3506553))) (node (node (node (lf 13422895238) (lf 7084387480700872769566) (lf 13422895238) (lf 13422895238)) (node (lf 1405158271937331224) (lf 950373882396278832) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761883) (lf 1153025969217847332) (lf 761883) (lf 761883)) (lf 9187586568371679461560)) (node (node (lf 10671546503) (lf 131956428636256) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702576) (lf 1098966279136378888) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876069) (lf 8707908134668730171440) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 8191210140077751713934) (lf 9298239993616737894484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560226109437932765320) (lf 140748226936846) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 8781695128555888640080) (lf 16846282987) (lf 16846282987)) (lf 3440975)) (node (node (lf 7583834161) (lf 116010289201200) (lf 7583834161) (lf 7583834161)) (node (lf 679955) (lf 855780696961564720) (lf 679955) (lf 679955)) (lf 141303419117745) (lf 100065759117336))) (node (node (node (lf 13825720463) (lf 113260301500446) (lf 13825720463) (lf 13825720463)) (node (lf 34638710399019) (lf 1062965522885083192) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056395) (lf 1062940778772791334) (lf 2056395) (lf 2056395)) (lf 68726792364093)) (node (node (lf 88520954912905) (lf 113261912113206) (lf 88520954912905) (lf 88520954912905)) (node (lf 1153027620231053472) (lf 1153018270757289992) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906676901) (lf 1062950674377441336) (lf 15906676901) (lf 15906676901)) (lf 3522847)) (node (node (lf 160535408844804) (lf 1004396184519131144) (lf 160535408844804) (lf 160535408844804)) (node (lf 1695823) (lf 1153035863346249742) (lf 1695823) (lf 1695823)) (lf 1135039063399416036) (lf 3408225)) (node (node (lf 12416606373) (lf 1062965521542905892) (lf 12416606373) (lf 12416606373)) (node (lf 9003002017000365523092) (lf 1044936279357980728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157) (lf 9297978751853001097240)))) (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123407855638) (lf 1004399485335765034) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023623) (lf 140750643003460) (lf 2023623) (lf 2023623)) (lf 16712130803)) (node (node (lf 1220629) (lf 113262180548666) (lf 1220629) (lf 1220629)) (node (lf 173731159212093) (lf 140751649931332) (lf 173731159212093) (lf 173731159212093)) (node (lf 1827023) (lf 7674728333653995716650) (lf 1827023) (lf 1827023)) (lf 141304224555201)) (node (node (lf 1269907) (lf 9298059838636526469184) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 140746615652360) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 936856480001851452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)) (node (node (lf 1450149) (lf 1004399483456716814) (lf 1450149) (lf 1450149)) (node (lf 1712209) (lf 765702107344224292) (lf 1712209) (lf 1712209)) (lf 62129856913457) (lf 3482023))) (node (node (node (lf 11208351879) (lf 116558836432926) (lf 11208351879) (lf 11208351879)) (node (lf 135802505322663) (lf 1098994318964588586) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 747687702123823140) (lf 14564368585) (lf 14564368585)) (lf 141303956300009)) (node (node (lf 1745045) (lf 123158724870216) (lf 1745045) (lf 1745045)) (node (lf 864796144299327646) (lf 747685508200841224) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 843877) (lf 1071953475719888944) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 10551960982613777367054) (lf 136352864600136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 119311039013061) (lf 747685508603494414) (lf 119311039013061) (lf 119311039013061)) (node (lf 1117024664621465828) (lf 140753461166140) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162439)) (node (node (lf 2886000655) (lf 1004393986301149204) (lf 2886000655) (lf 2886000655)) (node (lf 7583965257) (lf 140748629737510) (lf 7583965257) (lf 7583965257)) (lf 141303419363537) (lf 3391869))) (node (node (node (lf 5033517067) (lf 9297996769550045495326) (lf 5033517067) (lf 5033517067)) (node (lf 12416639129) (lf 1062972119417978928) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608356753915930) (lf 1153055656032239652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615731)) (node (node (lf 31337759301653) (lf 138554572243056) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115691389089) (lf 6789149491433807593480) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852630117) (lf 1153051258790969392) (lf 7852630117) (lf 7852630117)) (lf 3277077)) (node (node (lf 106113677910169) (lf 138552693194836) (lf 106113677910169) (lf 106113677910169)) (node (lf 1663051) (lf 6789194530728616263694) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1153052360450097232) (lf 15772246187) (lf 15772246187)) (lf 3375445)) (node (node (lf 1378133375436873746) (lf 14966587452) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1744981) (lf 1062946279820984368) (lf 1744981) (lf 1744981)) (lf 9445818464107209818288) (lf 116558433779736))) (node (node (node (lf 5436219407) (lf 9298113863140357341214) (lf 5436219407) (lf 5436219407)) (node (lf 94905178124558541550600218) (lf 116011630624828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321749) (lf 1153025969352065062) (lf 6510321749) (lf 6510321749)) (lf 14020088513050138345532)) (node (node (lf 101715631349897) (lf 9150593966940080570422) (lf 101715631349897) (lf 101715631349897)) (node (lf 5704818693) (lf 7674647250169005228040) (lf 5704818693) (lf 5704818693)) (node (lf 1892455) (lf 8707718987882426777656) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 1324114369164140550) (lf 950360685572194312) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 100949364644900102929465358) (lf 855771900063236116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584211023) (lf 3514795)) (node (node (lf 16443138213) (lf 1004396186532397094) (lf 16443138213) (lf 16443138213)) (node (lf 679959) (lf 104464342564924) (lf 679959) (lf 679959)) (lf 139104933028083) (lf 9297996766251510611992)))) (node (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 116009885728810) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 1098992669026058320) (lf 1777753) (lf 1777753)) (lf 16577781943)) (node (node (lf 1243039678253408274) (lf 136351925076026) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 35738356244511) (lf 140753059340392) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 828759092486406192) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303419248833)) (node (node (lf 12550627475) (lf 116561118134336) (lf 12550627475) (lf 12550627475)) (node (lf 57729259970569) (lf 1153025967338799112) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 140750642249788) (lf 66527500738633) (lf 66527500738633)) (lf 3277117)) (node (node (lf 129754184630436) (lf 116008006680590) (lf 129754184630436) (lf 129754184630436)) (node (lf 663631) (lf 855774099891798052) (lf 663631) (lf 663631)) (lf 62129722499121) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 138549069316126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076626847213796245654) (lf 950357389721616432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 1153018272636338212) (lf 16711950553) (lf 16711950553)) (lf 136905641238713)) (node (node (lf 2080563219) (lf 136353267253326) (lf 2080563219) (lf 2080563219)) (node (lf 105565935550622) (lf 828750301493657608) (lf 105565935550622) (lf 105565935550622)) (node (lf 1594336947366314084) (lf 1153025970023153712) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3482023)) (node (node (lf 105014166282391) (lf 116562057658446) (lf 105014166282391) (lf 105014166282391)) (node (lf 119310502109321) (lf 828750301896310798) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621449416) (lf 8560226103384309628990) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3408201)) (node (node (lf 7449436175) (lf 116008409333780) (lf 7449436175) (lf 7449436175)) (node (lf 132506252353743) (lf 93469226270762) (lf 132506252353743) (lf 132506252353743)) (lf 132507057856721) (lf 3539325))) (node (node (node (lf 253967) (lf 9150449838557864919070) (lf 253967) (lf 253967)) (node (lf 136901614297241) (lf 140751649767472) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056413) (lf 792724797909237798) (lf 2056413) (lf 2056413)) (lf 16980598971)) (node (node (lf 10330573028832560988180) (lf 2064508) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197744801) (lf 765686707470549000) (lf 141300197744801) (lf 141300197744801)) (node (lf 7852564517) (lf 7010591508201761865778) (lf 7852564517) (lf 7852564517)) (lf 3424537)) (node (node (lf 15100813465) (lf 138553498501216) (lf 15100813465) (lf 15100813465)) (node (lf 7315480645) (lf 1153022669206519822) (lf 7315480645) (lf 7315480645)) (node (lf 8389533805) (lf 1153055660595642472) (lf 8389533805) (lf 8389533805)) (lf 3490133)) (node (node (lf 12550856883) (lf 127557510103144) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632852) (lf 97867272781874) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679219) (lf 138548666662936))) (node (node (node (lf 149538950479886) (lf 131951999451166) (lf 149538950479886) (lf 149538950479886)) (node (lf 138001528610987) (lf 129757338239036) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369941) (lf 1153018273038991402) (lf 8389369941) (lf 8389369941)) (lf 139105067245805)) (node (node (lf 6789122479188201341064) (lf 136351656640566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14228717765) (lf 7231952413996934955016) (lf 14228717765) (lf 14228717765)) (node (lf 7047274535) (lf 1153029269094957112) (lf 7047274535) (lf 7047274535)) (lf 3211559)) (node (node (lf 15436406918) (lf 122604673794056) (lf 15436406918) (lf 15436406918)) (node (lf 114912858300559) (lf 747678906030800916) (lf 114912858300559) (lf 114912858300559)) (lf 132507192058063) (lf 3309923)) (node (node (lf 16443187349) (lf 116009617293350) (lf 16443187349) (lf 16443187349)) (node (lf 103367511432038938879508502) (lf 129753110380604) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104933028069) (lf 105563317338136)))) (node (node (node (node (lf 2617368583) (lf 9298275989428408090648) (lf 2617368583) (lf 2617368583)) (node (lf 105015777091735) (lf 950367284923760682) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385241) (lf 1099005863165591656) (lf 5973385241) (lf 5973385241)) (lf 13872496543863466164312)) (node (node (lf 10268876947) (lf 113262583201856) (lf 10268876947) (lf 10268876947)) (node (lf 4228341815) (lf 720654014831771656) (lf 4228341815) (lf 4228341815)) (node (lf 141302345441489) (lf 8707691961886615994416) (lf 141302345441489) (lf 141302345441489)) (lf 1157563658807279808)) (node (node (lf 14832378005) (lf 136352327729216) (lf 14832378005) (lf 14832378005)) (node (lf 99135754527527676485877768) (lf 8707800026287440527368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196222757368004680) (lf 1098992666072973372) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440961)) (node (node (lf 7449485355) (lf 1004417075643023374) (lf 7449485355) (lf 7449485355)) (node (lf 6510223433) (lf 140748495519780) (lf 6510223433) (lf 6510223433)) (lf 13577312605488242360368) (lf 3408249))) (node (node (node (lf 9740205143286557491204) (lf 7822239229252087496734) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737953558553) (lf 122607358148656) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711884953) (lf 936838887815741476) (lf 16711884953) (lf 16711884953)) (lf 141303956054201)) (node (node (lf 10268893319) (lf 131955623329876) (lf 10268893319) (lf 10268893319)) (node (lf 35738356260913) (lf 936836692550746120) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 8560226095687728234544) (lf 1925351) (lf 1925351)) (lf 3375377)) (node (node (lf 8191075032088930599054) (lf 136353267253326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035209) (lf 1044923084010487822) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 8707800059272789360708) (lf 16040960235) (lf 16040960235)) (lf 3391821)) (node (node (lf 1450033) (lf 140751649538068) (lf 1450033) (lf 1450033)) (node (lf 131956429430990) (lf 1071950180540858410) (lf 131956429430990) (lf 131956429430990)) (lf 132507057660081) (lf 8264852997332330070040))) (node (node (node (lf 113810124955783) (lf 9298059819944828796958) (lf 113810124955783) (lf 113810124955783)) (node (lf 136902151184537) (lf 1062965522482430002) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826971) (lf 855775192826740774) (lf 1826971) (lf 1826971)) (lf 2072701)) (node (node (lf 84122774184073) (lf 102266795671606) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197630113) (lf 792708305234821128) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638241477) (lf 1153025970157371442) (lf 15638241477) (lf 15638241477)) (lf 3408159)) (node (node (lf 1351717) (lf 1004380791356112904) (lf 1351717) (lf 1351717)) (node (lf 1495254455284219972) (lf 140747018305550) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 16980484331) (lf 3391835)) (node (node (lf 16308986035) (lf 950352990869733412) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834406084) (lf 140749435043890) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846348531) (lf 7600878297068635340824))) (node (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078634) (lf 17180549180) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843421) (lf 1153022671085568042) (lf 1843421) (lf 1843421)) (lf 1153060609606910172)) (node (node (lf 7969822190145161576584) (lf 113262180548666) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5302198343) (lf 8781478916191355863048) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 8707908139066776682552) (lf 16577798375) (lf 16577798375)) (lf 3227955)) (node (node (lf 15772115115) (lf 140751649439752) (lf 15772115115) (lf 15772115115)) (node (lf 113813078204559) (lf 8707691946493453205524) (lf 113813078204559) (lf 113813078204559)) (lf 131957436268750) (lf 3195245)) (node (node (lf 134152768077972) (lf 1004417077253636134) (lf 134152768077972) (lf 134152768077972)) (node (lf 2023641) (lf 936853186835775550) (lf 2023641) (lf 2023641)) (lf 16980549861) (lf 7822347312344609701912))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8855392002071987912728) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31339772796967) (lf 140751649685542) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827015) (lf 140750240350270) (lf 1827015) (lf 1827015)) (lf 8121147507)) (node (node (lf 12013707411) (lf 1490998) (lf 12013707411) (lf 12013707411)) (node (lf 173727132655674) (lf 140752455188542) (lf 173727132655674) (lf 173727132655674)) (node (lf 778319) (lf 140748897353770) (lf 778319) (lf 778319)) (lf 141304224751809)) (node (node (lf 3959676955) (lf 138550948364346) (lf 3959676955) (lf 3959676955)) (node (lf 15503843527) (lf 1044909887320457224) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 1153055657374416952) (lf 16040911015) (lf 16040911015)) (lf 3178809)) (node (node (lf 1400997) (lf 950352989393338382) (lf 1400997) (lf 1400997)) (node (lf 8781650092566125297806) (lf 7674728321559367811092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946257) (lf 3162479))) (node (node (node (lf 11208302727) (lf 105563719991326) (lf 11208302727) (lf 11208302727)) (node (lf 105015642841239) (lf 1062972119015325738) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973286937) (lf 1099009161700474990) (lf 5973286937) (lf 5973286937)) (lf 141303956300021)) (node (node (lf 1253525) (lf 138551351017536) (lf 1253525) (lf 1253525)) (node (lf 106115691405471) (lf 6789068426640514777096) (lf 106115691405471) (lf 106115691405471)) (node (lf 9445746397716005191840) (lf 936845484885508144) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227907)) (node (node (lf 10551960965571011592206) (lf 116561655005256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035271) (lf 1153051256106614792) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388489) (lf 1071986461069115452) (lf 132506789388489) (lf 132506789388489)) (lf 3260741)) (node (node (lf 7449600049) (lf 1098994317085540366) (lf 7449600049) (lf 7449600049)) (node (lf 925777) (lf 855775199403425830) (lf 925777) (lf 925777)) (lf 141303419363561) (lf 3187075))) (node (node (node (lf 13423018121) (lf 7822257243650597011486) (lf 13423018121) (lf 13423018121)) (node (lf 1405189058732695606) (lf 1044951123838697520) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1007691) (lf 7674728330355460833316) (lf 1007691) (lf 1007691)) (lf 9445854497302006923448)) (node (node (lf 12282224791) (lf 136354475212896) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047669808) (lf 140748226887688) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 8781695110963702595632) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 10805829785) (lf 131955623329876) (lf 10805829785) (lf 10805829785)) (node (lf 8560262138234951729288) (lf 747675607495917582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 1153049061915164752) (lf 16040943819) (lf 16040943819)) (lf 3457359)) (node (node (lf 16174817457) (lf 122607358967856) (lf 16174817457) (lf 16174817457)) (node (lf 1745107) (lf 882802294725836848) (lf 1745107) (lf 1745107)) (lf 9445818464107210014928) (lf 102264782405656))) (node (node (node (lf 113260302033030) (lf 8265096195010743402526) (lf 113260302033030) (lf 113260302033030)) (node (lf 33539064487979) (lf 1071972722139840568) (lf 33539064487979) (lf 33539064487979)) (node (lf 1663131) (lf 1071947978161750054) (lf 1663131) (lf 1663131)) (lf 14020088513050675347548)) (node (node (lf 101715631349909) (lf 8265096208204882935862) (lf 101715631349909) (lf 101715631349909)) (node (lf 1153027619828400288) (lf 6789203534629336137736) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16443547845) (lf 1098979471933276216) (lf 16443547845) (lf 16443547845)) (lf 3178789)) (node (node (lf 1876133) (lf 950356287525617672) (lf 1876133) (lf 1876133)) (node (lf 61028331806735) (lf 1153049057485979662) (lf 61028331806735) (lf 61028331806735)) (lf 1957999) (lf 3440993)) (node (node (lf 12416606357) (lf 1098994318561935396) (lf 12416606357) (lf 12416606357)) (node (lf 729159) (lf 1062950677867495480) (lf 729159) (lf 729159)) (lf 68727597867093) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 8855446045267516456984) (lf 2483101701) (lf 2483101701)) (node (lf 93696104703966975552176150) (lf 950357389318963242) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1630359) (lf 1044949473497514064) (lf 1630359) (lf 1630359)) (lf 16712130791)) (node (node (lf 46730922074131) (lf 116560715481146) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564735) (lf 140751650029648) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 6789203556619568693296) (lf 1826975) (lf 1826975)) (lf 141303956250849)) (node (node (lf 1532059) (lf 109964048269376) (lf 1532059) (lf 1532059)) (node (lf 57729259986953) (lf 7231979435594699227144) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1044942872669356092) (lf 1908841) (lf 1908841)) (lf 3178813)) (node (node (lf 15906250917) (lf 1004400582968360974) (lf 15906250917) (lf 15906250917)) (node (lf 5436465225) (lf 792723705108496420) (lf 5436465225) (lf 5436465225)) (lf 62129856716849) (lf 3506545))) (node (node (node (lf 13355835527) (lf 123155906297886) (lf 13355835527) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 1099000916034355242) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 765702100633337892) (lf 16711885013) (lf 16711885013)) (lf 141303956299961)) (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (node (lf 105565935583414) (lf 765699906710355976) (lf 105565935583414) (lf 105565935583414)) (node (lf 876647) (lf 1098975073886765104) (lf 876647) (lf 876647)) (lf 3318163)) (node (node (lf 86441664369572064459407374) (lf 138551887888456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107132035269) (lf 765699907113009166) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 7674728344649111994430) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211591)) (node (node (lf 7449436199) (lf 950352989795991572) (lf 7449436199) (lf 7449436199)) (node (lf 7584096337) (lf 792727003643379754) (lf 7584096337) (lf 7584096337)) (lf 141303419363505) (lf 3416479))) (node (node (node (lf 1171471) (lf 102265185058846) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 1071979318672736304) (lf 16711622839) (lf 16711622839)) (node (lf 1827037) (lf 765703200144965670) (lf 1827037) (lf 1827037)) (lf 8389615675)) (node (node (lf 31337759285257) (lf 1966192) (lf 31337759285257) (lf 31337759285257)) (node (lf 141300197744825) (lf 747672308961034248) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 1153052358302613552) (lf 7315693637) (lf 7315693637)) (lf 3293461)) (node (node (lf 123705863954585) (lf 131956428636256) (lf 123705863954585) (lf 123705863954585)) (node (lf 647243) (lf 792711603769704462) (lf 647243) (lf 647243)) (node (lf 9224444023324234301610) (lf 8781713156148537688168) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391829)) (node (node (lf 1378164162030911539) (lf 116011228725310) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 64327135043605) (lf 1071953479075741744) (lf 64327135043605) (lf 64327135043605)) (lf 9445818464106941382832) (lf 123155503644696))) (node (node (node (lf 5436219401) (lf 116558836432926) (lf 5436219401) (lf 5436219401)) (node (lf 105015911276715) (lf 116012436029500) (lf 105015911276715) (lf 105015911276715)) (node (lf 794717) (lf 6789194546121779052586) (lf 794717) (lf 794717)) (lf 14020088509751603462204)) (node (node (lf 119307817394313) (lf 9298167919530025418806) (lf 119307817394313) (lf 119307817394313)) (node (lf 11953940565910847266820) (lf 8560090965708674318344) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7449944167) (lf 1153025970560024632) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 127005875298439) (lf 828737104602660872) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929432590) (lf 936836693356052500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449927759) (lf 3539297)) (node (node (lf 16443138197) (lf 1004399485067329574) (lf 16443138197) (lf 16443138197)) (node (lf 974919) (lf 107762877497404) (lf 974919) (lf 974919)) (lf 16712114419) (lf 102264782405656)))) (node (node (node (node (lf 1105927) (lf 9150666008041444212760) (lf 1105927) (lf 1105927)) (node (lf 101717107957911) (lf 122606955495466) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 140751448309840) (lf 6510288981) (lf 6510288981)) (lf 1117028513516142774)) (node (node (lf 10182981044251920580612) (lf 138550948364346) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362592311) (lf 1071986467847127148) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 7010591507102250238000) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1157563659344281824)) (node (node (lf 1319067) (lf 9150593972437638709312) (lf 1319067) (lf 1319067)) (node (lf 57729796874249) (lf 7674728314962298044424) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 1044949469739221052) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 3288686631) (lf 122605076447246) (lf 3288686631) (lf 3288686631)) (node (lf 5436465225) (lf 936838893184614436) (lf 5436465225) (lf 5436465225)) (lf 62129454063665) (lf 3342709))) (node (node (node (lf 1122313) (lf 1294366) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 1004400585250062384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 8707691955289546227748) (lf 15101272217) (lf 15101272217)) (lf 136905641107641)) (node (node (lf 3691241495) (lf 138552290541646) (lf 3691241495) (lf 3691241495)) (node (lf 105015844192414) (lf 87970057519112) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892581) (lf 7674728336952530599984) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 105014166282383) (lf 8855446074954330406990) (lf 105014166282383) (lf 105014166282383)) (node (lf 128106595131529) (lf 87970460172302) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 1153035866567475262) (lf 1925227) (lf 1925227)) (lf 3424585)) (node (node (lf 4228177935) (lf 1062965520469164052) (lf 4228177935) (lf 4228177935)) (node (lf 132506252353737) (lf 855777398426681386) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856689) (lf 3383707))) (node (node (node (lf 5301854223) (lf 9298023791147809767454) (lf 5301854223) (lf 5301854223)) (node (lf 12953526425) (lf 140752455073840) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 1153018272770555942) (lf 1810587) (lf 1810587)) (lf 16846315707)) (node (node (lf 84628054252196339615170568) (lf 7084387493895012302902) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288670369) (lf 7010528434717234380808) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778560549) (lf 8707691962986127622194) (lf 6778560549) (lf 6778560549)) (lf 3490073)) (node (node (lf 15101075617) (lf 136355548954736) (lf 15101075617) (lf 15101075617)) (node (lf 7315529797) (lf 936826793187835918) (lf 7315529797) (lf 7315529797)) (node (lf 8389501029) (lf 1153052362329145452) (lf 8389501029) (lf 8389501029)) (lf 3359063)) (node (node (lf 12282388627) (lf 130856850292846) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 855781796473192498) (lf 134704738771141) (lf 134704738771141)) (lf 16577896691) (lf 1245208))) (node (node (node (lf 1225023082331226120) (lf 136350046027806) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 102816351084699) (lf 130856044576828) (lf 102816351084699) (lf 102816351084699)) (node (lf 1024093) (lf 1153019372550635562) (lf 1024093) (lf 1024093)) (lf 141304224719085)) (node (node (lf 7969714099905612644488) (lf 138550679928886) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15302459589) (lf 7674674271766769500168) (lf 15302459589) (lf 15302459589)) (node (lf 7449927719) (lf 8707800052675719594040) (lf 7449927719) (lf 7449927719)) (lf 3162411)) (node (node (lf 126456052375686) (lf 1062972116733624328) (lf 126456052375686) (lf 126456052375686)) (node (lf 114912858267791) (lf 792714902304587796) (lf 114912858267791) (lf 114912858267791)) (lf 1080995317913796814) (lf 3178857)) (node (node (lf 16443023509) (lf 122606687060006) (lf 16443023509) (lf 16443023509)) (node (lf 1777875) (lf 130852622024764) (lf 1777875) (lf 1777875)) (lf 16980582645) (lf 7600959361861928157208)))) (node (node (node (node (lf 4764852231) (lf 136349643374616) (lf 4764852231) (lf 4764852231)) (node (lf 135802505339063) (lf 950373881993625642) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 140753058922600) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466033208)) (node (node (lf 10268876947) (lf 116561118134336) (lf 10268876947) (lf 10268876947)) (node (lf 34638576148511) (lf 6789041405042750504968) (lf 34638576148511) (lf 34638576148511)) (node (lf 141302345441441) (lf 8781478938181588418608) (lf 141302345441441) (lf 141302345441441)) (lf 1157561459784024256)) (node (node (lf 1810593) (lf 138551351017536) (lf 1810593) (lf 1810593)) (node (lf 99135754527527676485861384) (lf 8781587002582412951560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196226605860044872) (lf 140751447654460) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3473729)) (node (node (lf 4228259879) (lf 1044957718626762766) (lf 4228259879) (lf 4228259879)) (node (lf 7583965257) (lf 765703206855852070) (lf 7583965257) (lf 7583965257)) (lf 13577312604388730732592) (lf 3424633))) (node (node (node (lf 110511187370119) (lf 9150404802561591132190) (lf 110511187370119) (lf 110511187370119)) (node (lf 66524816023607) (lf 1004407182319927344) (lf 66524816023607) (lf 66524816023607)) (node (lf 9150593986187708924056) (lf 1062939679261163556) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 9445854497302812360920)) (node (node (lf 12282175639) (lf 136353669906516) (lf 12282175639) (lf 12282175639)) (node (lf 35738356228145) (lf 1044923083607834632) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 8707800048277673082928) (lf 1990887) (lf 1990887)) (lf 3408145)) (node (node (lf 8191210140627843104918) (lf 138552290541646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906121) (lf 1062937482520002574) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 1153035866970128452) (lf 16846266603) (lf 16846266603)) (lf 3457357)) (node (node (lf 532529) (lf 122606687879206) (lf 532529) (lf 532529)) (node (lf 1080987069898670280) (lf 140748898172970) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419314385) (lf 8855148807692109463576))) (node (node (node (lf 10604372102) (lf 109961766567966) (lf 10604372102) (lf 10604372102)) (node (lf 1116998273120780440) (lf 1098994319501459506) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728715) (lf 882796790993616934) (lf 1728715) (lf 1728715)) (lf 68727732084797)) (node (node (lf 88520954929289) (lf 105565330604086) (lf 88520954929289) (lf 88520954929289)) (node (lf 869299194036617376) (lf 7231916385199915925512) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638241445) (lf 1153051258925187122) (lf 15638241445) (lf 15638241445)) (lf 3440927)) (node (node (lf 19596091396) (lf 950350789967396872) (lf 19596091396) (lf 19596091396)) (node (lf 1495254456089575498) (lf 1153025967741452302) (lf 1495254456089575498) (lf 1495254456089575498)) (lf 16175177957) (lf 3473755)) (node (node (lf 16308920467) (lf 950356289404665892) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 101165807665208) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243) (lf 7822239225953552613400))) (node (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078618) (lf 17181597756) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353237) (lf 936842186350624810) (lf 16980353237) (lf 16980353237)) (lf 1139548161054703836)) (node (node (lf 7969822190145161560200) (lf 116560715481146) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12027736546106405347334) (lf 9002839845076273135624) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638257863) (lf 1153049060304551992) (lf 15638257863) (lf 15638257863)) (lf 3309875)) (node (node (lf 15704998059) (lf 950340894765252622) (lf 15704998059) (lf 15704998059)) (node (lf 131405532717199) (lf 1153022669609173012) (lf 131405532717199) (lf 131405532717199)) (lf 131957436235982) (lf 3244397)) (node (node (lf 134152365310100) (lf 1044951123167608870) (lf 134152365310100) (lf 134152365310100)) (node (lf 1777815) (lf 1044939577892864062) (lf 1777815) (lf 1777815)) (lf 16980549845) (lf 9150512885654113337368))))))
set_option maxRecDepth 524288 in
private def p24759 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39b63b38e6b8f421b52734c60f0c1a130a733c47d1cb13996051800a9cc7120c7304e2b9c560b0a730c6550cf5397e38c87210f6e1db436d876b0252111424b4e33890a041c24a87630f6e02c41508e329c6b38d436d4e5d86f215ea371c6e31c560b1272dc1b5195939661e383e09caf02dc7024e558e4237140954e5397c20b045e243dd878e0f72728c76d0ed5393e05483e09c9b093c3214e4b84fa0352724c3050825391e11e82c69c8b159c2ce4e4387d2125a2f7c5ef0bf2130a720c1c1058d38fe0ea827a9c7b193c142866a9c77075413f4e39887a03e271bc0fd0046027271ac7b70ec538ce36d81289c63123c15480c7027d38be0aa847d02451b4e20e83c30da538b63b58e2b8eda1c82714c4390a56191a713c0b9017a002a6fac48b086a37d2712c611018e388e0ea824f0465388605381229c3f02a40914e1d8556031c6b94df582ae37d270dc7b70e320b0a70cc1c51789027604e800a9b57122c6d54e17891611f42534e1586020d22708c7af0f5938162448295020e04a26fac47d0d26129a6f3c31f0e9f1d3c39ac7af0e691d463d087509baf0f0c20b83d51b1635b2369c3d501aa1d3c3d786d29b5710d46d54d899b121eb26e6c0bf01f137163b686e29b5711ec34284a696431dac3b687a4963f1b6c3db8718963b122c6d54ad9802a058a568c42d09020f7a554c24308520362285c50b0a12104a551c5490af11b5e3b686d68def1b6437346eb89b214b2144c4db0a5906665688df50512066458882251bf214d40bf8aa315b206d458f85378a0e05ca29ac02d02e106665688ae10a6a066456c453585122b4457081a71bad0a265548af715a22b84130828916220afc5828de916410a261308ad115c209bc56c8289033a2c7a144caa915ee2c145688ae115b20b0459086eb0f321c4c14486e70f4e1bdc29a85370a762c746e68e048a6b2b4456c817b009214d46e28de69bbb37743754df78872104a6f8c43d01f52b466f88ad11c2200b40c18ad902ea05c428382251bed384e2808dd89c2337c4568818315b22a8c0d881b516222c7c2838e08964337445908aca9be3060c56c8e1103562c42590c1611bde057c2688b211be22c72708c18315b206bc58f8e0b1645383e02f8e0d8056104a38ac7890e29382e2d782d30391382611281729c0f1b343c486ec845708ac20947298ec21ca2702c65d0aca12dc2bc4e038de61b9a700c6eb0f321c4c1454dff89ea14726fdc4fd098537b616581c89bd716146f64aa99bd6079c5548b0503d22c846e88acb09aa00440b286eb0f321dfc5918dff0b0616bc2dd8dfa9bff37ac59182d9039137f6182800a9bf72c7c58e86631bd937ce1e782ee9bd72b846fa8dfb042a05c40168aa3160a37cc37587990e2637ac0cd8ad89bf737d410a8dfb097e05ca6fdc21503c600240b84df9897a13040bb800903c537de58f81b3162137d65708ad10a6a068c0cf8b1f0d9e2c426f9cdd1159637bc0f48b209be313846e88acb002a004458b8aa907b60bea6f7c4d502c137b629c85589bd709841378b11057a0a1a6f4c6eb0f321c4c14347978b061592359c42d0825192635987968c8319041fe86489bcf2a8c283802d02ed379627d853d0b4215e26f1c4c10af11a8e35180069bc3045413f4ddf89f6169c2bc4ddd8f321c4a3cac54b08d51bee36386d98f4e1bea35cc0d90d721b622f4c5e901321abc3ca468189d60bea33cc67908aa1a026edc02f08251e4e27d852c8e4f1c9c3c487929ba3061c6e84dd9805a05d26ebc57f163d37560b984bd02fd374e16082869ba32b640c68ae10a6a066c6e8802d1545374656c818d15c214d40ce81750a0e2c7a3c2c6b30f091bce3d386f29b9f13ec318852c9b9b168c5914dcb8b0615e26e4c5651b8f14fc2a0846a9b8b2b645708535033208945884dc38986002c0b784c30016185406482368d4b1bec3528dc18e1e0a1a6dfc081039936f6087827e9b771bec3d387069b7313ac17b4db789d60be2367c26f0afd1abe35786ce9b6b1e9c37b4db3885a36c624083e09b5f1dfc6d6c7990dd51dce268801102c91aa63548773096936ae23c842b094936a635e89218f6e1b6a3d1c3a1074e0e544904739847e090c3e246b78a0e14f42c046b5858e1e7c3d0871c81af1e8c3d286b50d6e1ce436b831d07e2035a6d3c78d0e7114d65688ae1032e2b62299c535096e14ca6d2c5c50391368e24584350d1e129a6d0c10b027936062468d809487290c52084129b3f09bc0f184c102fd15de6ca85769b3b0a0c6cdc6590cae130a1a5cd7900150d161a583fb068936661ed8d9789ce0bea6cac5470a8a11aa6c9c35108d615141c54d91887603ea6c7c10d0015363621d80fc9b171d94290c7af0e9d147e29084ad0a3d36263d787649b0f0d3c1ad47498d6e1d226c2c0ab01f5360e24583b11b030c041c44d7f8caa19fa2bfc54902fd15f62bf84bd0af935f624484290162090c09680d904fb1b6c3db86d081ff095421e80fc81eb03fc1ff80f484f709f4234827a9af714ec2ac4d79818204440a24d77837e325a6bac55d0ac6130a6b9c113027d35c621482410c3d359e14c8d669adf162c2c38d209adb121420b846d092d35ae085813e9ad311bc1d284989acf02dc0944d6588de0e941ad4d63890a0ebc211849a9ac311bc6afc4851abb0e946adc4230925) (q (ReplayFast.packedGroup 6 0x1c94333479f9cd61e7a797c05d1b413c3e1d98f0e9e5b0edc23e831f88661292069c31f063a0f3c0694f2b86be3ca622386669e4f07d40914f25850e1c543554f238bee1902790c02300853c7e3a386e09c9300ac7244f1d87e6187a0ecc61303b2178a78dc42b1d411e9e21587a69e33130c78bc3510ae60e0a3afc75f0ef13c5613c846a9e27044c0a2474f897e180a0ebc31f0e9e0f42061c0c303ad1e7e36f87450f3d3c461f8831a9d8b1794762437f9b2a0dfc1a94eb984823ae2787c30107093c362168ea09e170bac77f4f098166090406c4f0785fa0daa3d0c0c90f413c1621a868f09453c0e17d84e309ce19fa780c9210ec6125a77fc46d0bce35b46c5cd8b07a13bf63b18921024d3bee1e985210eca125a77cc73f0ea51e3e1e985210eca12523a4c7490f1d3bde05686029deb03040054ef38aaa166a778c42309353bbe1ff8da09ddb143c32241d783ae022a775c4e705ed3a4e20e85e708ea0f54369852107e63a4a774c4351dcf11f42524ee5869e0daa771c4cb02c53b4623685e71cbf12546c583d49c6f03040454e338a0e05da6f5c3e51b7208026ebc1991ba207ea187c30f0ead35a626e82f686330c6430e46258e7a35a431282e90bca0f92363c6a30d8d0fbe2f38d7086330fbc18c46258a2e18926c9c9210ec6126a6b4c7370e7a145c18c83ef0c450da61a783689abb13741794ad98c2219123dbc30106811ebe2f286668f5300a420947a788f2128a3d0c0c300151e7e2438ed08f3312146b4478d890a397a3c4c4851ab9035e21380d68697123c1a54787884638ca3bec46d1bad1dee0a98e368eeb12346c9477189ae2b623b0c4c71bd504ae244812a8937121424d436b890e0daa1eac3c307a90f461e183d08933121424c412f891204ba093c489024d04b6244812c86df121c1b74369890e0da21b6c48706d91a9e3cc86a68d971e6436547118f521c42364c7a90d911ba63d486e88ebf1ea43be473f8f1a1cfa361c78d0d850fd63d083f48e7b1e843cf472d8f5e1cb2398c7af0e791c5e3db87308e1b1edc38646b18e2e1ac23aec7170ef51cae38b872a8d771d8435d470b8f121c2a366c7890d9912d63d384b485ff1e9c17f46a38f4e1a8a3adc7a70f0d12d63b884b48eb31dd425a444d8ebe1132398c75b08991cb63ae844c87eb1d641fa42ff8e5a0bfa397c72f05fd1ac639882fe800f1ac400346ab8d56001a353c6a7000d3b8627a816c892712142494edf816e04a62448128892b121424a4edd8216051c76dc0bb027d35c63058d709acf12246b34e9f82aa3a7a568c3c715a13a062458e809b43123c6d045e38792178a045c3cb011512a624584a8894f122c25344a589161292251c48b09450f961e383e487bf0f1c1ef43e3878e0f8a1c2c48d070912ae24584aa870f12341c34383891a0e0a1c4c48d07110e2e246838a959737445654aed83322bb207fc0bf01fd050e24781429ad7123c6b5413d891e04f209fc48f027d050624781409d5b0aac7564e31829238c26bcc48f1af13b66005809d017203da76bc4390a5619120a2c48f02890f862178481078e02b41f04ed58606104a769c2eb06353b46093844906d50f862fd83e09ab7108c24280d91cda356a35cc6b90edd3b3e26d8603097e14b2750c481078e02b47504ecd891a0c042094ecb8656104a764c2ab018e08ca3b6c7b30e831db43a047258e4a1eca39ac2fd1b0e0c6c39a873c9d2f02fc07d46219d2e188224bc485092d3b1e24480b102513b160468e589d87194c32884c29d83115c75fc4690cfd1cde3d087369d7b39b406846d58daa1e8438e82c29d77122c23d8689094d1bf63cc86fc9c9b18442fb8e4c9d73182c3114eb78aa219f223fc43108fd1cce3a1873287a70f0c1e94eb5891e11ec21b814f094d3a762448e9c9d671d0c35e46ad800e1d8435646e589121b9223fc5ff08fd1d5605880d48e4b1db43aa46c58e4a1b12758c0d11cd61b023a1c7b70e85036e32a85f70cf5034606d83e901a1393e735871c8f171e343c54d8187fe1044321447f878e11fc72747ad87663602118c2310f59395624481bf00aa3954162471b9c221c6a757ce970c3d3ab624780c70226051210ac201042a07fa755c6551c753a361e384811d193aa6032898c84631ebc3ce422f845e10441184ea7815202fc21880f89d4b115422b827e9d470f0c2f383d49d4317fc1f04e1d891e387274fc4371ce302fc1268e709d3b04a458fcb1f058d3a6e1bc80649d33075412681fc9d2f14843ce4db3878e36ca74ac3c305d60f42380c7b70e013a4e3ce861e9c6f11f4085848f017610dc6b58da1094e0b3c71b81229c3f120470f4e91821e3a1a3abc7b70eae0fd236dc2990db6395a747ce2d058d36c61e38db09d1b02a421883e09c57122c1db84330945386e08782b08db71b6c1428e1a8e471c94391476b8ed60a147154e8b814e3a1a744c1bf058d3a1e24181228e8f1e343a34e8580760362741c25701e93a06346847b094d39fe21285170c4539f615282de9c63042c7184493883e0ea42494e7b879211aa73cc5010a5d39de01d8abc9ceb15f44eb4e738ca219ea738c0a701f1034e1f880d29c8700ec0694d73891e35ca204c409082235ce1538d729abb1c6439087b70eda1b6c3b58e4302511b966ae80b10ede04a439286e48e071e843814e6f81aa) (ReplayFast.packedGroup 6 0x209e4dc88250316293426881610dce1b6451f89c31366295c509848f104d26ce24782b9056a0acc101826104de28dc6df89b30236271a4e1ca4d09a2058437386d90de628fc246848f13860ae415a82b3040609841378a37039e0734258800302da27bc809898d00b622e24e1ca4d09a205843768715147e123c5108261138528861438a3c94270b544e349c38566271c16a8a569373117422d828f137209fc0ea8887091e0a8c41b49b991320a845094977838e1a5a1edc97713722a6c54583db1ff920961cc88248817102c1594983891a26062a4898092cb12342a484fb0b012096246848f106e22e402d806513050e660c38398873716b42be4399832606341cd8a4d147a2594246845b091e113c1cc882503da19fc5298663133b20d402b88b6904b28f422e845b050628dc13388248817117422d8a2687c701944ce439b93860e664b28a131442041c246848b08160fe446588b907360e6444383e30ec61dbc49086c50256049c039829504ca09a405880371152296c3eb824b03d603ea1f1c48b119628bc461849b0842108c46987d7049e17ec1f143998916232c24688b90736041c20583f9053e3cdc37089210d861d8c0398037145e230c1cc84210846234c3eb825b1b090e6624588cb091a0e6445c4a2f882e3df2510c48d08ba116c245844f07f2232c45c889907360a0c14081d503d607b414788871cb202dc51088c2944f07541414a21882e3df471a812c9427123c41b49c383362592412c48d091e209402b888c9303141c2c049659302270c4b28a1703261234245840b091e0fe40a980a7202e28841dc8a27142603ec160803f104e227403080571311289e50b8a2708ba116c247844f03ca07cc1268283145e19fc158866314360af44534965a032259480d80691311406e246848f00c940660208027004627b40d08988a02f1234247806d00de26244b289d7804601824e1c187031a28324c0c187031a270c4e3819d13ae26044e349bf8b0615f24c0c19b032e26044df90158a0e3762809c48d091e40460168066a01f10dc253500d887a191a805c1fb07b607e2804c00f02c5401e019802d0709397629e85070b4a3972802c3311b710e6602b839b1b2604aa1b6c56d07320db2801c53d0ac940062ba830707053ff619b8d5c87c710f40558ffd07c53ffe0aa8f2c9ebf0e547af4085810a002a1f3c3e707e2125471a81289ffb184405f864501f63fee26e833705ed308628b88ac983730845e7859318353fe605483de9fef1e2c3b44ff589c6139c33c4ff384023fc604381e29fdf168437541318262017a072c0e500813fb63898dad02c9322e1338c8a9cbf105c72f4feb8d8a1dba590c14d027d05660ac8e808c472c843114fe988f210ac2534fe789fa185a7f2c421092d0e8e23783a309293f8e02e800a9fc301a45a24fdf88460eac01d849b1cda3c227eec7671ac13f6e1dc8fd98ba20de42e44fd789020f72363c00d1d8e04b4082810300321b1c04c4ec58e7a39ac7624f91885a3e427eac4811f553f4e21480d49d8b10a46b88ec501a93f4622a845705013f3e1668bd29f8b142c0bb4d799af23f140a2834b08ce0c241c24fcd8a820d4a7e5c42d06913f26045800a975706845d54fc78182050c7e2c0c500153f0e327866a9f83058c7dfc51b1f7b1d743784141822605027bdc3ff081e0d1a76fcf7b1dbd001e27980069f7705247dd4e37822238da7ddc4831f7103060608d6a9f73042c0914fb786f20ef27dac34f06d93ece2b0867c9deb031477a47f9883610943fc4eaf8bce3aba310c41b0c420f52336c5550c9e19b27d8c433076e12aa7d7c2eb18193eb61758eaf9d5e0f427d5c10f02453ea60348b429f4f182c799480588422012725c0b11c963b1a402c41b085220127d2c47307a90c9e19c832708253e8e27f84fd08253e864048423128137760b0828d9bba0a32737ce6f1ac13e7e05980d487a70bac1e94f9d8c3e2c8659084949f3710a439e8e6b0c460fcc06a4ef985d63be27ccc3b509513e5e0be84c29e67106c2f384751e653e5621984a69f270c546064f9186020ecc1a44f8f875e12627b1cf63092d3e361fd84a29c530bec1a0425384a618447144f8b8bce187a7c4c1c300ed0efe1bc83be9f0f16f42514f8588a6128a7c0c68b0bee0b847c086789f07009c0204f818b6e190206dc48301b53dfe274860287df0fbc5908d6c9c531a447144f7d88da12527bdce351ad93de6241868701b53dde0e1805500ed3dd64908f369ee70a8c7b8c05502593dbe14f81070ec6248476f4f6d854204aa755c1131d553dae0878eaa8d63043c1528eaa800f1ac40034f6983d209fa7b3c4e11ecb14f42614f63964235c27b0c18104f51b5e36b80d89ebf015c0394f5d80ae049a7adc1650e571cac3784f5999760f3c5bd4f5789c60bda7aac0571e0d3be62398d871df20f427a9c02300c53ce679c81269ea301545a94f4f9ca2125a7a6c0bd00893d2e20683489e530c041c143598aaa3ca41ac4f49869e1c5a7a3c41101f13d1627382f886d30bf41b4478f88da105c1ce82eb0f1d3d0e2418ebf9d7e3a1a7a0cd8f02453cfe01b823b01e93cf60f085e29c8b013c0348e4507153cee05d80fc9e730fc41b54f37853e041c76f4ed9817a3b6279ac3010779379e17584731bce0f4a799ceaf07a93cc62f283d48e4b))) (q (ReplayFast.packedGroup 6 0x92c83682e10d1641c63f78717104141be0e380b108de108424b87631242092c83790711ee20b82838c24b05aa1a2c836906aa0df02c42378421092e1d8c490871720de3dc61478f70a0df092c44c906d83aa261413d506b8f0e241a834c68b1cc5419e0588f70a0cb008c831c43b0089034e210846f073a12543b38e6b0e6e362c17580d30636186c1f88d5a8107020c6b54f35868e3cd41a2505188de0e748285061887639c282fc7a51ca24162741c153014e3a0a82ec43b046e408e01380449c3f029c70f43559c22148423b841b0bce0f441aa90229b170e741758d8b0929387e21889931c3e407c6c7471788ee108424b83c31de6179c38b4deb9bd639627b0c24b054a07541708f6103f11c5e3b28e110ec6122423b81070c9e1c5c1aac3550ccd37ae2168deaa0b736e41f25059874a126a82bc10720a5415615089b8a0a701540955051862a0d8a827c483015a17fc6f5504d8eaa412e7368d5ea0930a6414a88dc9efb3df44274e55820e0a1472a50478bca179c7c087dea08b1c7c36180748e930e9c2b68fb50e921eda7dac56d1f691c6e38d82c4a08710cc1d88e14963f015414d8b1f025933ae5f084a119d541061a78057024e3c7c1b5503ba076333281fd0371781338e6718bdea07b041c14a8e9ca0772f342508cbea0732fd469584a11a3140de64d84a119412a4623e842b1521338e67184a119d108c61188666a06b339463d826719ad40ce30588de9db30ffc76c503183b640b2817c4b9097a14c2816c0b9011540ae1fb840501f13d1e1fe8f46a05302f401a502788d2048a657cca5195e0f3c5bb4f7d852a3df2812c3490686137626e82faa033008c0224993944210c480c4991932626442095023878611cc3964de7873e145c6f343d588360f52810c20103f2176c0f1501f817a00fc07b50199dd6406280ec10f1c4140660548db0a02f3a1c809c0a10015404623b8421092a1d947fcce110e62179c5294fef8902043c7dfc0ad02453e8621983b109493e0623e842b015a39621e9c47307a5020e062808300151f2e28b87ca9efb0a444214f0b883e3c2a1bfc45306fd379e20c8de69cab0a6c72a43e380d20f8a6e7c4db1b9d397e2368e5e9ee720147d04f0984b23e0277fc0b71ee53bce20b8efe9d7310a475c4ed188523c2275fc4fb1fdd2c8605d8b208ff310a43fc4eab85563aaa754c9211d8d361605d8d848cd310ac3344a0d82aa28320acc43702b139d61c483090015394e08581470245124e24983a90ed21e2c2cf4d85829a35ca359c3c70d65351610081f90bb6180a6a1c03b1f112a6e2408a91815a0f7a336c2850cd92a2e72982bb057a2f02543c68d1fd12a163438a798bee19e252dc69105cd295e1fe823494a711dc7954a4f84ae0b7a510c48114412936215847907b90f562f383d4947f120c05685ff1d7d28de6a18cbd0b123512519c4690cf909ce139846a945705fc0ca4a27821e19542354a2188623fe250dc5610cf1284e24083de8e4b062c14143d588ea1c941ea47b7874e3bca337c3b30f6d19a623c83de8a8b13ec2a284c2888719a4221866e941b11f48074a0988423b42502cd930259280e27182fa93fb229444f85e7114d27ee246848b077927e62d7857c93e7153c26145e98baa17a24f7cfbd0a3127b6280817293af17540e946498c921bc24e1c501043605ca4dcc1071d8d26b60ea82b493571aec37749a58b661baa4d1c33d0089267e38986fd039d05de01381769333060c140498f8de21e142ac4989813e030a22ec45d08b638ea4c2c18703f1260e013817492f3009c0b849658a0205d24b0c8370546221a4aec6310c0505be0b78234904b0a7c47c444f85422162205c027034f141c0ba419f891e0aca033c067034e067c246848f00d20f8c03289a50afa16b44d543db803605b21ccc3170a35067e0d38067037a0e640cf8195203612341ed86b7081626240cb89848817066c0d089ec87b728ac0cd89a4833f062c0d38067104a0f6c37386ed0de21bcc36c87150eba102c0cf8979089e2694246848f034b015402c882a833f12342478983033e25840d0806512b9067e2bf82610a9212342c084ed0afa160c4c18965089e067c4c28a03034a27e413789f3131e36fc0e789ad0baa28146cc8a0913f616b41ab89fc931f123c10182b505720a1a0cfc2610342067c4d18999133e1344137851b131e0c344dc816d000607324dcc48f0406081c15a899304ae011a227c48d091e275a205c48d091e29e44ba898313ee06844eb8996834f2094033840b0316270c0d343db8ee2057c0b08def0022132c26883da834f1174247844f034606a40d389b9203625744d18997130a2664268802702c21bb438a89ab050e098415982d50016028409149c3891a123c0d48065091a122c4d583e307720ef418685bf1366267a4dcc48f0572406c4cb898513320b0415a821b13250f8e246848f00de0f8a205c40b00cd26ce265858d09de3efc0b0498d8b1a209e277851a88171234247819d034606a44f6901113110f6e1ed8a9080cf019c0c1806713721234247840b1436209c54281b500ca2662413c48d0afa16bc543440b891a123c20581c705a20b4c0328e75146606d44d5440b891e102c15a4067873212342478827032a28344d98a4f036a2634033802d035e27ba4d9c48d091e1adc4f781ad1d51) (q (ReplayFast.packedGroup 6 0x3ccc4a3476d87fa0ffc11942e583ea0494003823182ae074e34a87fc80a70b94465805310c2055c23e8fab03a6092c23b85550fba08ec1184229804601020e9c1570aaa08040c981fd08fa048c231818d05be308c2f3880d09162f9c3b68047008200a43fb8433044d014e465815708fa3eac172805308ee1794091810103a608ec12582290aaa11f40ab8fab046322043d58231083610a43e648818c16221a3d1c4b90982180a114c23b0f46122411487410c3e1e741aa89468f47106c21488068e83182c47941d39196055c30c82e50cba365c02987030bca074c767818d1a8a218426285550e820b4c612474182ae11f47d581830aaa0ae43d18f410fae155423b876d008e00a42198fa106820e343a087ab0ccd1d063d9874106be0d3c45c47a399da2df46728cf118f630dc00982651bd2058a3b6cb71019e2b020e9c47d02ae186432e812308ce118c02987031f560ae417388610aaa3b3c3b681ed09d2180c0c384bf0982174c2eb8d8f03a61e8c3eb87f78482221a3d1c48b0f4215e411a8dd90066104c1c58433093a1e8c6a48a370b1a32fa0e9cb7d19ca335c81a80810d4a074a3b6c65d0c32351425c8a2a8e77179c45d47038fee1c0a172c47709020b940ab842b163a399c3348fd5071a179417484e702460bdc0808fa110c215541b1876d0e76193c49087ef11fa02c47ae486180a6233a3d5c64f11311db623b83630eda199a114c64f1205089e114822708250b9602982b9024a181c2aa889105ca1eac5c58d2b10c209843ac8c4b00220a1c3898dad02bd218609286070aaa224402982e50f5634ac30c8c25059a34e44308db3184214cc6a8486183d2220466f47ab8cba12043fc85650a7e150425e9003078e186403386eb08d6045c0c887aa8eb312040f987588f5730a45e9858d183d0b9644881250c0e1554240805308ee37ac2f2860110c2340c3d58f6105c91eae2aa84770f561e1c69c47ab851e1eac083890090c312041e3865d0aca019c2a0853f08d6040408787870f57286c3d588610ccd286e4908ec7102923666508d050b1a33fa1fcc3f908d52246029865d0c321a5a440c26311210b9617287ce90c3193c44847f989c2138c1f247f7897613042b242e584822202029c1250b06001c0ab847d0d2a3cb47cc8fe9024604043fe823b00a621840e382e5051e1fdc2f3880c8fef02dc30587f908ee187c3cd879d1242148409780570fed21860ab86951fd211f40918101038e0b941478ea90f3635c43eec5e71185014e0928583000e055c34a8f2d08fa12a47f487fd04961fe41c68f9900a6411c3ef87db1df21f72029c1250b06001c34a815708fa3eac0918f2d1fd204043fe81c705ca0a3c023824b01621224563812900a61b74327835511d51ff60e382e68fef1ff474a87f6800f233c003860710e6218404680ad10de21e434583a51cbe179450d4861811a02b446c886e8e2f179472f460790c21c5c3034d658722126a46cc3a51411181e0038861102a02dc04682411fa6181c3684861800e233c46588610fce233c00388cb10c223646b286b1104108c6118861e9acb02341d28a09015a203246cc55710c31084237808d1ac21d94290886111b2359405688f711d63cc48344d658d62235246ccd610eca1484210846f011a3a8c05688c290c321846b087631242108404687671cd61d54058823b038e3dc423782e10d160e9483548619ac21d94290842108de02347518763124202b482a88fe8f0f0a8448047599b66416a381c4e10c05072e120860b0e7a1c0c6b8820d0bca072c0fe472f890211aa176c6c300e1001e465800705da1c5c3e18fdf10511b26398835a89f312041f242ed800e233c38b87c301660904210846f05da417c75c8d710a1e17946d988350d1619e42a88a03092e1d943b387311cd63b447e98037068a0e341d9836306be0f3c1a7886085db10842378f630bca179c6d9882c80430f0c7d283d10eae0204176802109f2024c364872e8e2f1084356c46f092e18263b1860792423bfa1fac03b11c1014e01d88d8800f20dc467800700a60fd22abc42108de0e9424a87631242034a2a9c55b09850fd6210846f074a12543b786c511c61f9c01d810980aa01ca003c00700a70fd4210846f092e1d8c490805301a71fbc150905681230434061405387ea22642378090800f001c5688db30c0212041e3846f0842125c3b282e900a611bc3f388dd01230e943c34053821e1cc423783a51aca361c1a688e500ce11ac1d990011b35001e048886f000e024442f80530f850246003809108de23ac1fa8927073a41ba048c0070122108423783a501a61a2c08487fb143617946c541098f0e2262069c0d320e2014c49740d39e161c5c47d409187ea238c3f380538076034a003c88707ea014c00383a520e5001e18683a504960fd483a842108de12543b786c50ece1d941e18485109e1f0c0e382e70d1621e42f38a092022193c1aa85570aa6024404781010212001c06186090c0e002c3ac80170d5941d6210846f092a1d8c4908899020e41d41478ec720ad41d60e382de80a7014c1d283f520e721bc237906f901a1e1c47f4053874a014a1fac24b054a41b2029d06f106d001e39e8421090a187c30e80cf019a01cc1fa805300b2001a837c46f0842125c3b1892120de41cc14782a520af415c3f75073838e) (ReplayFast.packedGroup 6 0x145c2494e559f4614b2412c82511bd37366e68bea9c9713440b04e0d8752126a6e6cbd305822fea6b4ce4b0eaa11148254d6785161c543c04ce787be3bac72c4c399e9e1c8208ac09f022930867fb859c947f0aec15f8bc291bb2a2c5f647e19fea0bea3ecc0ad0bfe1fdc51f431b85fa0e3c18d43dd89c613841ee46ff853e1b6a37dc02f1c191b962f981d88db711c437246af88e241321acc02300150c6620d8f8a84db179c18c421188ee0d6208ac115206102de3918e88803f007c46a409588ea179c71e401f800e007c04a826d016e23740538fef021e23ac8188f0b1872238a05bc4211cce1dbc39187630e022484305823f053202dc10882c7034204b204ac01f073e0ae430c820304da1b6c0ea869b17ba032c04a80a716e502566df80810dfe1abc04a809300263bca36dc26d11311b1e1d58078803f001c36d86fb0d8e1f9c00f8dcc8d8f108473387671cd61d8c49086db0df60e7c15c8619024a090c3aa808d0d8e1a6c5f58fef1f5635a461581e9056a3a92363c421016239ac12180d90eaa0a641f786c68db71bec1cf86db19ce1f8236dcce70db609b43ec46db8842399c3b18921003e359c36d81010fd712047df46fb99ce1bec1cf87eb0f8e09b62108e670ede1c8c3b1870d1242041c14a828504d91fae72a87ea8df7080c1cf826103aa3e6c5ee8815084211c473387650a4237347798c2100261bea7cdc39f0572186434d4eaf811a3e6a6e6cfef1019294e2f2879b8e623844529426d8c9e09b4095819b05890f0e2858174803f179c23a841b07861224305823f053202dc67b8eaf1e661e6c00989210eae359c00f812c8df702040e686fb01251fa61268dcc8db71f7c36d87e89ed3135c0b246e3805a017a094c6e302513d8e608870318290da61c783689ebb10847334f1d88ea3082772c4751c791b6e11f86da9ccf11c424b4cf388e21cb62108f9c87db0fa478e439f8922001a1c8c29b1d110c661cf831880430e4477240078e5a232c21b847d02aa129405380071442399c4c98331203e03d46c78f26800f230c00388a911961cb474f8f5d11961cb474f815508fa40748248007014e10dc2528a0d0c32008434c8e87020233ca010c3b50d120fb406580210bce23521f6c8e511ba0fb447b4f5d847e221a679c8cf110e02dc67943d185d60f4218cc47305d6145c18c4e9d869e3a7230fc47d02aa4072010c299047e182c20d84731f5a00821e8c41b08e60f42010c0b70c16122420d84730c3e1e6c3ce89210e021484010812c9d33029c74c4f5b807e002a010c211041a015c01042f389c60bca18cc42506313d5605f824d01f51cb6003872c9e63195469c4da788660ec4251431987a21d4c2908da70f3a0c6235ac6b50c3d3cae2a683529e3f0e546c34cf9837e01d258fc0b7047e2c7a396ccf90fad0fb602b834f08ee122408382950c9e04ac09386dd07da1cb2754c2e915213a761ca836a9cc30e841a78f54842f085c2094e5f8856399a714c43306020ec41a146c98d921afa6b4c8f70bce23aa6a2c3a100f134e63448fb296d31cc47088f2a96c72da45b184a116810d762a8835c9a030ec418084331c5133f627184d9068123360e288cc99f3339c45443eb8e3a0b1a093c489069e015c1ca9041024e0fac39686dc8d5715846bf401f803e040c08286ab0d9a024a67bc60b047e187a679c1c51d391f863f0823f0db61faa678c1c11189337e0568cde99db08042708d448cd7179c3354ce7848633960588b1e935b0a0c4d6828099bf18046d84b1f837e2c7a02dc39300b604bc78f8fb499af17946d94007800e054c4658437014e095c63dc0f91c5e02f46c74c4b88be0e2a0e9c4b703a530e621d901f001530de1c585ad0709302e011805e800f001c46587d702ae2354740868d0866011c4588b9980762b1a5c5c047158d0f560ab868d05cd0b3608784830caa0f5416d82cd1ed239821eac10f09063a440f383d496e30cf429948fd821a078a440cff303f51fe625c84bb0cb51fde24083e587ca36cc3fc82f68fbb12dc30b47418bbe185a39fc17102e600c42854541815a111e2158e671dd619a2220c11908d50f5632a828304fe062c167867c86c7162467c435d86ba11041b14007800e1d043ee43618a82138c23586590ac9014e1978d68800f014c00385550e82232c39f8361088e055c611810f011a062c3fb864b07aa230a3fbc1e70505111e1b080070aaa023411d88c307aa3a4c32787ee86c31cfc0ab80070aaa308c00385550e7e11f40ab808d0572111c1308a030322064c73e836119ce33cc61c8287002a135c7f644478aaa111c461473f88fa055c00385550b06023432e86191b321c0c76781ef03ee07d439f87f7054a0d8467e851711022dc23fbc7f705bd1cfe2aa808d18162e6460c851705de111e3d583d486c311dc5c5841b1d460f543a98521088e1cfc3ce836106be0bac1c6831f11f9308620d8ea29717203412088ea96fb3274680858f19ed2dc66788c371e660bba50dc055038601d247ec8e31ae21fea2a0c4e30a8215923a0c0ad00a50bbe00a84d71eb60bba0e9c4bd0ac9001e0e980ad000e08ec046824b0e8122ae2a1817e91232b1c7f08bd285cb00ec4554007824a001c0ab8695015a0b943ee8c2a83a70494003815703a6233a430c6631aa10b9617288ce8fef060c13d47418e82)))) (q (q (ReplayFast.packedGroup 6 0x350c09750d7867a0f026a1cda91a850dbe01d82fd00b20e5c03b8eb306dd435662a8b4f035a31c239ac2eb0e69434e29a8fc6a1a3136c30190cf897e14c20ebc47303ad43367368f9ea197407c03246a3809200643514df3802637ca4ebc08113ad43261e78c0ca18f0bdc6d982faa18b30ac60f861b17d5430e1868042a1830f3c00985e9810217a27a4c5611e910c7601d8243075a145c163871d0e6e39ac18e8e849d8b02cc7624ee782aa3b9a85fc43307623e1479450bd885a011a85dc02d00c53ece3458fb2a17300ec1cb8072a0833bd42094f15815210c407d42c5837e0b12727c4810152394a328ca3b0cc6294213bc0232081076632881d883a309dc78a40d19c9e034205ac0b503a142de21e825b01f53be618682eb07420bd46044ea5872a3a92212c4250bce3be285acfa30a5d42ce7f5849887db414c6d48b1e815f02bc1f6823b01f1414e14d90529d17042c74546c780761b1a745c1471d1542c61758cb6a113051c84450af815a36c2856c4e10ac9151e2a3835287d739ac1f550ab8d322832854c4391d99054608582a702a13b6676c80fca14f10e41a450a586f215f2851c89921430a8441b40858176021272ac4df1ca912c6258816c8657101c1fd840f08023e8c195852ea13f051c6d0509d8aae001a84dc4d90ac9426605e8f2e9d7b3af424b4d5582a635525b4c4730aaa0c642f38b690f3941d605f8237204603f2703ce0720e9425e05e87a8a12b0d4c23545059b2a141282ec0bf01760ab27d8cd9506e60d4a712c2ab1c4937de297852d0c2237da6b7cfb11ade345c2c28d189f63346c69185911a4d355605f82571ce23a0c1fe905c90c321846aa41d787420bac0eb4e038ae63ca26ddc13700c907461248dbb03a129e607880e108250f6e00783db1c06058a0a8c15108fa29e2751cea30f651a5634a8fb094f3020c091425d84ba050a341c5610d0629e261ccc3905893fb61428293058502160a78437010a3fb2849c14b1c39388e3088e22a12310d4342813ea11f00cc0ba413f88fa052c2534085810a04fa846c1532117389c71c4ee7886e3b9a844c0bb1c73029c12d8e38a10f10d43428e4c8c8719ec320864309fa3b0a842c0bd007e363206ac0b30482035251fc5f909b2190246ec8dd151628fc5ef49f38792117c23089f28e4f134c39342e585ca1f32393c3cf1be61c9c2f55083a1022fb41318269176942061318267176d41f629d817a975741f45e78bab168141f683e907f835206ec5d0507d9662068c59645d58bae177c0ff41d18baa07427cfc23d1f3d3a162138e84971700ec5c5507b8d2a3e6283cc10b02892aee1e682eb05ea2aea83bc6891f313d3607c8f4d01e941d60408092a0e741bc79a83c0a0e32c3418a8d14a0df10e421a83c0a0d70d441c550698012018a82fc58d0b26355a375c1d30dd5416e0ca867f1afe194c0bf46238842188a82bc7991fd73fac03a425d887a0974042c0fd01f2008c04240838236020a826c4c709ea0c5c2c8851aa0931ba40b1431d87d20fc418e50478292042c3f550418082002c605811120591c960878724a07b108424d425182a609447535035886a40c623e84a2a03f0e0c1c3830900bd40462418f498caa19f2243c48708de3d226a1c3ad1a85400e14b8e409fef052c7964ff388fa055c2534fed8176053c0a14fbb814e3eea2bdc57b03f93f86083829502553bce096812b07d23bca7eac4710931364e6c989b89f6b0e4c7da4f7da0923df21bfc46706fd3cf63098f3c87a710641e94dcf8b4e373a7dfc54d02fd37e6112826f1bf205fa762c2411d8939160358e448c4b109431241d78832075a39ac38f0e6919b623b866c9f5b248474489049eff141c5514f6d8aae207a7adceff1c6a1262457c03b115d3a8e7288e668da31b4473589210ece3a8a757c47108da25226e2ce511b8a3a8e6af84451d8d1abe21186ae930b02c4096461d8846399a2abc557084211bc7b684968c0f140c30b45578c3a155c7bf89850c0d2c7e02a8cf8930b029c32a810f024a261458f88868c3b18742ab846f0842125c75787628a4f149c751461d9efe181c0538655021e155c092861d130b07541268985135918767bf8607014e11fc08a810f0caa155c2418421024a40cc48a8d6d0eca1d9c290873d135a0ad40c5827f0cfe07a42f28d9707a21874487850f1eb610ec7bd80fa9f3b0ffc11c48d78542235a7bfc5571efe23527cdc46f092e1d8c4908e89120d3c062378f011d113dfe4548f618842399c3b786c5037e01541d280749d5f248474488f89d47148c2614e0d8162090c81e457b9efe07e2282c5050af51c5e01f8d908c0f155c248812502b5155e2488153024a155c2c186068aaf12440a981250aae181a358c4210a2e38341d487671d5e18922abc1530842186424885571f361ac432e84711cce1a5c3b187651242148438b8f61011a02b4751880c8d6318642ab81531f361ac421083af09361d8c49087179dfe1f9a358c491054a1ac40ea824b0d2e09ec7b082e1075e060404680ad03f61c5c4054f9b875e358c3b786c514353e2e3b189211dfe23da2abc1530aae358c7b6c76312423a2444c4f4f881a00d2048c0a101213ce61328c729d13041c7444e7b891a40042618d9b1cf53bce22284949d4b0d3c02b8f389d1301547b64e598bfe02b43fb86788927) (q (ReplayFast.packedGroup 6 0x3e1a1b3c2d71381057607689c0800300044f58367095a05722b7c3c909b23d9228cc2d5146112b650584ad1c26261a256c06900da258c50f8163804e268a0aec36702ba06544e083c7140612b44b18a23143a3f0408d89af0a320c341888a1f02c628c228cc3671416132c0b086ef0e5200044f583c9136637cc5148a2d0a0e3d9a256ca2306ce282c1e38e0b062a280c50e4367a21a0d9c5148a310b5e07221b3ca310ace0d9c200845f071644642568a1508c6118450c8281057623e414e911c86cf28c41b388b90ade15b446785190b82288a88fc58303910d9e518800113d6009c45c856d119e171450f836700c6261a28cc963001e3b8c378875d09960f1c28c851b0c360c3418a8a2d1e8a287288ec00113d6117c200838b0706384c2e28a2309960584376870b048e18644e084a10d3d446616e89c0a22317141c1510da222270277bc30d062a0bd450e4e0b800227ac4d98069145240544c34dd38b720f020b1c45f080212841dc8c37078100060008e0b02c612b601789c082c7058c2568207141e0f2410183cb03c6285413086ed0e2a374a705c163095a081c50783c904060f2c0f18a1504c21bb438a8e0b1ba7374c5054e0b930e06ec51480011c1628c2256c4ad14293b864b18ddf80de287a256c4ad13811bd626d8ef6895b058c376870b0dce1bcc00084ad048a046c4d780cf12c63f044c3801d03763b845148a230342282c16884b18b560722256c1630dce1bcc000846108be100422882b90582282c518802f130e00740dd8ee11452288c2d58ddf0afa14f41c284a12219058e0b183c7095900061e38001095b135c2688a1d14062892000c0010dea1ba40b1c163002208264d7816982362702000ca1904120f1c0b486d90dce0004770816d144612b40b18015001e28747fe896280030f1c000801b02c63b8c4b184d714463ff450e4169942a28641048403047610140b4823708c611841e483cb0502078c5078263039a073c00184b0a2230b745184fc187960d626ddc9b5019e25ca6d4c9b1019e259a1fcc3f707f11cbe277800f062e3f0208ec16703f500be1688137056a00bc09b8dbb224a047425091110b5e1cbc232901e8e5f043c09b82d122310dde25b84b90af10476017813705a2056c08e869b087a095405380bf026e447208ec13705a244940878655223103c66d48f76805f04dc16882b501e236ec168802f076a0722073c3c70e5d00be017813705a2056c0788dbb06ee123410f80e71bda29e42289120805f0b4409b80f1005e056c05f82b3021e36ec1ba848d023a11ac1fb911e805f36ec0788375026e0b4422a81c9076a0ecc0ad80a7005d449609b82d10565448e20b86ac9d2b106474a4fd59d1e3f5208ec1d50239116e10e821f08b5448609b82d11b7603c41da815b07660dd4017c13705a20ad405f82b3021e36ec2469019005e03ec1fb83fd224211aa017c13705a20ad405f82b30426087c017511b816200ec09682ed0dc1295e229838281e304dc16882b3056a03c488d815b08fa128c1fe83ff03aa295a890c27114ad446e09b82d1056a0acc0ea813705a20ad4078911b017e447e053911d981603ea88dc0bf026e0ff452bc6e30469047605f8137023a3f943718a5701f503c609b82d1056a0acc109821d043e446c0ad802f81e2043c0c1805f050600bc22d511b826e40d4469909d106d44660c189aca22f24341758912a22b002402f511389420f02888c2d10391443e007815f135600f21edc4f707b509ce13a8272a21b1a7c34e86310cfd37ee3098dfaa2170ed423e8f0487a3179c1e851098a2e2afa146c28d02c9441e1bc90ba8ebf131c27787610ebe146a860c5b11f6d1c9e00987268e93070c3a440d58852035284cc4d32181413e786904e9b1711bc6c55077828e4262701c3511c0537ce2698df28c4b11ec83b401f8cba007a1bfc45f06fd072e05981ca87530ea43124e6f884639ba3a4c0590e9135a62118d688eab108c3aa4d3988f634e23acc0ad0eb1415e1d290569de71af436189210ed23bca79ec6571e79441626580111f81440e24082fa9f97280c7e58f56a20330a46128585183d3d667ac8cd0901f0e941d3880ea1ff13448044c1b983643fc2c4858d183143fe5e68585179543f65d28bc303462fda87dcc29182e161c612485790ae21442f388549fe73004601858717f93cc623d8f309acb10cc7f946698cd207d4526441f8c1602cc3ab4369883e0da43a18d64a1f31dbc3628072a1ef10e41a34e47837e0a5c72350f59c6a3f52879c1c521e308fc1634e85847a3a12706c1c51c1943be063907889f302b427c4d8b882e362a840cbed21022f5a6b2c7631ac943b65fd8bbf04ce2f72093c0b1024d3e4e7c98c1ea1d70c642f3879d1c223b922b2c6770ac9116e230845b082536be29c84d10ab236bc80450e99fd61252519c4571465439e1498900a1cb0a5448145538abe154a871c6110d3d3f9609b8c0a956711f425447dd955e2acc1338ab68e67175c3ee860286d70bf4175834f06361ccc1b54e6d816609047e98e6d1fc9438611e9002a1bf04dc5a943eb87d603620ecc5f103b143762508cb2861f02cc3058eb9061e3b4286dc04f2165385e21a8e16a1b310bc6d8509f8176427a7ffd08500c5390e7ff90aa9a87109c721479f80ae0e5c17e80b10f3e3a12097c0b100aa) (ReplayFast.packedGroup 6 0x33c0f18ab90012010200ec0cb0c32053c34b401b8322006c50c87d705a6355200dc01b05a6071c443801d1aaa1f4200ec1c705a6006c15c82cb17c2091438388870e121ba460089cf17da00741c685911fe62ffc2be837709f61e4c6e7852f0d0e10e43168c051d9a198c05f87d4803b221c5fe8085003a300a042c7d70b0a2ffc0428b71067a10f43169074810b02fc07f8d8d0a6500768528b39003a2e9c2058ab921fe06345ca401d8de606b400e816d176e13b4551401b85a6080c50c8c01010a1f5c0a182cb05a6080c50c8be1038e006c601853714222e9c1038bd703c63fc4004808912b9006e1658be117da080c03381c7029a28745d3801b01ba0634810911503762ce206ec9cf03d607bc7f880dd01d62e5460284bb0bbe104c26881610cc60cac3788bff0f0a1d8200dc0f5157207ac0f78ff100362e5460284bb097e443c331830d1b5e14bc2c28bfe943b25e40b980f5097e3fc20a6c20317ae081c5d389ed1baa2ffc4c385851125050e16987d7203a060c7e840858596080c50c81c70fae0b4c0608be10406361459080bb08ae11a40a180850a6a2e9c1038bd703c6176c33f814c94331f5c4b08d8513d5282e1d7859e8bc709ec14081d5022625820a7c5e3119e053c2198e8111aa230c50585e7074e1d2445c83b11ec5178e4678a87163a23540a783b10e9222e20a7c0470a66178a0a6c2d3029a1a5a042c14f05a6021250ad021024600246c74a11897e378a507c10f133319544cc4a0b919e155446a4987a102420c4c38265176104ae02a8107025638d481e49eb9132277614e888685b3064480842cb85960b6412589dd12c2301a4eec2d90596092c60390d3175a06ac38bc183177d178e458803b221102f605e871684bb07742f1414d829a02ec12e8eda91af02ec0a380f6908b1d8c3cc4839a1f228ba0e5cd6101623bf206ace6b0396023406a47899efa1e2414e82a310891e2646b88388587041c14a8789058526ce2418d7e935f042c77a8f2f202d2296452806d00de2a72452cab100d62cc243ecb1d05b61e9a39cc87d0f921ce43e9487d935e21f412088a4935f08f439c88828bdb17b42f141df83be178a217c42f0825087610e84129347137c29648059ee6201420b841d1021261e8418bd484d3342c66c8269190d1bfe08386fe92c73624333495d81f2418c07a414f829e403a28cc02d1f8912b6100867719d90d9e1e483c712b90b5e4db8a99079e2a22102c3c7140505a61128e3282cb1284350415f89aa05920aec4a10d3500060b48a1502ba282c00089dd095a057c1608a1103e60d9c516415f895a1974102800113ba28540ae8a0b08be0f241e383cb0802064c5128663145a28c40b381f303da180c16b86311446164c451868f0016009c0168ee102be30dc1dc44ad840a28540ae8a0b000227742308451134612b450882c102ce229c33f867d03da0b5c28c8a231182057c4b189b3113523061e586a5804e002a28ccdcf0a0227ca256c9af000227740f28a0f03e628b400084ad13b9081600089dd032626bc00089dd040a07b451685190d4a23044f58a1d079e11841e3840508a20fdc33f880b01f640ac0a68fc110da01544c349eb800227744e0c3c70d012306508815d141600044ee83c7019e258c7e08987118228746db833100da287a460ca2d08c20f1c22883cf134619fc46049a38002064c4ee46a5945a00044ee8a1506cf198c0c98a24840b28544d782b90a3228445078367040a098c3528dbe8a3300044ee81e503e6283c5168a15000227740c98a250cc612b61e390990d0228721b3c9c10a32286216bca11141e100c20289eb046a0826103887c82bf0f1c20083f70d020d1a0aec001031a2772000c209138200440ae8a2309960d9c0008a1101da12b416b8047061a268c4f584f502be1bc43ae911f0a35268e1b38001142216de0768f82895b0004508836701da12b44c38a0b03423e0c4f5451d89960efe27a851a82bb0d9c0008a11077e287c19e815d008d0efe1df8a0b095a01b44c344ad86ce0004508815d04510efe1b383c71ffa28740c8835714490e66186804686cf0e641df8a0b095a0d9c50f846108be0f241e381c90b6e16ac512854f06ae149c6ae8a1c895b0efc4d18a0a86cf0efc505800114220d9c1cc83bf1416170c0e4439992c6288c4d98a2312c6003c0af86f10eba132c1df8a0b073200045088dd9143e12b451484ef0a3614742c1861914620b6434f4dd992c6003c0af86f10eba132c1df8a0b00d6261c0c88a250b22413428d89eb09da3762256c963001e057c37786bb077e282c1cc80011422118c20285b1095a261c00c803d1382032c16b815b1bda0512256c3bf141616c41cc8fb6877f258c6ef8963077e01a44c343bf92c6382c4d98a23095a16a41868399077d12b64b18e0b136601a425689869c17258c03489870732382c51184ad1def16a47db44ad944628a40d184ac9c17003c0af8069130e1bc43ae84cb131a28a488389eb09ea070c28d43998732258c5058e0b1bbd12b670989ea8733258c0008a11073212b40e44e0b9c1628c2256c45107ee0b5c16c84a68733003c2c184ad144a134477b8a2302be1bc43ae8a310b5e17145148a1f09de0e6277bc45107ee17042e184a28adf13ec2b74e0b894227024d9c3c71ded268e0008367142112b622883f70b76))) (q (q (ReplayFast.packedGroup 6 0x2ec465881bf17f6070c0ab88a2976307240ab801a9507321c658847d1c5628340cd8b5d00ca3c841da8b0d142301bc68f49eb85362842349c30d07710b562658692825304a454182d4939f2c340e3889b91361f22212c5f905f50b56094842519620b5471881bf11411096094842513d6439c4e749eb85aa38c448c49cf9a1604dc5fd44258252273c84f8b5d1762109468f85b11a5a06d44f54bb196ba016449d8b5d1e1e0ecc7df8d1f190e01ac0d68b0d1f0631aa5c6d0711a49273e09489cf1507052c5fd454b8a9605fa4e7ca8302510b564e782d49507273c48c8cf1039232c216ac2af05aa342a4f5c183190d273e0a48bfa85ab240414e88f0825304a416a8bb108fa28347158047161a273c0238b0d16421fea476c0890f71209655d825f19d120460038952897f001c47642d5825212fc6fa816d1a160adc1298bfb02a60b5225fcbb710e62fec84e8952884b011c0358b0c85ab011c58687cf007622b2094c425097e0b54408812913d62a0c84382b1104a342a541c85913d7421c4f54129897e0b5441b886b000e2a0c4ab80b1038a241408381289507001c40f486b800e2472379c6f310d5246e00387f085ab2edc16a474f8e9e21ba16acbfb02da231416a44bf941a12fc5d84907971a21ba212ca8317f6072465889071a562f54212891a920f241c5ea891b90ea439448d49078566342c2aa8907123d2f561598d0a95072a0c5dbc15717f52a0e5d88bd517f62edc658894f084b29fc541811f022e37243fc84d908d634942c685971a5a109468f4bd59a5625542aa894e8f2b3efc3ca4bb7837a2eda408c15b17f51ef63de800710212ec61598bb0971b2e3443b4bbd8a96196a5d3c03b084e1cdc7358ba6976f05b416a48c5838623124bbc97705c52ec60b68d0a913700ec44d4b6b9b362daa5d3cf111a852e7e0e3869105c12e5602c8a1894b7071c52d4b8d90f221d4136885e971714c42e549ab801e00f44d58aa296db08fc24a47478e8e1b825b5cf9705012c8601d87d68ebf16143af442588be109255dc2b90e712a8e0078ee284bb195c12e436789b60d9a22cc3b31c050dfe22c837e861f10a41874a9d879a3be2543c30d157528c61868b8a884b114c7d8441f8852107a18ec1c506390e3e1c78424944b18545124a2d9bfa0d22372c6570dc928a63f782950f85241e1498906944b10343098f188e8f1d1c50c4a2383b638da50fc957075a24b2135ca191d6642e205ac0b504d528760ea8ec894330d3c50c4129852a04a250cc38f1e0d284614b884293d70ac47be8d0a939f00ec458485b8e863a723b6c611049e19121eec3c707ba37221b5c419071e0daa095c1d51c7e08bc3b6812b02fa142c261416f82fa130c005861502dd04762fe811c8f57183c3068552846f1c2411b47878e1208d23a7c2eb105117b632a860d03ba17b2384c4130a16423a383c11500151bce175885a8dab2dac5f783cf17f11b3e5a78e5b18e11a4e4f781608417334c62c820b19c10db602c836c872f08f436a8f9e80ef00ec1cb80768cf7172c25085c88c933ac403945eb8bca3bb22f1c3030b0109fe232846704fd0b7622984650cf50b5616a8cb105a2342a16ac2d505b9125621084948a6b3dbc1d1452f875e3d6a162c29305890b7616e8ca28a5b1a9c37c907c8983092c34385f71b02092c34386111c9a3c242fb8a850c8208dc21c8a3f1cf112fe0a98bfa892b0e8c7168e40891311f40a584a8865715b449f42cb88463af2154c45705050a9e2eb8616848f12ec867424587f60ff42864233990a06a45a442078caa0a0a0f1c1db1bc106ee12c8f22836f11cc74a416d8f0e21ca0a7c1a1189d05362108494828719242f541419f4614c2095c405080608ca075c4b70e9d037600d82de810b043c140401d854204aa00dc2cb00360b8c00e82a9054a021406e8837113203ac46588d51d120ebc87a40eb8cba006c15c8bfb0322309433c80eb173a06040f690ec81d713446ee40dd8596006c171801d055220dc00d8fe905960b8c00e82a5038e122446188991d12041c36e80dd11aa1eac6fa835511a503760ac8dab0fae053c4694085838e233a00ec01b010a3fa40e388cf110e230c06e801d106e01545a28065214a42fc17a8faf116103761d38c16811300ec41440858596006c171828f038e233c44388cb075e305c00e883700aa3bcc50d401d8596006c5f582e3038e0a9c00e8c29010a2eb429a8dd5168a06d45df40859852276403381bb035e2d145df813b030a06040bf9101097212f4260852f0a5a22043148326803b14dc8528bad168a081c0d68bdd0d9e2efa00dc1c7010a060c00d80cb05a60b2c15c808901d6080c06e8141003a06dc0d88bb3173e091c0c681911f061c245c68bbb155e1ba487f4141809e06dc0d88b9f177a141c1bb8ec30bc63f1c85140dd919e06f407f80dd0d1a232a06ec1bd01ba233a07fc3af1fd6358a075c8cf05a606f44b089eb0282178c027865501bb007446988d50d26232c1d78471216502260c1808505a6037413d81d5011206cc0dc8b9e81bb02148518e3113d502268698960810b0b4c15c808504c22fb40c68191172a30042688de902c1021616982cb0036071c0c88c01031a060c5ca84d102c21bb438a870b05a62f845f680cb05723774143865d0cc6261c00e8c0503de176c1238b6d0406) (ReplayFast.packedGroup 6 0xb340018151000637d42488837000e234a107ccd3103d00e62199024800700e4001825902d5072e438800712a105ae408882e81b320dc2ab88d281333db43e14003800600e60a48d73081e10141ff84091421000e1258039000600f443c407fa0961d5201ec42308de360201cc00304ae2082001c2591b36000c238826104760ae4411888300aa3d742ab86af02561d947f781cb001a00e4708887f089604140818f2508e9000e6cd842304c208ec6d582db00061ab441940038166108c24282b90c160fbc7ae87630ece1c0439e8e6b1ae23f4c06c800d007a0a1c32f87130e1e1bf436589d70132083c1e2800300fe05ac20f830f090e0bfa6d5c8d31fde108c1f786ad1059366e12b87d6834f16b44c09007034d36364ab852f11e9117622e82de8d7314bc40d445d851e1b6a0becab7158a198c560412b884602c435c8d5e814b38fc0be81d50dca04ac0fc81fb014a18046e1412b88ba059c3d0812a9b13207c37f88f49843308424b4d819f16125a6bec62d1d951ff634587fc998316146604d658c1e3b520fec25f03f9355625c81671a8b157c5154d2d8bca0234100408f898e023a0ddc687037528567d58a149463032c5184d0f8386282a685c5070b9d34262388ea31f8519067a28d5d0c811cd66ae82f30ba1106620c8734974f2dcc8648c2a8d832e9c360803b1a8933c6213803b07423b4a670c611017e095411a436f838615b41b74cd980762b823d9c0430046282236bc4290486025487587b307e61b5a598c0551661334e00387c2994710dc0aa8f3a9237246c48e40d7875a145c01d80d71cfd321e305831898d7095474b4c69818e3f8c09e421d843e087262fc4731e3d1cd6239873498b32ac45e383151795246e00388588cd7246c3dd447588ea19aa601c47d02963bbc2524bff853635f25fccbf90711242e1d0890a97f30e1c1fd8453094922be45787d296432c844584be1861a14c2581cb0317c10d966c7811b1f910886110836497c3345c58283151a1900a60238041087200a41a04b858216386a540c3751e55289e2418a268d9f101407d403389be00cc4f6423384661b3a4b2c12915022b72019c50112ca00cc5c24bd788223d3a540ca81194d147628e8bc297ab43fc7de904c976f0c341e04bb19a1200bc5fa47a9804a1ea20a7c14f21a9178e21c90a71c2a178a5c2c0311bed2dd66dd8a6096bb0c140314b5b98c231fc0d78d1a960f28447074b03960e343c18b8b02960f0c441898b06915b0e841d288ac93df132c4f78aa296af3924031442f878e10ba5a7c1171b2a273a5a4c7a301d61602550c05511d92a060358b4e94fb03bc06f84128f27137c3c94a2f87c21a02508c48f2081282677a8da0828b3bd40a249cf86a603320a7c14f1692065c5a3414f8336053a4dac4fb09be14c2094c129160a01b4550451d8a3a2cda223c11b088d209e3d082348d77018435d8dda904b31a462f83cf16e91d5e20e847300761cd2377ca0d1aca011a373c045008e10f484b46bb80560182351c06f17e1170e53d8a6d079e26d228ec069156d08ce119819d03362d6a1ddc30d077513de6848fe517e913ce27784f718c513c60768bf4895f0c3417b43b99f7a2632094c06f00d22d5a066c11f022e11aa049c30d008901f61978db8807b04a401e8191077232c4248818b190e067469685a51f6e024a01ec129007a01f40c680cd18850d961118412819b34ac24883b90306321c26880cd1a4a0d9418683311a2a2edc3b88d2d0de21d7404743658306321c80c804516ba009c5d840cd8b86435a03ec12900fa0ee46588187190e1474049c19b16b901f66958cb1188600f4094836507720c342688a7d15020e34198833d1a2a349400a877105de164c37686f1082e28bc36687850eba1d8c3b3851b0a3e1cf425784f109e615643ab8a090632033403e809286cb0d941dcc3a51a3d0d9624883c1077232c435185c90aea0d945ae8cb10342260c63546a38b5234b40d1902318d500f601e818d007a32c45868a1119622c344e7851d9962061c643819718d6441c0ce8d2c86cb3f6c1e0403d961a34ac0948c4309a200f465890ff0de21d741b2830d00d22d743518d250b26263428e8d2d18d6441c50846a3942201a45ae84911dee1a8a1b2cb0d025200f424883650d7632c41e083b91fb2273a35dc12919620d9424883c10b521a8e69681a318d601a44124365942232c201ecd2b18861344586849114fe0e9468f90ff007a1b9c37880530eb61d746928183190e0d941868321011e34b42d890c1077a2d740d68c6b0a0e2fec08f81170eea15e21b2c53b1a3e12441e083b90b0616c41b28d2d09de15c2047c585104d00f668a8d1f09222c3426887710de21d745ea83c1061a0bbc37786bb0dce003c68f8183190e28bc3b786c509220f0418681bd00ea0064351803d011e2e125eac5830b8616c46928d2d062a209a5dbd0c108162d745d8c1ad18d52a0e3738770904b384c5ae4129919604a45d88825176e062c5fd814b15052ede09488cb176220946958cb117f6283423e8e2b008e2c340a5811b088e0bd468a83571a3e0ed403289cf80d22d72412c191030606346958c87038e283423e8e2b008e2c341308c4321fe1b9c6da907d00922d745db8da31f32273c0328e1d10492ede0a5802f0dc6342c0d58c6a970b2e1408d8bfa9763)) (q (ReplayFast.packedGroup 6 0x3413e8df512b6000c006823101e211f413e82d302ae042c091808d0c1609040db82a3125e035c4ac42a382ae11f40858123000608c42198fa1094a0e6c4ac808303860cac15142d382ae0b4c093882085a711f47d08101104109f6006815708fa03c40858123000608c46fa827d01960ea41e287b3208e0bd40db892d12ae252c01d808303860bac1698ade878b0ea423e8003046237d40ab8fa104190ea60ab847d0216048c04680030462182c1208f330752411c49380d7128d0ea60ab847d0216048c3058241000608c47d0808d1e660ea482389468753411c3a4893485470b4c64f427d801a03c400182311bea055c13e82a3024e207a151c47d1f4204043ff8749102d09f6006815708fa03c40858123000608c415181270ff6206c13e826d14123f8c051880c8547055c23e800304623e84080827d90361d244014127a13e406465141019ffe427a078c0f1001a37d44ad80f1001a1244003887881e30034080827d024e000c1188df5125a255c43b8a1f007603c477f427d801a000c118847d1bea055c7d08127041b24f43a48956824f0404120800d092209f4106815708fa000c091810d024d09f60808241001a11f40ab84911f5608360468fa7015a001c43741b782ae12120bbc27d1a8504060068df5092204041074127a04206340934101814e000c0068157020210dc7a641018006055c84280a71b1e38ba006c00d110d022662d89791601003600688ca807b423440a400d91aa00f404484230292000c0068a5b07c2399c3b787690d8a1e2c00d88cf074a070c2aa87b71792343c5e6850f03a6280c839803702ee41fc1d44089801a00f484487d6807b20dc080803d0111040623880890c12357a06ec1b71a5a1e3a044c00d024a42341f08089001a11c400180dd14b6054c3eb40dda11a1ae206ac00301b9022640591230f81003606a9047001a254c23a800d12b6207c47a8423097e399a006c0d5208e0034478800d10e6022400182a28113003423a8814801b0034421800d078a11d43f3400d81aa12041e68419001a02247ef885d085a3b147ee40898842120473387671cd63b14768842d0111003605982410c16000c2ab8beb0d2e071c16f828f0da237146b48ed10f4a1c14046800d1d7235c410681230992040436d85e88833108423a8486878b108406a84810006155c0568fef0246285420c8101031a117206ac0d511950b3e0038872825b26e4167812c85470a8c1e28efe81ab035446944bf8ec60fbe4908eff10ed035644383ef097e11bc0a48475100a000c24b81510ece0a3c06a44bf88ea1f5a173c0030d2e0b9a1f7c4bf0a6a155c42183ef106914d625f8475100a000c29a84850d2e071c16f88f7051e399c3b1892120ce210a29ac00302a20a3c06a86df0ece3d7424b8d6d088a3b1c43644bf88ea1f9c23a8805090f208423884970ec62484243415180060542243ceff0f85121600182e780360b9a1f7c3ef105911d60a9801b02a6000c5278e8308ea0adc053909f0176008c4ae447582a6000c74180a71e8e40ac0338d85022a002c84b841502d6221c3568836883f15544b183a28833210478088da88131e540bf43c581aa1b7a043c201010e07ea1d4c3af1f110d2e1d4830906950ea61c5846702890bfe21c8d64859f0154424429f9afa42d20a8c97705bd049e15b82de8007049c00181490906042c0a8868b0ac23c9c33c42599926099c63a415182a2000a125c1c3119d000e093848304963ecc3458653038e000c2b082db0cf1095e237872c8497096441b8257024e092c0ab8e810d1a10cc3778b21158d092e00188991022234c21088cf0a6a092c443412784b223540938e31059e095c823888711a6052414f88cb118611f483d8ff711722c8420c88b0853f1f5c1f788c2824f096446a82cf000608ec12b824b053e12440ab847d20f61a540938836853f20dc46588991b120bfc14f8886824f11dc1d4864f020e001c3e9812711690ea63e3888d0f3e222a17fc1071eba1b6c3b18f750f89075e2f381d6859f096417f81518292006c46783a9051e0b3c0e1815087530524060cd6b018a030400542ff84960bfa187c00710e10bfe46982ff061e0d561cf8822861f0bfc411800305fe23cc18788ef11b60ebc00e430f8006095c17f87c510f612fc08382a10db50bfe17f830f10fa0e341aa839f15223e0417485e510f235c43ce8e110e62084443a435584ae1244107430f82d60c3c17f8355047620c405683a90ece358a1d4c4810e7a0ea46b88cd710510d560018429090208ec46783a50d62126c3b1876712423b1479b842d11150c3e12b87b905fe095c056800304761ef4407860b061e11c467986230bca1f446d987ca861f108440c85350fd90bfe469830f10460bfc003430f85fe0c3c003883510ea11dc416864f0c1608ec2f383190f3a38442aa8666861f182c001823b000e212c4268847074e2da217fc25700060bfc7578491100a125c3b18921112a220c79b883285ff095c001823b0922201417f887b10462214083864f1cce1d9443f848506a90bfe30582ff061e20d4083829f0a6a3b7c4a2430f861e0f1443483ef0f7d0f1641684710c16179c1d7872c861f1bfc1878535100d0c3e238860b0922179c407872c85ff225c73387670e7a0c6444742db83e628aa166cc8b19b905467e78cb48007) (ReplayFast.packedGroup 6 0x9e411c8abb04be25846bb420f89360ed41c283891f7e15d425984c908a60ed47828ee70922121c10784a51f7e117c29a8ce5106d14d61da8ee7091608ec55d81d50f421e1c309811b0af513267c08cdf0be63e5a263c1bf166112ce1da83890966168c2d7849f085610cc17a81bf09832f245e68357178d12ce1da8385090e114c78284370922083c1da8487070a114c7828183085610cc39a84b319ca06fc3a78cba8967090c25984bf837e3d42259c6f3037e32ea24dc3b50d1205ec798857e890f0ed46018253090b0174809447b8e5637ca23aca9f00da2b6a22ec09104bd07360e6818917150e6e0ea825e839f23b400388ae839b13941cd417b87120e1c1fd8f84800b36d436c81cd039e0014259817a888300b4005443592d2259c235441f948e2924235441987fa3e721fac3f70d9d0a4627d829087ab075412681f886e70dcc2a343d189b605021e2c3c50b1e16546ab43c59a9616246a643bf8bc2196a1d4c3a5072a24c204cc3a501310e8e2118d92827b195404240d5898e0efa061cef50279007651180c3055d006e06a801b0b2600721cfce69085d0e6e26f85ca86bb07dc0f68e3686ab043c73d42e7890617dc6bf42e39cb20f8434f42e18c1a183c16fcec31aea19fa16ec1930cfd0b661a684651d6e0d7a169c4e109850b4614b90f0858b39a432242c384a61e2215bc1d503f50a961e78d288547048422042918a92130a144c867000e250204dc011013509f61d38395074a24da136c6330d35094e23e814b1f71094633c8a3f08f610d4321424180061a6a118c3111625083614282c4838f11bc24c41bb830e09ea0dbc84f053623e20b6c29121e505663b58e6682af01a40378a0482a71a046cb820082a3120c1ae8d7e82930e74769412d882e11b420f412788e20a14161401b837a006c00e40d9864a0cd420940d581aa32f46628587198d035606a85910b16332a06accc1197d007651b858f0b2a353a00dc58d0b2e3522006cd6112a5000e00680d90d0e006c00181270906007416885f709822a140c780d4803b006c0a4815301b237d4006868700060b84096861100ce17dc3418a850376393416e906f1bca0fdc1fd84390dce0e0c00e8b2300ca2a845b2412d8036052415b8127801a3de406cc01b02ae0362078c22503f50366078816b01b2006a080c28913460802078c149003503567398880803700340788003001a040406a801b12a5035600680030ffa233c006800301aa006e00d83d481ab003406a8101024e000c3fe88731c62070c00d88f1102a02641208c9b135e0ef2093cfbb02b221ca080c101001a000c3fe88cf03860ebc504846f21b5040641b80d5801a0354078c6870909035600680f102020354241890501ae254c0ac868d1f2a207c518892c81af049c74440d5800e108400680f10202000c09287fd119e0e8c09687631242035c0588f7101a904b621083a30ede1b141d78f77006e3a0a080c003054a043c4cc8e7c81e30494006800301e20f5434682e305b20ada078c10101e2254a093c921108904060788003001a1ff42378d8c81e30e7c4088421000600343fe80f111e60ebc24d876f0d8a000c3fe8a1b11e503c600680030ffa233c40883af0c1240f200ec3a501e10036080800d1c6221e4080801d1bea1244003895a8203000c00e8231001a055c7188df5020211f443a874910ca3e842a08906820300740ab801b020200740ab800d000608c423e8df51cfa0b7c147839f120a255c10681071f4204bc4964101803a003474f8df5092238c4107401d803a0034718883681330e9c4a7401d813200744aa40f1874e0e84494403d8902046c673401d801a007404c803d000603c4129869107c2032c49589430076015432082eb16c23c8458c40f1803a03c40068611007a02c404c8e31000611dc4a7816d1202070c096864f020e0e9c2aa86dd0dc204bc708878b1256199c2cf84390bd500f604c803d003b026400e88c68133040404c812701e2108c7cd4127803a02644ad4101803a0264006895b01e22084128894d082e3e6a04cc127013203c42388d5f0ec62484001810108e2357c3b1892120aa0e942388d5f0ede1b1450d8902824f026407883e1211a20343f784171e0104065cf828f20cd03c60068091054a388c064800a813311c400e809901e2003400182a520da046c0a840f19abe1d8c49090551209026600e800d0132071c078881f02a6029c3f484151cce3eb43b14099801a38c434b8099090903c60068e31000639f404cc1530131034e2ab8878803b003400e8e31059d007600e8619001a38c406c401d801a38c400180f1003a0c3c21088cf038e39f47cd8878803b003430c8e3102d6040400680030c3238c40a8828f054a007475380d2803b00744378f0b10bd00762108e670eca14841d2801d11f60f4447f4101801a1864718816b001a38c430c8151054a0a3c08080d3906e108473387631242419c0694101a0c20032078c5830c320b9a06bc0d30f8500360068df501ae23d4001800d0462055c23e80d701e2042c0918101024e02344799047036e23841fa8de711d106de471826d11d5049e001800d0462055c23e80d711e63e8447b874911c904066fa81010ef61f8a080c8f30202049c3ed90470fca09b43ef410188fa055c7d081010fcd03c600680d71bea23d4006835501af))))) (q (q (q (ReplayFast.packedGroup 6 0xb040b282091401059620083f713da25e41a340e588020fdc1a3802701ca2722040c16707ea05940f98405010236440b381ed08c611840c3818d00020a0c51c8a351b52099c3e3408183260204269c187000102060b2816707ea07b41e5818d1f8226c45208a351496262c040801304ce012483e86f90d4e005c00543f5831a28ea0b3c16503e607b4231846102ce061c00082831f82134c1fa44c984ce1322269cfc11182134c0cb89f089a7000c2008403080a0fdc133819b13221326160888887eb066c4ca4167830e059a16bc0030f91059e0b283f708020d0c1a3816703e606f427481930cbe0fd46e78a7e82cf0004001846108c605940f6828303e610146c883f708020d0c1a384e90796100c0c9865f02ce110441382d709a60b0426487c9019e26da269c00309a62962264c2c10e72228c2fb85550d190b5e0cb895e82cf05941fb8401068e0d0c27481930cbe132428089a30c6225f403489a882cb06340b2818714a229ec0c98167000626ec200840507ee0b5c1a3834312f6197c34581e51b2229a406782c10f911a2e0008a7b0006118c230828314be134e1338889038a224a16bc18d02ca061c0008a511f82066c4d34165830e000418682d71482000c4d88df30e521e0c2698a3b08c6118422881930cfe292c331853b06ae1c9c2ac8a450c32160c52a816502450b5e0c3800108c2100422883f705ae29b4001819302ce19fc54486630336266c7e0868b06851a360e288a68d1710041fb8fc10d1a0d1a16bc2d70b8610041fb868b068629bc7e0806d13291a2e0c38001078e10041fb80030326059c343819b0cbe26547e0834685af061c000846108a2000c0c981670d1619fc16b83cf0cc61a447e0819b12fd1a4620083f7068e0d0c346c65f119a229a345c45f078e0f2c0018193030e059c3458fc10d0e3c3c346833d0d4a000420084030d2214344f946918b5a066c4d4468d88c2117c1e483c7080211441fb83410a4e153c2d384a307522a3a345c003078e10041fb83470686197c343c89f038a22f232fc5a90a4627ca1fac3f514e628ec5ba8a770b12206a329cc3b189a186c6244649874a23222bcc385070e0c1c2d785788c8707646e146418f520102264c40508020f2c2644625867a2dc431686e68c47020c129460f95ae01ac5a542bb857632ca306c423219a18722f5cf2b1f9a06522f4c23d1d1d176e7ae8e2d05a1034606882c685c73c6c17142518d0a094224dc5e1093516362ed84c28b170e84360454d823e2d3a243c7471309121608789ac85b7059c73d42b98f460b6a158c2b902aa0ac40538e2f08c61e2421b847d09162fb46008f411c4e03dc3d48733180a106e33188d4882b3cac0e842a988aa0aa2022c463170a02fc07b80f9008a087c84b438f8be6130a172c2e508fa052c6d18ff7125a0e3c1728547000612147fb892704a602342f38f1d083614843a8879d0f6233dc77288fb2126238a1c7c2e504d61a247fb892e85cb094c053838f0a8e09ac3448003090a11f40a58da31fee1ecc172881d0a9a2522172c2530d120b940a58a0885cb013c04683a105ca20821c7c003090a094c0a5858d090e10540508a09009e02347f183a1071e0b9440144878b1a3fdc129814b014e1ecc2438253014e023423e814b1b462824027858a8b1b052c08587eb11851056053825285cb00ec121864884d7052c7f4826b08fa3fdc80787b305ca2b1a135c26b000612142c6814b08fa129c1ff8da1009e12a41c68253011a105478e87530d8633e220ac47d0296403c7fb87fb1fee11f40a58f99124611cc25383ff1b42013c20a8253011a090c49785610cf217947d286d30e9a0fc442d458d82963fdc7f482f51f5d09ae129814b08fa129c1ff8da1009e3fdc80787b31f323fa40468da304d6162c7fb847d0296368c496458b87a61d343a18a190ffe153601d8a8684d72024492826b1265121623e814b1b46121448e454180762c5a242c2530a82052c2a68911090a28222a6c54d1fee0e3c487454d8296042c3f589148a8f042c0a587ea8a8315040a5891f0d123fa448a45419fee243c48f814b0d123ad431287f50eae244229ac26504ce3242264c035001512ce2808d0a893709e45de443593ce279433189e088332c345948663164d0f461d0890e841f0e8448441cf874224320e6c8a517922cec0348abc834f069c24383b508fa442c0e6845f08ca15341bf837d1f7e34e402f8c0b0056060c0c585cd0b96083c1e8849f1f56091c2e586f51dce12440e7817d11a90f461da848b034e11f40e6845f06fa121c7df805f00560dfc0c1818b0b96061c88584a5160e3e8c08d85d51f2e3f9c26d81d503fd083e23e83b508663e848128ecd0a4e046c2eb8e5e839b060c0e6848b076a069c23e910b1dce121c15c818b18161b8c80f857f1e62043c139846b04f2083c3d38da71f32128c7ec811b083243440fe420fa2160ed42d39043041e0dee215803d1639083e24890431dce073c17a81bf15c222c4571831115bd07361da81a708fa442c773848709220fdc200846108c6128c1c18c0b0b5e169c82181bf039e10d20d3c1830316083c0d3847d06020ed41fd84a30b4e3b9c88583070802103c15c848b07a2073473a845d010d069e1da83fb08fa128c8858ee70802103420784870572122c2e5837b034e15fc087827308d6) (q (ReplayFast.packedGroup 6 0x1e9c17988b1200208c4272835500060acc0aa82dc8463122c08d80cd0a96154a01ec0030086410c7ab85a311620ed401e838308ca119c172857103bf428c159823082631e845128412807b064c01e83b507f60c24183855303be115c09884a483bf0df420083fb076a122c23e846b094a046c2a5403d876a010c82185a307120e1c5fc8309060e1194233840d081e0fec0c9855f0ab61a3c2a9803d0236002c25681df03ea022e2c6808a8087000c1da86cb0b46151c02280428a8f1b2c2d1855f0f5a34042a38c0a8d97157c365404380863c8418483888d97000c0c5855b032201141da85cf0aea1e9c6808f2104d6130c36581dd08611b2e00182b302aa0ed465a8b5f00da34da1e2c48107891b060be85b915791ae600182b512c208c235ac345116102f605380bd1b1d13e600180910246002c0ad824d01790bde78685ff05ee13e2359c5cb0cee173a358c45308ca19f2263c4a1098d044e08982ab1c751abe86e8bc48d5b3ca44584501971a16e45814247a05e091c28086a789be130a168c1bf05a103fe07f86a5809e13c22f4c5e91de11a6e14d90668d2f358c3b7872321c10e8e14a83a2855f000c15742518bee094234ac19117a51a3612186b48103029c04045db837e176a2f0c465080902de05b876e816702cc74244f78b6616d427b425f8006097a2a5c5e10bb207fa286c10f11f913de68a8b0d0626347a278c10b028910c60878d9c86db13ac863434f8006073c48585e7041d0ab6001891e854b096c806427380060ab20e4c34f06d900c61858413006214320dcc4cb1bfd058e4cf8286826710c485e409d9882346c6918bd51615025e04e902c80f706e45ac8097195601ec0c3819b190501ee03d8d27012e32ac0dc8b5902660dcc61f8bf500d22c240b18d2b0b5a000c5398a7507820c34198811b019a34445c1869d05de19c415241b980f6349c0b181331a5616b47db416389e204ce04b8cab1a3201b45ac806f16122fd47f28097195634640368b5900de2c24011805f1dba08a204bc00300f6349c0e485af1a5501ee0998d1900f60634655809700da2d6204bc07b031a04cc68c856702c62c2404b85cb04523b9c04c416380f60634655869502671a340998c83033a32aa099c18700f701ec1398c6480f72fd40b181b9032a01ec5398a75005a1b8c85d813306ea03342a5827906c909ce0dc81a3195504e609c8273081113c61c6903883731a3403dc1630d2e2c2403d84f1045101ee03d86971612058c04bce1318ca06e427b407b987e1a6c5c1801102c61a5c58480231a32159c6908d6f099613bc77186ed0de20804366875d0a360c341888d1109ce0be4021800b079a032c03d80968d371a5c58481630046002c0b1809f04511a5e0b18c3f0d2a32ac34b8e1318ca058c0dc8bb08d2f34642b38d211ade132c397469580de34620b1cb590d2a32ac0b180691611058e34a8cab16b2058c0368d1882c71a546558163034631920b1c695195630fc0b190231a420c3419884cb131a34443bc801520911a565ac8183036a320a348c00303911a360018da51a551a2e6dc86810a8a1aca2b8c18b135906ce0dc81b30ae214e4628465f91d208f448946518a061d0230fc61f1aa635442c48cc88c3f417c66685850b26333a2b7d011030a04f22a2c3fd1e95113e79580cc878b39947a042c389b61512118c23105862c4216ec2311ba20b0e69783151a6908c61188b0f062e34c2118c31304610ae6873891885633f8c5044239878a33346678587198506de3d0823882ab06dc149844e808b029c022815508fa048c74f8b84808b0ae476e856f0922246c21b804502aa0ac475d8e19119d0ac65068da51dcd011602280a702aa10dc63d4045856215bc7218155086e11f424580a7008a3882158c2b10573029c30f8e9f05850ac60aa856f2156390c4c98ee7141a16e416e82e50922187c74f82b9180a0ac443588568563283477385b905ca0ac22b7c1552115134e7f18f0e899307646ba4405890619fa1fac11f1b8e273a16ecee70b8a283211ac3a11161034e069895a8413046c5ce41a9987a17146214177874a01e436187690f31059e1d288a082cb02c40bb898481cb28ac2a4853d0329020605f90b703aa33840138706800b0f1c340846308c202040fb81eb031a03940028167147628d4328818702ca00020b3c20901ca0014001808103d607dc0f8846308c20f1c20181670aaa228c0c38ed700020a0c4fe888914f6099c52f4167810207c40fb81eb01ca00140d48166841302040f881f703d6039400281670006229c0d4c2c10236272a0b3ca6114d2296433184d308c611840bc816584ce0a0c44b40e5810207dc230845105b900160c68003010207dc0f883c708060014000818914e62a645258a650582039476b89fc81cb063400280010312292c04081f114ca29cc16081f71532100c20281eb02ca08d400183c71efe2a5c4fe818d000a00040c48a4b010207c40f581650806101411a81f707ee191470981a9134100162018405010207c40f58165046a06340b3800514ca03942b7819d14cd059e0c98a4a800b02040f58165000a064c5394005840600140c98a5c800b0b0413380051b8105960c68003010207ac0f8846308c205940008283032629cc5258a65099229720b2c18d000602040f581f1031229cc5258a6514ba) (ReplayFast.packedGroup 6 0x2f0c7ab8a0306622fc40368b371c3e08a2223c5a70f2510de80c843b2036136421b89a51c4e3e8a21bd0190876406c14f80b906b1106683982b487fb0ed435a43d197e22fbc1888bf2876b13dc280439d88aa409a1c1c345160622c21c0cb1d0d010d562c18690869f38043b842db832a17ac339846a856f0c5445841519ada1d94398815084ff120c73186ab048d05461ce8d8b05d617940a8420f9e1a22c20efc75903fd073e7478ef0834f0c04458417ba15222c20aac433116102f605380bd09f104c626686631ace1562021c02d028900f610f862f04bd00e62198340800b00e4002803d026222c423e82e50086065460581548283076c0ff4131861a04c2021c1a70086442c0eb413182f600e2021c2e50922186421b4039800a00f41da84910086069c0a085730072011488582e50262075c1fe88b10a2a00ec1e88acb160a0584376871516460a1c2d7816384c228aa098c1312216011401c8043034e0ed424882e511620ff401d83d1163504c68858045007222c40a085730262010c0d38005007a0ed424885a70b5635742448a2b1e62058c1fe803b21a210620b1c8b1039e09fc22c8540807304c41da80388283442c23e80450262010c0d3803d076a0b9480f846502c605046d385c71642434420c82ac828300f423e83b500860b9480f846502c63efc233910b008a04c40d3800509220ff40a08f2d024622c40c1808d0076172c0ef8f2702fa0ab20efc50f21a20ab46eb82b708ee083c1a78457090a0d543104141807a0ed402182e5203e3efc1a8845f22160014245849f0306172c08d8141081e0c240ccc00b03b60d920a0c389160e13f40a084bb09b6185c0ff8219040105062ea84c282630ed424583c7163a11e421587a71e0a05041808e291c2a0bc42d385230f5a046c5838131054e431a0a0c3b506f5010e002803d076a06540218b1d0f4e1704821844680870ed402182f500730c0401c4043800a00f40ca80430b8216bc71488b1076a0b9480f81df08ca119c16e40439c5222c400283b51566046c16d804303fe0e840cc4043800a00f40ca8e29076a122416d8ab3022e40d423e88b10086197486881df05ba05040178e3f0d710b6e0228b2080870ed423e84a307f6122481a8e291162001401e81950086077c2d590d10d620e0a021c005007a06541da8ab3022e122481a847d008a3cc415682dd12b6050443c8821009e2ffa002c47d007a0ed42458005008606342e582e50ae60dfc1c0805f181600ac821868b1162077c08782da80870b940214003800612c20cfc003033d12ae001865e8573000c15c44a980061a1a022c0030089059e001816684db000c13641cf8006073a1e8c00307a112160018738841f000c107445d800611721cdc00307350076001801c85c7000c17141fd800607f222cc003222d115e001890a886f000c48d43fd800619aa1c7c0030f110576001815c870f000c871437d800641721aac0032065056e001815a860f000c46f42f38006227215ac0030d410ace001889e8503000c454427f80061fca135c0030d310976001869c848f000c34f424580060aca11ac00310a508c6001885083d7000c42c41e180061eea0eec0030569075e001891c8313000c48b416580062462021c003000a00f41da81650b9615d42b9804303120c042198f0f06821a0427584c30dca077415a827e831305ec00183b5008a2c8411a8dd082f7000c022804682cb010c1da81410302000c601848482c71a2433e414188ca19641c285791f19010e02181551b72001400183b502aa050445841559c5616bc6c14043800a00f41da85cb0aea15cc0218db9000622c41da8141808a300c02381de80870c0421983410d0213ac1c790ae800b0ed478280050086137c29889b509fe0e22021c043076a3c1400289b480870ed4782800509be00f42458187031a17341728c0b00be432c015845f08ca119c021849f0281010e00182e5008a0ed47828005048e129409183fd135a07c40f582b302aa2c84413873915e5001671585a7076a0c04782800508b2149c2198fa10712000c245811b160e184c2ef85d7008a07f201ec561000607840b183b5007a16cc2d0804302f604dc15a82b3051e42fc458804f0f4e143c0ea82310706114c232846709460a0c21b81a7031243440ff808d1642229c0b281d7113d059600187f102ca2152118c3b5007a16cc1fd903083c3000c0b183b5007a16cc2d0804302f604dc1598f0508a6115422b89ad007a16841da8383081a400426c85430bde07820b1c47d02c507862a1817f04ba3e5a0b1c3b5007a16cc2d090bf094610dc023818b000600f42d083b50b66128c1fd838308ca02141358437217e22c40b1803b03c228a43fa41e1876a00f42d985a1217e22c43d382f3030b34cc1898d3682c7000c13581551629010e25584a907f6295a01ec23108ca0ed401e826b0086410c3d382f31162077c0b1808504fe06142e7857503ba154a0b1c003076a010c82188b1007a1e9c179826b03be0984118846708ca011458182b5040609142e9828103c2069c0b1889b15d62bbc1888aec848b08c42328467076a010c82188b1007a1e9c179826b03be11f425182dd0aa606142ba84b304890b7600189ac83bf000c0ef428180060a0c14081e1056908c61da803d08fa128c1fd8f1707ee2acc13580432086))) (q (q (ReplayFast.packedGroup 6 0x9f65c78aab00d22caa124cac51f522f4202cc05900e908ce21d88b0830b061458a422b9f262b1a10dc61104d5074e27f84fb071105ce087828281e305cc10d80f0836743dc45841a9853620da0c0c46d1df505765528b61062a2d9a0a7ccb7062a32f2099c3e1056903661a388b081ab2adc0378bc2813b36e47868680800300042e285ad0b72036487e8583013a2b7456781a31615027606a8ca9013a318a06ac4a100f603546338c2d09e636bc4f7865d0c32057206ac11f00f613d40998aa313de1bc430c87850eba090406a865d20b60c3418a87611dd6344a099cc310346310206cc0010b5a17140c380d918aa319c0ce8c4e81b3036463881af195903660cb81a3190902760d18d22800302741c18965000236e43408f91085a41a45164001813a03642c180010b9600040ca854912ca15fc03d837f026625cc4ba8b05144e22b42f18240826704cc03783e314de318468b8c3d144e13d44f78619048104ce6548c55194e2f5461840d9870603641bd82f481b302742198349060a259400282e500c102762d785bb029e0c34099807b0b060604035809d18ce318c5d28b4709e6023c0c1802f0eee0e5462e875b0365027606c818d0139036606c8183035e320206ccbd501b106066308d1b1a2e023c0d7877918fe1ba40c090ff0351053e1c182f503a61e9c0a741d387060bd42d7818306f622b45ad414f915a347a099cacf161606bc0c18ad481b306340c1809d035e30ba05ec0bd156d022e29d8267011502f655787dd157e2b14560853b0117164c098403984823732014c433008d00060e981170236047c00085b3005200e404584d90b6606440c9818b1b9219dc34282db218e3afc2998e29063e360a045c5b303220f1c51d8a030952170c33b86311d9d00e60e980010b6600a426c811f0236045c0c8819300720f04029830d15a2022c25480bd0b8619dc1b340bd8b660f0413e83271dea026e713815a811728ec6188ca51b920bbc33b8cae807300042d9819100720264653403983a600042d9802909b2047c08d8117118a0e945378b811b9219dc1f290c71a3a12a41e78d0c805327ec1694001811600040c58a168003022c0e9811f005200e404d80bd07820cec194818b000208aa04dc0390052022c0e983b5017a026c21c8246817b02640c58c7e807300a40e9811f0236045c0c88253093e128401c83b512ca151482181330d7500e60228041008e0c14099803919fa0c0a014c1910b4602f4014818b046502f62dc81d303220ed41fe89650a8a3f2c10283fb06022d5a014c1d3032200a481190190316053a014c5b9005204cc08d8193017a03b406f81f901b20802099c401078e280c1a040d989c219dc08f81171b8e163417f8240817b00a42dc811b00820c140128561068233f410280d90252431a014c5b9026603bc50180290491022e0e980bd0116127c07780470872091c124c5610481022e05e8191011605e41249019029d092605e80370322022c0e9811f023609241c685b909420cc419489fb15a208ac51d89f5118a12a40d68838845708ac13ec25d0cee158c17082468493074c08f811b022e0924169827d060233f41a082050607431c33b8dc884fb06440c9824905a602f40bc81d3023e045c13e804500820c1401c8cfd040a0b6c6e4427d8322064c169817903a6047c08b827d14de0b6c12e42d38916123413e8a708493022c0c88249147a065c4fb4249817a074c08f811b022e064c12483410cde1034200830307ea19046e3854b01da0b4c10042498b4602f40c8817903a6046c1028a03064a1fdc33b822b0c4e0904119c2e5181608ca115ca7d0c8104a63138240817b074c1da80bd0456026c09483491c2a2d7204dc5b913f6026a115c0bd03a60ed4045811b093e10b450183830b72106425481970cee209205ec1d3076a064451e8a3b04560ed404d89650a8a38545ab409b823e046c08b85b909423cd41e88a028117074c08f811b022e06440458a3d147632a46e3809b076a092405e840f1ef60d2450184e30b7215943fb4249876a08ae24f8439085a280c1c185b9048d02f60e983b5023e045c6e383c300120c145168347082616e425084e31cd2091a04dc193032230c40e9811b16ee004451d8a3d0b6e009c64a8041019603bc06f8ee31f8a1bb410186cd0e16026c12483cd0c3212b2045c1d30116009c811804101de037c05e85b9065227ec0058365079608ac7e240bd8116009c02081d301be03bc08b80bd14e229bc00589891f8902f60e9808b004e010406f814701de16dc08f806d086e009c0209023017a0d0420684010e1102f610280bc886f406c4cb40bd808a009c05e8fc48117074c08f811b022e0ed421b838d00de04a41c1897312ea022a21bc1d3076a047c08d8117086e16e4125443782520e0c5388a6f011700b47e58a0309c6371c005840f0606022c3fb43d187ba19dc3fb43b591623d5c1da91130705074e0c88bc303a6147455b86a303162ed40cb8ba51cba06745fb41d383222f0c4e689cb03a616cc18f8b3700da18945f8431f8b6610dc11441d383a61154458804707a201146e941d388aa2fbc0c98b9317e6132c0c88bc3061a0bbc3b886f10eba26345fb853d0b46074c36a86772159074e2d189cd13960464090831f06e60a8c33981d304ba3e842bb431f97e20c7c04c44558322) (ReplayFast.packedGroup 6 0x2f545c74003800601b45e9400383222acc612800317f6022c0c68183173a2efc29d8093158e003c1ab809f181a30ac6cc8d970902048c08585fb012f0e940b5409381262d14605822900463b74053801c8127060c5df8093036a30a2049c40b035a2eb2001c08b032243ec61285910006307a045cc1701162f2404986908117024c0df80971dd2022c12e4097837e024c135808b82622e5c0458c0909ae00545f8865d0519024e09880971772024c5e48195182e168c1ac40938336305c04580bd13a2274c2d78c130286009c7c1817102ea024c11984550a15050e04b8bb9035e2ea2045c143012e04c4045819507ea305a045c1910115050e0a1808a856f0c143d4834882870adc0c88c11119e303c2c28c13182e0ddc0a182fb163a0c7c4fc825d06db069c20c414382622e5c2658bf10a2e064460884af05ea139c1e68c150cc6050c6f742b7812e160c5dc819118220adc1d5836d01250eae0c88c11181e04c45cb8c170b5e304c04787790dd2392a1b6c023004e2cec0d68ba8856f025c5dc853b02622e5c5f88abd001e027c60a8d971b320f6427383d7024612bc6c783050691066e2e08c168263063404540bd981e2af415b8c08813f1344331898f02bd025e0c1808b80da2f2203dc655048101ce2e888ce80db01b403983ab037e022a039c1bf02ca2c7454e82b280db06fc036807b01aa05940b38799172e30443b784d10d8a025c130809f00e6013c02a8a0903d5027e06a816717e237a4804409781aa059403687990ec624840b3807b032a226404b8b3b0afe006c6098e1303462ea204bc04f14123a240f5407b849601b42af807b1406440c1e3831f1c3e0f14182806707c202b485785f30aa60cfc7e587a90c2a097c50a407b80f62e5c60b8c090b66168c3b884d7181e0ee4609407b81aa06fc0b3406d80f601b41d08bf117c60b04045ca9d0566387c16b83991ced01b603d808b017a03540368be5181e0b040b3406d81aa022c05e807b012e01b404f819b1675027e04580bd00f603540368be3058205943cc876f0d8a305c04b804f013e01cc0988639088e0d660ce8c1282632f8c76c82d7019e2dbc80980ad086d01b6037806d02ce0b0455a809f1669035623e81550949027e19d809e817b01ec5f98bf101aa01b419d8b37013f0d6404f82288117022c03d8097830e2ed45d98bb9058201bc0368167155e02f4597408b8326143c00d807b032e022c04b8ba317520b04037806d02ce2ab459680bd808a08a204bd0150a0e10fa045cbf1174a01b480a8b3680f707940c9808b03e20e740c38bdb00f62eec0b982671131022e20d81f306da061c04b8c0f177230540458bd8812f061c0c9859500de01b405e809716662cbc0988b4286db2fc40f981f106da0d5c5f7441b83e6064c26f81f1218e106c03d8bef06ae2fc220dc18703e20e740b9889903e6064c22d806f00da1f7404b8b4308362cfa04bc3590452008c04b441b83e207cc0c98f430835116e5dc826717b11166122843a88af3fec260409f813e02e605c80f888ab02fc020443f93060732098c2670a7604c200dc01b0b96233a21dc987087309ec44c4437860a0ec2219c345119d10b635290b288330d040238348881b090c08582e50296188c467828f038a030c72083a7009e41120abc243084602c414d878d0da20b1c0ab8aa8880f033c0bb43fd863e42ba1fac5c10d210f962e286908787233c1a283c287c7120c0ad812287a310f463542f9862a0362088c4e705f102a60548e8d03da0f4408880df06c90f4651084af007d0f3e38f86c300f10f0e1a381a706810e260d3838887830a3c83c43b7834e0e2a1d9c3b30c390ed683b801d803a002a1d9c76f0e46391a1d8c34909ba0d0a1d4c1a707090dee203850486cf045c1fa42d988a60b6204bc10d012d04462408f40803b044400e425984b232c20c0c41703010b0e2ec82c2861b0c3421f42f9861a0be217ac30d05e90d261a488b086830d044584343868622c21a3c3b311610cbe19788b086630cc44584333866622c2191c32311610c8619088b0868b14ac458433f8a4622c2178c2f111610cf629288b086770cfc45843398a5222c219bc33911610cd619b88b0865b0cf44584329865a22c2193c33b11610c9619a88b0807f00fc458431f885a22c2182c3051161076621c88b082df07640ea811d02dd0bfe17f8b22862f14442b58598862710046254303876e22c2180c41107fe191433b8646843316542c38c9e842f1d7c5f44047808e029c0238483042e03b4091846908fe3c0a10bc04708fe054a023c04709060c9419a833100ce0c0404e8ffb05d23c3417d87e10bfa19fc2308303042e097c3178640842f0ba47fd809d06020cc419a83251e1a0bec3f08303047617f433f84611d82019c3b6845b042e07fc1148145011a00dc08d84a5100a05ac0c0846f05961f3210bc219042d0c0e2fe81fb0402019c33f8461097635fc44082270eda021c23283030d120c4c2698f5321dd0c4e402808d08ca056c1ac8385214605ac5fe818107510c0e123811b09490c065018f0d1ead053e1a288b106020c0c0a78ae086070c4418b8ade86030d144588cbd15c60c4c65c42ff9a8e0c5469f42d39aa22c9c18a8d40856f0d1415b42bf876222c215ac6af196901de761840480af015c730879f090e1d2c15f86c500ed)) (q (ReplayFast.packedGroup 6 0x5e40ad419f8182048c28690a3040608546228d3b18da0f6c58a419d82ce04840788693000a0bd425784e71fde3a3408d815b028205e67f1826881e303c424082f481e3059c2e281210d2600140bc837506e20674122909f05ea12bc1cc84b709ce03c45048ef5023600d410090d908ba002a0cec12102ce1a4c2e2817908ca05a40c182f5095e0a0c2738e8d015a0f841cd8dea82f305a4246800505ea12bc07384e71fea1fe413880ad03fd05a6087810b0489059e5db8121824204a627384ae82433e0417a41118bfe044206ac611048102ae4ce8b3d16821d7c59f40a98d82198c0348b3e814b01a4592407d919e0e2c30f84a1077901de1a388ce800b001434084eb01521a0400280ab09d612bc18f87591c4e03ea002ca2f0009012e1548898800b1a0427584af063e02744e0910300a2001403e9005057e0c0c190804b04d6129a025c38d015a42bc2f981ed0eb2019c25080770326063408b806d013e104c37d87a1009501de129818d06ca1e84030804b890a0adc81b400580a21a0427584af063e42bc0f68759220602744e08381000a012c1a4840f060a0d92025c4a3015a094c85785f303da019c7c180410f5209ac025818d0326172a025c607013e08bc0878244800b014427591030d0212bc18f84a3215e1d64056809d13820cd4191804b07ea0012025c5b30dd50016251844704a607b4033807708261e8424280d5119e001419f806512ca061c3d08431090a0e3c0ee804a80ef07b427e82a70122094c0c38431048a22640c3822f0882428c4b280770c1e322203bc2670a6a2ba40378cda8097012c63c40518d0213ac257831f215e17cc881809d00ce2704028810b06ba064c0c6800b018a0c145088077013e090403685cd1ca9027e6ca8503098501de34084eb095e0c7c02889c1215e0d74085800b060a2844062818d032602b488181230be607b43ac809d00a6401403b9079006a04a4116860700d901de0c38137088206ec1178899090a221c105804b053a31e2028c68109d612bc18f90af03da056c7f7818708b1013615580a4809705e413d889904ce099466a402f833e089a00dc01b031a006c017819115f500be04f8ad300ee160c578802f15fe2b2426a86631af61dfc6d68dee805f00bc04f8ad280931714467402f82ce2bec0ce8ac9038a00bc09086f8805f01440ce816715f605e402586ed005e013c02481ad03620a3483e8acd15e605a41308225001207bc810404b82ce2bec0ce8ac90ee607bc553402f953e2bc400d804b04ca00bc579404b8e2a059c57d8af1003606f44b5896f20fa012c026828b0cc21994176844c80a3059c57d817915e2006c5738267113241f413d8051153e00be0178ab4838b059c57d8af506ae2bdc00d8b010b8a01da0cec18d0035059e00d80770b762c0209cca27113104866d68d990ee62a9a04fc183003501de348801b95b6006c03b8afd013e2bdc0908afb0b120bfc467412195b6006c04f8af70b6a092a04fc12115b6006c03b8afd0b1e233c1ca8167000a0bca00dc09f15b62bdc55a847512e225b409c801b033a065408f811b0afe0dfc0e881f8833b061c5698197202a2b3209ccadb15f2027c57b8597119e2ad40c98ac90ab6157c08d8aa7040207e42c684ed220a0c442578af4813f027c0c98af9013e2b6c57d8593119e2c042d68afd030e06745694121837e2b6a04fcaf915b62bc456481c515f606542c988cf160216b457e82c3013e0af455a8af3023607e46fc81a31599027e4678b010b5a2bf429c84ef071a25c4578896d02ca11bc192812105ae0b2c6ad801107e6027c12b82d48243042c0a3909f1db603d4540812102710c960f58ab5213a046c0ad81d71c4e37c2161cadb15f22bec2c988cf0cf62ad20e2cadb0386233c2dc8b0080ef2ad4192807706e625c44b680cd02360b0c100407795b60c942d488cf03262bec58084df09f607146e7855500ee0ab2192caf7064a16841d388ce864b2b6c57d8595119e169c58042ff8b7e2c02166c303119d0ade5aa806916010a3654f8ad3036a2bf2134cd790b620d2a131c5af2221086644c817182e209a20e6c6930b7e03620b8c1710871066e31d863d029e2edc06c4087810e1ad20bac175081209a20bac899081205c6166826504c631da0a1cd0319fe1614682413b99de099463e4131882a102207ec69307420bfa06acb7d04320d8c64d40bd948a32f47d181008173001415f88cf074e022a04cc155034e0ec204bc005119d024e252808b075a0552043c3ad05fd01b630f85c9119d011e2d885af0005003e03689c5138e022c06a804700060e941ca88b3034e003c0058d8f010e0f141d8804101d2038c0918413090618bc12040878466076422e400f81aa022c1d28395116602640b3806d008e08ec0018087001e008c01f8a090f9e33944174087801218ec2d3816b00ba39d2023c0d50006022c023806d0132021c2d98456810f0734045816711ba01b45e08003074a02641a285b302d6231c260813b04860ccc07e87ce808f011c049800b0d6a0f146cb8681010d024e02080a7046602e4005404780da03540458305001e008c50480470682076404b40478116059c03689c51786271c0018047064a192415b812917a2097401c86630f562f32007c30500122f2c4e3808b039a1ad4558844100563f2c5d0868b179a) (ReplayFast.packedGroup 6 0x67e7488898833b3aac44c41999ed622620c0cf05119d05f6756889882f3367444c417584c215fa0b8c6571131058632a8898828b170446741418b7e233a099c5ad119d04a61418898821f043c44c411984de2262078c2711131039e0ea889881ab160c13540c98b06091a060c261055d02ae0ed889881530aac44c409f99762b9418a8cc8813738fc44c408f8c720a7a03cc15b011500f619f88ce80570f1c01585fb0df63e8c6fd82a6805f09ec10c4001807a000401784a101e20afc181832f0afa039a01ec0f100020afc017847d0606122c19482051406046c08b83671b6219d41ee402f805e03c4194800108fa129c18182bf09160c8419880051f9a00f4455819102e20f1c03c81191b6219dc1e2809b0216428c047409b8192086c209408f80ca09cc0bc4079878e0b6c1ee403d821e280c1e38a2707b900be07880010606233c15f832f005e15f460d402f81e200041818690805b387444c400181e20c841988329071a00041e382f100ce3a8485783e10be600b401781e90282097c10e803180ce12041e381b701aa1854018811716d605d444c40319fde030403c402f80020e34078832906620c8401690af0be60f840568ea100ce120417883c700620cbc002900b007a0f147f787eb142a0324017810b046e035403cd0a3180d00f6033838d02b6045c5088ef5013e00f411380d520f201b402781bd00ea1b0c3b48799119500f608b815b00ce1cfc242803d1446002c01a805d026e0ef45b58583048213b461d8cff220a2dfa01ec409032a1a442e28d0518b606bc63e402d803202b47aa88871c9e42bc2f283e100ce0f1c70f823b02d629e43cc86050ec6095c1f740199c4e3c52000c03d005a389c065800101e20c841988329071a0014174816b08de071c3b2876f0ed21cc439186c50f16023c08d80fb06b6361c11d834d0136105c05481eb105606fc1a390e900f20b1c46782470d22391400c89ab025102a62ab8b1f03ad026e15983911059023e07b808d03020acc58f882c807b00b47138e39023600b471380f1066242da016cd97000200c4002815b005a00f424183e520b500f6000815b005a0bec6cb803101e20cbc1988005007a05f404d8c1d18462e6c55186f10eba023c61385ad06ed026e0788331065e00c40008d9702b600b401e838d0136233c1a385c500ca147433180a91799026e000815b005a01a62c1825c807b056c12e83470b5a0194055402d85f6131425c8d97000200c40788321065200140168c25173a27646158bfb02c2198c3768715051609840bf8bbf04ca301c0178272805b365c01686910079018e1308244807b00b401880f1065e0cc40028195077a0bec25c817f03fe26cc467811b007a0de412e861e807b26cc12e8890805b000401880f1065e0cc4002834705f6019425c84c509ce07fc016803d00c617141044063823609f201ec1ff00c600f40ff85b10b8a058405386f102b61d740478c2880c700f42e2811b184900f62c1811b112209242d68def0de21d7428d84ef00d100b60168a2b0236098428e824904fa37bc37687150516198c60c402d8b06018a000c03101e20cbc19083310652001404d834705f612dc25c84c509ce0004016803c80c716c42e28062807b07fc0fd85830b0200f4031cc491a4a21846a88b251b5e354a01ec0a7010600f408d89d5142100b6016858302c21bb438a80631a4a21846a88b25051636bc1308d530b6228aa031c10b091e17142d681951456059c795827903c603040a28441023e03344ff841f03462a4a016c48f1892278c2e281951456059c13c89cf0181000600280f106520cc4190832f0062026c17d84e70266131425c84b7068e160c247835300c600b40cc8195145609844d9819f02ce09d40ff82a30b0201b400082410c32147c0ce8778833f09842c1848f01063b7406081ff04020e6c08f81d10c32100c28f863f0ef200040cec6e90e22058421a828a8333001407883310642026c17d84e702660d1c027838d05d206f403a86bf0d861cc43b481c71166317c45d4133896e042c77a80c3028a046c09981fe82cf06541378a2a8267382401a801c81370bec1bb80f1065e00c404d80e78d2201b204dc031000a0bec273825d09061a4482d403189c60bec05680310136138c17d80f1068e431c33b81328137026c50140a38a7a41aa04dc09b01e200c41a38690813703c41e38031068e233c24684e306620ca4002818b0902026c1ba8167032e110408680a31b92039c33a8db0832f070c63a8c57035e333a04dc481078e123444881171d423722018ca03078e0014078832906620c8419784e3077a16f42d285b9140600c4032848f0ab6062c240810b1c9e018c84a802d00561bec1cf85dd0aa6185412f848518b631f40cb8ca08063224404d806702360d9c2a58553006214245eb409b80ce224408d83670a9606642098a11013506662ad85610822066432d406996822b0c0348bce82f32f1455c8069167105c6501819482cf3edc86085a503290506110873e825330d415e8c4281e3048400281670d2603c417a84810252043c257855f09ce065474680ad024636c40ff814102b60ffc1378fe320f104a60788167000a12bc25c8d4481e30bd409481671d1a0e64240819d1132171409080f10b621a4c0028183095e05c425d84c5015a080486c819f08ba)))) (q (q (ReplayFast.packedGroup 6 0x2a40ac894280ff00141218e930073032c02b815b003e20b2010c08d000a090c21480cb00ae00e40ad830f08de0b2c24b807f00761d8c3a183a51cde022c1f8807710c626740104039800a090c2148083051e00e423780b7092d03360468057019a2324002846f1cda221a066c08d000a090c30c80cb00ae3a4c066815b0512007c306883c819b001404682431d2610a402b8083051e00b41428159072e239a04dc8d5013600b400280370dae230a04dc037000a090c30c80570136072c237812b1069026e00280cb00ae056c01b8243003e026c30e87670e7a39ac55483f3063220b204dc057059d0216002846f059501ee5bd8dbf192501ce02b8240805b0014121861900ae01cc0168241010a044c03d8f2b0226019c00280cb019a097c53540858226019c02b8085048201ec09b80eb14d631f45aa854d036a341203dc0050196097c5f5402d800a1864121805700f600b408d824b02e2002c04d818b0936060c0c381ff0c062d2426d806c8137015c30c807b02e20014121810b013603ac2bd8c7d01e2010c67781ab18b5026e054809a81d70014065825e805b015c03d800501962fac016825e80e71864039805700f605c400280cb01ea046c1258fe302fa13c4078825f0af501ce0898005048618640658057048203d408d824b1fc603f403b81a71af23bd473a800b024e01cc0c1853704be31f462d81ad16a901ce08d8005019603ac19d825f00e6064c67640eb851e03ac01a82b7138601cc7e586b4824f39d400280cb00160c241c2845f14221ccc32881fc81fb001406586190076044c1218399000a032c12f801a81eb042c00280cb000601dc5cc80c300ba430a075ccc315ca32d403590de816b10044be8a8d05f22a52057ca11012f0f2c0054005800a0a0200ec1bd20ad001600e80050fae427c02781bf20ad012e147842c803b015c40a8005012e00740538147015e03d41198e4f1ca6078484f82f5016a060c090804b01d605145d340eb9c9e08cc7298483015e0bd476e83b500ae090407e404b8906015c07581e91c6e012c7f1869302520e0c14288c8816b393c0a382f51ca6120c07a8127213e015c05a80eb03d238dc7f18693029e04a626d8be0824f06fc0f040b59c9e394c2418057048202d2090c057117502d602b8f59117502be832909e803b029c00288d7213e008c00e8edc812f4224002c0050103015c465403980ae2552002c097106e060411880390cba11c47b0808105361e643b1876512421c3470880b5000a041c05740b59ec223d2002c10f014e06ec13980e709d2001451080eb030e05e2040c097030220dc01c8f6108e208c43cc87630eca24843868e110102041c14a80af824e3814142864f016a38f2040c2310102221a01cc231106e0604053803903da0f84057808111ed02be0f687990ece1cdc3b1874312420e942378107052a381475283e711ee24fc4a683e907a2048401b8148807306043cc87670e7a1d8c49083a5046220dc05380570072095c24181290aae067c7a1839d1d0e022c7028fe10bca19f423380af009e0fec11981c50d2504a647a87990ec6248474480d3814e043c0b0827301ce061c0944039830220dc14d823101a6029c02b8235037a00e41268886846b1e643b78723058e3cfc0bb4231906e18243cc41e180ae05920c0c05702ca07ac0c081e10f3106060f581810f321d8c4908e890102075a0c0c1eb0aae10840c0846f092e1d8c4908e8904620acc0dd85e51b1608cc738423183d61084237849703c31d8c4908eff060d06062ab8e1e824310f411a409785ae015c40a83a50f860a6c02a8ef3163d015e2488097000e11f402b818111a5025e137883680af015c04b88b880af015c022826f0f860b3409082cd0076015c1378097034a0dac4374121815a048202bc2cd03c2011402b87d683c3025c17982cd172a0b34022874b0d8a078416b803b1ebd07863a28737059a0bf4022826f03c2109c01d8cf106363aa41184235817e069c24684330586184412a8ad9085e1092090c42b08fa04841ef4189831208d2161c1d9078506260038188857b03b412f42b9873201041828340855f3344658866319990aae09b8082855305541a041a197a62eb40d08b4480fb160c03e404d809a2262131c263119d0a9e2c18bb68547160c1dd41cd839a233a0cdc58303350a7e2c183bc853b287444c416f82de226203dc07b113102f62c180bc808f011c467417382e622620a8c151113109fe13f8898851b1acc467408181022262089c1131131098613084088507098415c427d8ade2262072c26101c909ee2c1837a84f336f444c427584c20efa139c3d5113109c61cd889884df0b94467426b8b060b8a134c8991e92233a042c085113109761738898827b04f444c42578ac2233a125ca231131092650788988203160c08042479f2e2262047c583011d078e0f18898848b233c1308d54846f1b9444c422fa1262262019c583006508b62f68898840f081c44c42278b060dda110c261071d08764d9889882ff09840bf421b8b06372210ccf3d113108562c1838684171c9444c42098b06426a102c26106f907ee712889883db1a0c46740db81b622620edcf1311310756808889883a33eac44c41c785ba22620e2cc37119d06ee74c8898836f22642c183608363160c3814115822a22620d1c5831d9d) (q (ReplayFast.packedGroup 6 0x1a320d4c01d102a052c05c80591005055e0df801d08de06a402581bf003a17a40ab81ab9d16207a0d4c7990ec624842488203037e00b40d88157035607740d441b1840627aa0d5ce57106506a613e8cb48287076412785f715b20cf419c8ec309921012002c1430009065e0cb8004834708e4002407d80fa00120cec3170009066e153800483030a8c0024179833600120b8c29f000905b60e4800482b31a5c002409381260012043c087000902f605e800482af2db4002415384f600120a7c26b000904b60968004829305b4002410182020012047c08f0009051661080048283282c00241339a1e0012098c36f000900ce0198004825f0d54002412b8a5e0012094c4950009049e19580048243089c002411d8436001208cc2150009043618e800481ff04bc00240fd8412001207ad003000903c6249800480b7016c00240eb836e001206ac1b10009033646c800481931d2400240b79f6a001204dc1a3000902563db8004811319b400240859cfe0012040cf8f000901fe108800480ef26fc00240738ad20012038c513000901be2c9800480d7155400240698f2e001202bc393000901461d78004809b166c0024049875a0012023c56d0009010e2ce800480830704002403d8386001201cc0d5000900c60348004805b032400240258b3e0012010c0ff0009007e7068004803b0e9c002401b9b960012007c31f142500160028280801b02447f140098bca09fa002c0050196015c007815b003e07b4004825f033a0a4c00f80050196015c007815b03da002412f819d0476006c0de800d048a0bda00dc0090476006c02780050196015c007815b003e07b412f819d058e1c7c36180710076083c006401b800a032c02b800f02b6007c0f6800904be031c0ce823b20f2084c00680ad0bfe077a006c1bf0039002600f800503da01cc00280cb00ae003c0ad801b0082009400480230781002600d8037001206f402b801f03da0014065904f100a0b1c06883eb0e4202341f98e51031a08042f2868d0019006e00481bd003e413c241800500ae07b400d803b003a09fc13485fd0092051417d86b4803b015c00f81ed000a032c4028293058e1c84728805720b2232a004c01f0012003c0c3801d013a06fc00280cb00ae056c12b865d192a327464c8c6f099e35ec3c08715051609941338c97191e04dc0608225169a06b4629401d800a007c0f680728013007c827800f00ae07b4002811b040217940048243118e00740df84068013019c00280cb00ae003c0ad810b003e095c0ca811b040217f42f88009048e120c13081bf1471002608d820104ae065400280cb00ae056c03381ed0012002c02083cb0122092c2428175003600ec01e806d051a19c403b844e801312f4241810b04ae3bd40fc904f02a60654033805703da001406580090616058c134819d0232076c1148fe302620fdc242801b147207340378a62801f015c00f81ed0906095c32e80050fb2003c08781d104fe02342f281ef1e4e07dc1038183005a0a2c3898dad003a090c5f38e4b1721007602b801f03da22fc3be88c6801f001400e800f003e1f645ef8243005a015c00f81ed000a032c40281bd052622fc46384731871007600f8257006200747438f430216060c0f480630875007600280210062012404580cb00ae007c0f6845d037a08ec04681e7030610ec147806301a201ac00e8395056222ca018c01f0906095c01881f503e2416a018c01f1d0e042c002801f03da02044698157106d003e00f800f1d0e042c0188063151500c600f82571e8617f4743810b021a119c1ce8483008e06340c180630a9e190c50a400f811a0084018800501960204007803b073202141608ab0801f001400f81ed04ae19740078133028201cc5f3821717c900c6050802100ae007c12b8049011600c40f7800b0bc20e8418283a5072a098c49d403180420514024801f03061f6400280cb023a10ec17d80630182031c6d082290fba00ec35a4021803e120c12b867d146619e45fd839d03de3c9c5ee8dcd04ce1c5a00fc039003e0a1446a401f80ae007c1f080210902001406581d102b600c4026804301120a3c09b805100fe42f454d408980ae007c1f08241000a008401880cb03f2039c242848103a2056c1258043051e04dc6cf8b5518fa01fc01b81ad011101fe02b801f07c2090400280cb090a2d5400d82b700d6073c4654043800a032c02b801f00420f842428241006233bc14b8886806300140658057090207440ad824b021e0f843ac825f04e202a411b81ff0016010c3008030807300e411d88d5000a015c03f87211ca21874465407f837e0b2201cc005003e00e41f08ce900e7090c4694039803e0f840394021815a007e46a801f000a0ecc040401f910e02040108285003e07ec002861d0ec6248434d8836803f007c4694021803e234c23b88c301020014127861d00421dbc39186110072083414e4039800a032c02b815b005b06fc5e14021800a10740de8c39052607ec0d4401f91aa008404d8619000a032c02b802d02b60e7401c801f021e071c120818311222e64001807700c9007e2f380050196015c0ad801f08520a14684882e807300e4002402d800a01fc30e876f0e46090c7f6802c80ff00141218121005a02543da87231fd9008600282430852015c04680cd00423a4c03f8083051e) (ReplayFast.packedGroup 6 0x9c020801d000a01940d28b50804f0324002802700ca2194140812f0006131c25f4027850201f4087800308fa011400e812f0082122c035865d057e009c250903b14aa371c07e8399013d009e140807d021e000c23e812f0082122c035865d179a27146e3811d01fa31640908003008a04bc0028c0b2186009c5d54087800a21ba03fc0451522203203ec281037e0014142808921421c6a002c07d000a052c140806b037e04bc5e6407d8502001403e848f0cba042c23e814b037e024c0c8818b1786271424e8baf050a04740618ef5045e048428c8bcf035e2e82002c00500fb0a0403581bf0006052c34a8c248007232c140806b0cba12440288031037e000c66181911a95000e140806b037e11dc04087690f16050428784910006021403dc03702ed01e600e807880e73b6408d80fa80e341e4037c04f007a415a036c031198501a600e808a80c3158c2fa840480a7066c0bd8170809b04bc01e8cc280730d2400080d8805f0124011c19b0115003e11983b0800f041c15080fe800b197401840038cba00e40118003048206fc0d44003800600144a940038046090c01c8005000e1f3c32e8241105e051c001819b001d008e0028164801f029c05d823301f1001600780d70009003e002865d0482003c026806b0cba043c84e806f13b6000c612800105661204011802e809b075c007c00f000a1e643b28e110ec6248423b806b009a23d434d9053103e112c3d781ba809b11dc095400f9ec2001600280c9007a014423b806b0f321d943b487310f1601340128567127a415c0bb835f009e41441a683b6800b01ac0288477029a1da43c5819d0eca00e432e8241106e00f404a813301e2159c039850f00e2001402985db00c243140a3800f00d223ac3f385e70486341a034c0e7043205f4155857a80c301ac52940539c2211dc03580530bca199c32686a90e260a1c22140539c221cc423b806b00a601fc3338cd11ab219340c784b51506194a029c3fd00d10016287847700a205343b28e1100d6193c33385e50bce186c00280cd19f6063c000865305de33d201cc65d00a60184036803900f63d8441b407b8cba014c030816a80731974029806102d601b432e805300c208ec43b8041053600e2036c06b0cba090402980610312014403681d7056601be23b8051029a1d940358ff880db1974008800e80a7197401e812f00a501a60eb85e70565018601e801100d6090400e800f08ee08ec030806900da02043b7872300960b1a036c73b12a501a6008812f19a101860b2801100d6090400e800f0f321d9c39e82b304760184096864b02260c1c64381d680c3179c0eb4053802201ac120801d001e32c41578cc3050a000402981e703160962029cf590565003e056800f0fee352a01cc0511fa900be7eb8a4d03360c7a014c1a7057e0aa2008c12f0022136c043806703ea07cc0f4802f048200e42f9848100a6062c014802280a706540078291034500e60088087013500be008808701360044043866900a600e43d3402982d200ba007c19b0002003a011c4e101aa0f1c08e4011810e00e40438011008a097c0fa825303d207cc011802900c201b40978259032a05cc270853f00d101b6101818315ca332461a806d15461bdc03d406d8306062c0ba806c805311f42538fe902aa365c115401183e6021c008825f08ba04bc1208029007a2f4a014c15b003a042c097811f007a002c6618a5502e2066c02e81a70eea05f409f81628023021c12081e903e607d401480cb16e6307c5ce8bdd0022381c7714029849a021c2f2823b028e0074443816b08de12643b2802900d61e6a014c2ad106a234414c81288047021c0fa81e9007200a403e8411010e008c15e825f000601140cd803f0169008e12681f3010e00a403e821f005e088c1cc806f04a611f425184a7057e0184011818301c901be097822909e2056c0d04029810e03cc05290bd005203541868327003a351c6a5806f025e330a052c0f3005209b203ec06700fa038c07480ed03d202943d480b59b1e3f22052c45108c63c9a03ec087045219040fa845108020f1c1e4845f08c603546cb86030572048c097812100f9021e2fc85fb0c6618d40fa80670c6e02d40ae812f1b2e021c0a9825308fa385c08b811d00da3a6c052415d816a019c31586370c6618d41528640816b17ec0f986330c6a18ac15281f50c6e1864228846313d22a544de8011016a365c5468f6902461bc42db875d140e0e640dc40b59b2e02d20a9c085010d029605a806d1122045c08f80a501b2069c0a940a5813e0b4c0ae806f014902160cd8084827f13840344061837e075c84e81ea8047008c09f806081cb2d4c0d88c5701ca06b463a40e596a60cb415f8155031601b4666806b01ca04fc0ea899c83632d4c19682bf036226040c5806c8363065463a81b50d6e333a04cc2bf013106ae0aa82bf06d906a60978ca0829304bc57040f599360aec653408582e200040d381b2801300240ab8203037e021406081490e3e1b0c05940b98216007402cc05900e902ce00e86a500e902164a9820304a603040414059809e030a004c1570012016411e81aa80b3002402c804512a5016607a871f0d861c747358009037e00744a9881f029602cc05c80591279002614b81bf047e182c168871d0e3e1cf436180851d1606a4214840d0012))) (q (q (ReplayFast.packedGroup 6 0x23d2012c8f10037003c00d80c7119601c40378da1007a1e643b78723051e0034362805102361b1c0bb80cf004a159c0138171025e2de2013c00111961e643b2873108de014400d80c7034e0c4c1c582d9005a04640bd4025801e006c01e88cb0f321dbc39180c700e20a3c0068177019e00dc0378da1023600d4028842308de0514287802500060214469402582e201dc5c4401b802e000401e807902b6066c00d8023028600b2011c0010d2a075200dc01702b600f403190a10035005e065800f801e1f5a008c743016d003e0078001008a0044745882e802311bc040876f0d8a00f4008814701710046000801102c211bc04087630e8600f4028848302da11fc06980a7022a002c7138f0302ee42cc01b804f216e01d441e883b02a20c2411980d913da40a2008c0a7002e051c012802301de0042011c045002e051c01280231e2a03ec21e823305ea4284031819b005a0612012c46f01021dbc391803d04760034126822080470ffc0708010802f00f400b80bf01760814110801b825e2f1200bc04500a2022c0cd8233007a029c03d80f6802300f47138177006e01ca007c00f119601143eb4005857e000a000c005004a008c000814b0336000c00d8011002e011c1b4401b804a00040a580050336000c098802a8003009408587eb00520094002802708fa024c0c0825301060a3c0468023021600f400d803b008600040508c6880530094002802704a60234085803d00920f4c3a986c300b1009e0178004804700140248045028e008a012c005009200940cd800300ca01340188b64804b001402480250076009c0848028804f1af4490805500510016013801d000a00fc03b805700ca01345b14057800a01dc01f8027007a052c0978bce804b01140124015802a11ec0af4027825e0014013803d02e201b2013c05100ae009a03ec0f505010026004828080eb055c140401f803e0a02035c159050101a6206828080bf073c140405d87460a0202ac69b0501000600084aa809b00044ce404381a20a02020c129050100fe000812680730434140403584860a02019c23d050100ae00088b6804f000449c40258002208200dc0011015005e000880080230004409400d858e0a02002c00500060afc0d3812f001a00c41408001037e2f4c0ad8233007200dc008400d850204bc00181bf057e006c1208005034e005c01c8233004e0034012402784be121465040258502069c00182bf025e06fc00d824114aa042c002801700722f4c08f87751dea41e424680a904c2096413a822507f20dcc0cb401780060afc00b401b800a000c15f8085002f00dc0008281037e00460bb8954800b04bc0028003065a069c00b80c500ba13c401a801913860094008801a804b0a040d38003065a001402e80c5006a06fc15f848d006600c452a401b800a13c40ca8df903f1005e0028003034e0afc19b8017009e0064085848d00163bd427880af14120f2c71b8fa3023e1dd42ef80fd0d4e059a00cc11b1411005e1408001037e415c4aa4011814603f2002c001106a000c15f8005001f0a040df805520ad001600088c8800700040018005106a001400b800f00f206ac00883890752074c1a8801a80230a0400b800f000a01e40d5850f003a06fc02780750d8a1e4402180250ace154435685e10502136c00b801d001e001403c81bf0a1e013c03a86c50f22010c2b386ad06a205542468c0b013200ac02f4005803a009c140801d037e094c0978cc300620a04002825300d204dc0df801d025e32cc522804f20ae0174246801108ca0d4400c81e300150066140800500d204dc0df801d025e32cc653817f1e7100461418138800b007402684f10216005c1d484530022048c22f8c03034e0012008c01d004d001609a802d000a00c2007c48d002e069c119800f06860d0401f82810a1e00740df808b0022046c06f80ed031a137c04b8cc3011e02f2008c01d0116046c06f80ed012e104c7d182010c520402007c2810002005c1198045034e06fc00180110d02280c26e800f05f6106401b84b9003205dc4384019814e427c76e8277025e059a008c28100023a347278045037e000c0208871002205dc01b80188083083c00bc017008201ac17a81111d1901ae1408001002e029c5108003008201ac7458045003a06fc03e886705d634345c38cb7188e060c0c88c8d1a7a1dcc3768715051609940318d2e80fb005c5108003008201ac022801d08de02043b2852100fa0bac06e8d3f04b600b203ec01700823a2c001882c80d70a04745801d037e02740c68a21196e0bac4164041802e00740018029028e022a014c0011069009e08d808a802f0a04000801d037e04bc1cc814900761f540a787cd05ea42c2009c091021e05840e387a102dd00160ec817b0c5a1062001c0050006009c009812f0502000400e81bf194e32dc1a78c32802704bc1408027003a022c0df8125196e0fb408d8193030e0414081805f16f232fc6398017002614b2013c281003a041c1f6400380aa000a002c2e9050200741f68b1f088a11243644003850206fc00e812f16a10006140865d00d6000c2458041025e007423e807d021e00140008cbf148a03aa002c28100fa043c001847d003a04bc020848b00d619740138cbf148a32dc6e380fd027e2934002802905d6021c02a829b223601fa002c281025e) (ReplayFast.packedGroup 4 0x5611d81dd00260002005c063000f0054003800b0236301a005d0a10015001e000800f00061a140058837003e001a005c00104920004005819912c100560008015002e058409e8279031607a410e4017825e42840054015800600f400e8017002a40fc671801b030604ea00dc003003a428467540178002000c01e801d027a067c0c5818303aa128403e4015801e002401a80068017000c01e801d0569001e8508877001e000c0588107000e016c002893c801300041288003801e006c00e8003001201ac02e8843001e006c001803d001203040104009801e006c004803311e1002600d800313ba030401e800d0e3e1b0c0598003003627740114003800200240b0825d0416000400b800901b608b4241816100c217dc16f825d004a043c0a78a0305c2019c01e80ab0006079c0f2863d07c604bc0058ef50616104c521817913be29444d883990029009600b800f007a007400483f5067a0e640cd8cd880070004004825d0aba120c0b080610bee0b840878301058a0fdc1fc805300063f32011c00f007a003438c892120aa21ca004c0010046006c0b5800911e1008e000800f004600f400e801b08de01d402e8025006a01040258842804b000403a801b11e9008e00b8001001e00f400e802d0036008c0ad8009004a0084147805f006a)) (q (ReplayFast.packedGroup 2 0xbac00440058002000c0078007029600f41299091000a006405c8069009e1af4008893c801300040018f1b1295001e000800f00160054003823b006a00cc0048013107d001e001800f003a00f4003828f001a0f3c01d80050e321d0c00a8865034a02da00ac00f0016001c147803d002a003438c892120cd) (ReplayFast.packedGroup 0 0xe003c00180012122094c01e808d01060a3c002858b0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24759 : (runProg 6 (evenMask 217) (s24759,get4 s24759 0) p24759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h63 h64 h70 h78 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4309 u20 20) u63 63) u84 84) u127 127)
  have u81 := (R (R (R (R Z4310 u20 20) u63 63) u84 84) u127 127)
  have u33 := (R (R (R (R Z4311 u20 20) u63 63) u84 84) u127 127)
  have u97 := (R (R (R (R Z4312 u20 20) u63 63) u84 84) u127 127)
  have u86 := (R (R (R (R (R Z5326 u20 20) u22 22) u63 63) u84 84) u127 127)
  have u23 := (R (R (R (R (R Z5339 u20 20) u63 63) u84 84) u87 87) u127 127)
  have u69 := (R u86 (R u78 (R u70 Z281 70) 78) 86)
  have u66 := (R u86 (R u78 (R u70 Z290 70) 78) 86)
  have u102 := (R u86 (R u78 (R u70 Z293 70) 78) 86)
  have u94 := (R u90 (R u86 (R u78 Z1562 78) 86) 90)
  have u38 := (R (R (R (R (R Z5396 u20 20) u63 63) u84 84) u102 102) u127 127)
  have good : Claims4 f s24759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5040,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u90 Z1359 90) u94 94),Z6386,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2232 107),(R Z7373 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u1 Z414 1),(R (R Z5358 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1516 u94 94),(R (R Z6599 u64 64) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7600 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3210 u94 94)⟩,⟨⟨Z618,(R (R Z5746 u63 63) u127 127),Z618,Z618⟩,⟨(R u107 Z1815 107),(R Z6847 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z7763,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩,⟨⟨(R u86 Z1122 86),(R Z6108 u16 16),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2041,(R Z7259 u94 94),Z2041,Z2041⟩,(R (R Z2839 u87 87) u127 127),Z3814⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5056 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,Z6428,Z1394,Z1394⟩,⟨(R u43 Z2248 43),(R Z7392 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3076⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5377 u20 20) u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u23 Z1586 23),(R Z6739 u94 94),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨Z2481,(R Z7651 u64 64),Z2481,Z2481⟩,Z3316⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5798,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1864,Z6872,Z1864,Z1864⟩,⟨(R Z2654 u20 20),(R Z7787 u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3618⟩,⟨⟨(R u23 Z1154 23),Z6154,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u38 (R u8 Z2062 8) 38),(R Z7308 u16 16),(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,Z2867,Z3861⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),Z5256,(R (R (R Z188 u66 66) u72 72) u84 84),(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨Z1423,Z6466,Z1423,Z1423⟩,⟨(R u45 Z2299 45),(R Z7458 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3100⟩,⟨⟨(R u107 Z551 107),(R (R Z5406 u20 20) u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1636,(R Z6775 u16 16),Z1636,Z1636⟩,⟨(R u113 Z2515 113),Z7675,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3394⟩,⟨⟨Z774,Z5854,Z774,Z774⟩,⟨Z1884,(R Z7065 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2713 113),(R Z7829 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3677⟩,⟨⟨(R u23 Z1210 23),(R Z6242 u16 16),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z7333 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,Z2884,Z4935⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z5292,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1466,(R Z6534 u94 94),Z1466,Z1466⟩,⟨(R u109 Z2323 109),(R Z7533 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3167⟩,⟨⟨Z597,Z5678,Z597,Z597⟩,⟨(R Z1673 u94 94),Z6823,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2553 113),(R Z7733 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩,⟨⟨(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26),Z5976,(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u38 (R Z1968 u6 6) 38),(R Z7157 u64 64),(R u38 (R Z1968 u6 6) 38),(R u38 (R Z1968 u6 6) 38)⟩,(R u86 Z2775 86),Z3756⟩,⟨⟨Z1293,(R Z6314 u94 94),Z1293,Z1293⟩,⟨Z2204,(R Z7354 u16 16),Z2204,Z2204⟩,(R u113 Z2937 113),Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5044,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1365,(R Z6400 u64 64),Z1365,Z1365⟩,⟨(R u107 Z2236 107),(R Z7377 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u65 Z446 65),(R (R Z5363 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1541 u22 22) u26 26),Z6638,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7606,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3304⟩,⟨⟨(R u45 Z638 45),Z5755,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u107 Z1828 107),(R Z6852 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R Z7772 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3582⟩,⟨⟨(R u86 Z1128 86),Z6120,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2047,Z7280,Z2047,Z2047⟩,Z2844,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5199 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1399,Z6438,Z1399,Z1399⟩,⟨(R u43 Z2252 43),(R (R Z7396 u16 16) u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3080⟩,⟨⟨(R u78 Z498 78),(R (R (R (R Z5381 u20 20) u63 63) u84 84) u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1604,Z6758,Z1604,Z1604⟩,⟨Z2485,(R Z7655 u94 94),Z2485,Z2485⟩,Z3322⟩,⟨⟨(R Z747 u16 16),Z5807,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1870,(R Z6883 u64 64),Z1870,Z1870⟩,⟨Z2668,(R Z7792 u94 94),Z2668,Z2668⟩,Z3639⟩,⟨⟨(R u23 Z1158 23),(R Z6166 u64 64),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2066,(R Z7314 u16 16),Z2066,Z2066⟩,Z2872,Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5263,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1437 u20 20) u26 26),Z6476,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u45 Z2310 45),(R Z7482 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3104⟩,⟨⟨(R u107 Z558 107),(R (R Z5410 u20 20) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6783,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7681 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3413⟩,⟨⟨(R u78 Z806 78),Z5860,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1888,(R Z7098 u94 94),Z1888,Z1888⟩,⟨(R u113 Z2720 113),Z7837,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3686⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z6254 u16 16),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7337 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2888,(R (R Z4942 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 Z359 8),Z5299,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1477,Z6562,Z1477,Z1477⟩,⟨(R u109 Z2327 109),(R Z7537 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z605,Z5696,Z605,Z605⟩,⟨Z1731,Z6831,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R Z7740 u64 64) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3489⟩,⟨⟨Z936,Z5984,Z936,Z936⟩,⟨Z2017,(R Z7171 u64 64),Z2017,Z2017⟩,(R u23 Z2791 23),Z3761⟩,⟨⟨(R u90 Z1337 90),(R Z6346 u64 64),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2214 43),(R Z7359 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2971 u26 26),Z5006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5048,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1385,Z6410,Z1385,Z1385⟩,⟨(R u107 Z2240 107),(R Z7384 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z474,(R (R Z5368 u20 20) u84 84),Z474,Z474⟩,⟨Z1573,Z6676,Z1573,Z1573⟩,⟨Z2435,Z7635,Z2435,Z2435⟩,Z3308⟩,⟨⟨(R u109 Z657 109),(R (R Z5773 u63 63) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1849,Z6857,Z1849,Z1849⟩,⟨Z2633,(R Z7778 u94 94),Z2633,Z2633⟩,Z3599⟩,⟨⟨(R u86 (R u70 Z1137 70) 86),Z6130,(R u86 (R u70 Z1137 70) 86),(R u86 (R u70 Z1137 70) 86)⟩,⟨(R u38 Z2051 38),(R Z7297 u16 16),(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z2852,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5204 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1408,(R Z6446 u64 64),Z1408,Z1408⟩,⟨(R u107 Z2272 107),(R Z7425 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3089⟩,⟨⟨(R u43 Z519 43),(R (R (R (R Z5389 u20 20) u63 63) u84 84) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1621 u127 127),(R Z6767 u16 16),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2496 49),(R (R Z7659 u64 64) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3327⟩,⟨⟨Z752,Z5838,Z752,Z752⟩,⟨Z1876,(R Z7056 u16 16),Z1876,Z1876⟩,⟨(R Z2678 u84 84),Z7798,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3651⟩,⟨⟨(R u23 Z1162 23),Z6186,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2080,(R Z7321 u16 16),Z2080,Z2080⟩,Z2876,Z3876⟩⟩,⟨⟨⟨(R u23 (R u8 Z303 8) 23),Z5271,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1445,Z6486,Z1445,Z1445⟩,⟨(R u109 Z2314 109),Z7497,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z586 u16 16),(R (R Z5415 u20 20) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1659,Z6800,Z1659,Z1659⟩,⟨(R u49 Z2529 49),(R Z7687 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3432⟩,⟨⟨Z813,Z5866,Z813,Z813⟩,⟨(R u109 Z1930 109),Z7112,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z7845 u64 64),Z2734,Z2734⟩,Z3710⟩,⟨⟨(R (R Z1278 u17 17) u26 26),(R Z6270 u16 16),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨Z2176,(R Z7341 u16 16),Z2176,Z2176⟩,Z2892,(R (R Z4948 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z5305,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1505,(R Z6580 u94 94),Z1505,Z1505⟩,⟨(R u45 Z2332 45),(R Z7569 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3185⟩,⟨⟨Z610,(R (R Z5701 u63 63) u127 127),Z610,Z610⟩,⟨Z1771,(R Z6839 u94 94),Z1771,Z1771⟩,⟨(R u49 Z2577 49),Z7750,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3496⟩,⟨⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z5992,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨Z2023,(R Z7184 u16 16),Z2023,Z2023⟩,(R Z2808 u63 63),Z3765⟩,⟨⟨(R u90 Z1347 90),Z6358,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2223 43),(R (R Z7364 u16 16) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2979 90),Z5018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5052,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1390,Z6418,Z1390,Z1390⟩,⟨(R u43 Z2244 43),(R Z7388 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3052⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R (R Z5372 u20 20) u63 63) u84 84) u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1578,Z6694,Z1578,Z1578⟩,⟨(R (R Z2459 u16 16) u64 64),Z7645,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3312 u127 127)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z5782 u63 63) u127 127),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1858,(R Z6868 u64 64),Z1858,Z1858⟩,⟨(R Z2650 u20 20),(R Z7783 u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3614⟩,⟨⟨(R u23 Z1150 23),Z6140,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2057,(R Z7303 u16 16),Z2057,Z2057⟩,(R Z2861 u64 64),Z3854⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5248,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1412,Z6454,Z1412,Z1412⟩,⟨(R u107 Z2276 107),Z7451,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3095⟩,⟨⟨(R u107 Z542 107),(R (R (R (R Z5402 u20 20) u63 63) u84 84) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1625,(R Z6771 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z7668,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3339⟩,⟨⟨Z764,Z5845,Z764,Z764⟩,⟨Z1880,(R Z7060 u16 16),Z1880,Z1880⟩,⟨(R u49 Z2682 49),(R Z7814 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3656⟩,⟨⟨(R u23 Z1166 23),Z6220,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z7326 u16 16),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2880,(R (R Z4921 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u23 (R u8 Z310 8) 23),(R (R Z5276 u63 63) u127 127),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u90 Z1452 90),Z6494,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2319 109),(R Z7522 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z590 u16 16),Z5654,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1669,Z6812,Z1669,Z1669⟩,⟨(R u113 Z2549 113),(R (R Z7704 u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3439⟩,⟨⟨Z822,(R (R Z5871 u63 63) u127 127),Z822,Z822⟩,⟨(R u38 Z1964 38),(R Z7141 u94 94),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R Z2756 u22 22),(R Z7851 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3719⟩,⟨⟨(R u90 Z1284 90),(R (R Z6290 u16 16) u64 64),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2198,(R Z7347 u16 16),Z2198,Z2198⟩,(R u113 Z2924 113),Z4991⟩⟩,⟨⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R Z5312 u63 63) u127 127),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1510,(R Z6592 u94 94),Z1510,Z1510⟩,⟨(R u109 Z2356 109),Z7589,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3206 u94 94)⟩,⟨⟨Z614,(R (R Z5716 u63 63) u127 127),Z614,Z614⟩,⟨(R (R Z1781 u66 66) u97 97),Z6843,(R (R Z1781 u66 66) u97 97),(R (R Z1781 u66 66) u97 97)⟩,⟨(R u49 Z2591 49),Z7756,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3521⟩,⟨⟨Z1042,Z6020,Z1042,Z1042⟩,⟨Z2032,Z7232,Z2032,Z2032⟩,(R (R Z2835 u87 87) u127 127),Z3794⟩,⟨⟨(R (R u90 Z1354 90) u94 94),Z6372,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2227 107),(R (R Z7368 u16 16) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u90 Z2987 90),Z5023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5041 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1360,Z6388,Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R Z7374 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2993⟩,⟨⟨(R u65 Z434 65),(R (R Z5360 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1517 u94 94),(R (R Z6600 u64 64) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7601 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3301⟩,⟨⟨(R u45 Z631 45),(R (R Z5749 u63 63) u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1818 107),(R Z6849 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),(R Z7765 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨(R u86 (R u70 Z1124 70) 86),Z6112,(R u86 (R u70 Z1124 70) 86),(R u86 (R u70 Z1124 70) 86)⟩,⟨Z2043,(R Z7261 u94 94),Z2043,Z2043⟩,Z2840,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5196 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1395,Z6430,Z1395,Z1395⟩,⟨(R u43 Z2249 43),(R Z7393 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z492 78),(R (R Z5378 u20 20) u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u23 Z1589 23),Z6742,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2482,(R Z7652 u94 94),Z2482,Z2482⟩,Z3317⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z5801 u63 63) u127 127),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1866,(R Z6873 u64 64),Z1866,Z1866⟩,⟨Z2660,(R Z7788 u94 94),Z2660,Z2660⟩,Z3619⟩,⟨⟨(R u23 Z1155 23),Z6156,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u38 Z2063 38),(R Z7310 u16 16),(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2868,Z3862⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z5257 u63 63) u127 127),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1432,Z6468,Z1432,Z1432⟩,⟨(R u45 Z2300 45),(R (R Z7460 u64 64) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3101⟩,⟨⟨(R u107 Z554 107),(R (R (R (R Z5407 u20 20) u63 63) u84 84) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6776 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7677 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3395⟩,⟨⟨Z775,(R (R Z5856 u63 63) u127 127),Z775,Z775⟩,⟨Z1885,(R Z7066 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2714 113),Z7833,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3680⟩,⟨⟨(R u23 (R u8 Z1211 8) 23),(R Z6244 u16 16),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7334 u16 16) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2885,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),Z5296,(R (R (R Z349 u69 69) u72 72) u87 87),(R (R (R Z349 u69 69) u72 72) u87 87)⟩,⟨Z1467,Z6546,Z1467,Z1467⟩,⟨(R u109 Z2324 109),(R Z7534 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3176⟩,⟨⟨Z599,(R (R Z5679 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1674 u94 94),Z6824,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2554 113),(R Z7735 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u22 22),Z5978,(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,⟨(R u38 (R Z1969 u6 6) 38),Z7160,(R u38 (R Z1969 u6 6) 38),(R u38 (R Z1969 u6 6) 38)⟩,(R u86 Z2778 86),Z3758⟩,⟨⟨(R Z1306 u81 81),Z6330,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2205,(R Z7356 u16 16),Z2205,Z2205⟩,Z2942,Z4999⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z5045,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1371,Z6402,Z1371,Z1371⟩,⟨(R u107 Z2237 107),(R Z7379 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z455,(R (R Z5364 u20 20) u84 84),Z455,Z455⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z6640,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7611 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3305⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5758,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u107 Z1830 107),(R Z6853 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),(R (R Z7775 u64 64) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3585⟩,⟨⟨(R u86 (R u70 Z1131 70) 86),Z6122,(R u86 (R u70 Z1131 70) 86),(R u86 (R u70 Z1131 70) 86)⟩,⟨Z2048,(R Z7289 u64 64),Z2048,Z2048⟩,Z2846,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5201 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1401,Z6440,Z1401,Z1401⟩,⟨(R u107 Z2269 107),(R (R Z7397 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3082⟩,⟨⟨(R u90 Z501 90),(R (R Z5384 u20 20) u84 84),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1610,(R Z6764 u16 16),Z1610,Z1610⟩,⟨Z2486,(R Z7656 u94 94),Z2486,Z2486⟩,Z3323⟩,⟨⟨(R Z748 u16 16),(R (R Z5810 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1873,(R Z7053 u16 16),Z1873,Z1873⟩,⟨Z2671,(R (R Z7793 u64 64) u94 94),Z2671,Z2671⟩,Z3641⟩,⟨⟨(R u23 Z1159 23),(R Z6168 u64 64),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u8 Z2067 8),(R Z7317 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2873,Z3873⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5264,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1440 90),Z6478,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2311 45),(R Z7485 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3105⟩,⟨⟨Z565,(R (R (R (R Z5411 u20 20) u63 63) u84 84) u127 127),Z565,Z565⟩,⟨Z1656,Z6787,Z1656,Z1656⟩,⟨(R u49 Z2526 49),Z7682,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3415⟩,⟨⟨(R u78 Z807 78),(R (R Z5861 u63 63) u127 127),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1889,Z7099,Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R Z7839 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3688⟩,⟨⟨Z1254,(R (R Z6258 u16 16) u94 94),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7338 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2889,(R (R Z4943 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 Z360 8),Z5300,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1489,(R Z6566 u64 64),Z1489,Z1489⟩,⟨(R u109 Z2328 109),(R (R Z7538 u64 64) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z606,(R (R Z5697 u63 63) u127 127),Z606,Z606⟩,⟨(R u38 Z1742 38),Z6832,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2558 113),Z7742,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3491⟩,⟨⟨(R u23 Z954 23),Z5989,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z2018,(R (R Z7179 u16 16) u94 94),Z2018,Z2018⟩,(R u23 Z2794 23),Z3762⟩,⟨⟨(R u90 Z1341 90),Z6350,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2216 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2972 u26 26),Z5007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5049,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1387,Z6412,Z1387,Z1387⟩,⟨(R u107 Z2241 107),(R Z7385 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5369 u20 20) u84 84),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u23 Z1574 23),Z6678,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R Z2456 u64 64),(R Z7642 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3309⟩,⟨⟨(R u109 Z660 109),Z5777,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1850,Z6858,Z1850,Z1850⟩,⟨Z2639,(R Z7779 u94 94),Z2639,Z2639⟩,Z3601⟩,⟨⟨(R u86 (R u70 Z1140 70) 86),Z6132,(R u86 (R u70 Z1140 70) 86),(R u86 (R u70 Z1140 70) 86)⟩,⟨(R u38 Z2052 38),(R (R Z7298 u16 16) u94 94),(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2853,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5205 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1409,(R Z6448 u64 64),Z1409,Z1409⟩,⟨(R u107 Z2273 107),Z7428,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3091⟩,⟨⟨(R u43 Z522 43),(R (R Z5398 u20 20) u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6768 u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2499 49),Z7661,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3328⟩,⟨⟨Z755,Z5840,Z755,Z755⟩,⟨Z1877,(R Z7057 u16 16),Z1877,Z1877⟩,⟨(R Z2679 u84 84),(R Z7802 u64 64),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3652⟩,⟨⟨(R u23 Z1163 23),Z6188,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2081,(R Z7322 u16 16),Z2081,Z2081⟩,Z2877,Z3878⟩⟩,⟨⟨⟨(R u23 (R u8 Z306 8) 23),Z5272,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1446,Z6488,Z1446,Z1446⟩,⟨(R u109 Z2315 109),Z7502,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z587 u16 16),(R (R (R (R Z5416 u20 20) u63 63) u84 84) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1660,Z6808,Z1660,Z1660⟩,⟨(R u49 Z2530 49),(R Z7688 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩,⟨⟨(R u78 Z815 78),(R (R Z5867 u63 63) u127 127),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R (R Z1939 u69 69) u97 97) u102 102),(R Z7117 u64 64),(R (R (R Z1939 u69 69) u97 97) u102 102),(R (R (R Z1939 u69 69) u97 97) u102 102)⟩,⟨(R u38 Z2742 38),(R Z7847 u64 64),(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3712⟩,⟨⟨(R (R Z1279 u17 17) u26 26),(R Z6272 u16 16),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2177,(R (R Z7342 u16 16) u64 64),Z2177,Z2177⟩,Z2893,(R (R Z4949 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R Z5306 u63 63) u127 127),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1506,(R Z6586 u94 94),Z1506,Z1506⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7572,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3186⟩,⟨⟨Z611,(R (R Z5704 u63 63) u127 127),Z611,Z611⟩,⟨(R (R Z1778 u97 97) u102 102),Z6840,(R (R Z1778 u97 97) u102 102),(R (R Z1778 u97 97) u102 102)⟩,⟨(R u49 Z2578 49),Z7752,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3498⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u87 87),(R Z5994 u94 94),(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨Z2025,(R (R Z7187 u16 16) u64 64),Z2025,Z2025⟩,Z2816,Z3769⟩,⟨⟨(R u90 Z1348 90),Z6360,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2224 43),(R (R Z7365 u16 16) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2982 90),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z5053 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1391,Z6420,Z1391,Z1391⟩,⟨(R u43 Z2245 43),(R Z7389 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3067⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5373 u20 20) u84 84),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u23 Z1580 23),Z6696,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7646,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3313 u127 127)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R Z5785 u63 63) u127 127),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1859,Z6869,Z1859,Z1859⟩,⟨(R Z2651 u20 20),(R Z7784 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3615⟩,⟨⟨(R u23 Z1151 23),Z6142,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u8 Z2058 8),(R Z7305 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2864 u64 64),Z3858⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5251,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1413,(R Z6458 u94 94),Z1413,Z1413⟩,⟨(R u107 Z2277 107),(R Z7452 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3096⟩,⟨⟨(R u107 Z545 107),(R (R Z5403 u20 20) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1626,(R Z6772 u16 16),Z1626,Z1626⟩,⟨(R u113 Z2508 113),(R Z7672 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨Z767,(R (R Z5846 u63 63) u127 127),Z767,Z767⟩,⟨Z1881,(R Z7062 u16 16),Z1881,Z1881⟩,⟨(R u49 Z2688 49),(R Z7816 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3671⟩,⟨⟨(R u23 Z1167 23),Z6226,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z7328 u16 16),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,Z2881,Z4927⟩⟩,⟨⟨⟨(R u23 Z320 23),Z5282,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u90 Z1455 90),(R Z6500 u94 94),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2320 109),(R Z7530 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3153 u127 127)⟩,⟨⟨(R Z591 u16 16),Z5661,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1670,Z6819,Z1670,Z1670⟩,⟨(R u113 Z2550 113),Z7706,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨(R Z828 u72 72),(R (R Z5872 u63 63) u127 127),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u38 (R Z1965 u6 6) 38),(R Z7142 u94 94),(R u38 (R Z1965 u6 6) 38),(R u38 (R Z1965 u6 6) 38)⟩,(R u86 Z2764 86),Z3733⟩,⟨⟨(R u90 Z1286 90),(R (R Z6292 u16 16) u64 64),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2201,(R Z7349 u16 16),Z2201,Z2201⟩,(R u113 Z2928 113),Z4993⟩⟩,⟨⟨⟨Z406,(R (R Z5352 u20 20) u84 84),Z406,Z406⟩,⟨(R Z1513 u94 94),(R Z6594 u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2358 109),Z7593,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3207 u94 94)⟩,⟨⟨Z615,(R (R Z5724 u63 63) u127 127),Z615,Z615⟩,⟨(R (R (R Z1782 u66 66) u97 97) u102 102),Z6844,(R (R (R Z1782 u66 66) u97 97) u102 102),(R (R (R Z1782 u66 66) u97 97) u102 102)⟩,⟨(R u113 Z2602 113),(R Z7758 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3553⟩,⟨⟨(R (R Z1067 u17 17) u22 22),Z6022,(R (R Z1067 u17 17) u22 22),(R (R Z1067 u17 17) u22 22)⟩,⟨Z2034,(R Z7237 u64 64),Z2034,Z2034⟩,(R Z2836 u87 87),Z3800⟩,⟨⟨(R (R u90 Z1355 90) u94 94),Z6376,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2228 107),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2988 90),(R (R Z5028 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5042,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1361,Z6396,Z1361,Z1361⟩,⟨(R u107 Z2234 107),(R Z7375 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2999⟩,⟨⟨(R u65 Z437 65),(R (R Z5361 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1523,Z6620,Z1523,Z1523⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7602 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3302⟩,⟨⟨(R u45 Z633 45),(R (R Z5751 u63 63) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1819 107),(R Z6850 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),(R Z7767 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩,⟨⟨(R u86 Z1125 86),Z6116,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2044,(R (R Z7264 u64 64) u94 94),Z2044,Z2044⟩,Z2841,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5197 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1397,Z6434,Z1397,Z1397⟩,⟨(R u43 Z2250 43),(R (R Z7394 u16 16) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u90 Z495 90),(R (R Z5379 u20 20) u84 84),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1599,(R Z6747 u64 64),Z1599,Z1599⟩,⟨Z2483,(R Z7653 u94 94),Z2483,Z2483⟩,Z3318⟩,⟨⟨Z724,Z5804,Z724,Z724⟩,⟨Z1867,(R Z6877 u64 64),Z1867,Z1867⟩,⟨Z2662,(R (R Z7790 u64 64) u94 94),Z2662,Z2662⟩,Z3620⟩,⟨⟨(R u23 Z1156 23),Z6160,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u38 (R u8 Z2064 8) 38),(R (R Z7311 u16 16) u94 94),(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,Z2869,Z3863⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),Z5258,(R (R (R Z190 u66 66) u72 72) u84 84),(R (R (R Z190 u66 66) u72 72) u84 84)⟩,⟨(R (R Z1434 u20 20) u26 26),Z6470,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 Z2301 45),(R Z7467 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3102⟩,⟨⟨(R u107 Z556 107),(R (R Z5408 u20 20) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6777 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2522,Z7678,Z2522,Z2522⟩,Z3399⟩,⟨⟨Z776,Z5858,Z776,Z776⟩,⟨Z1886,(R (R Z7067 u16 16) u64 64),Z1886,Z1886⟩,⟨(R u113 Z2718 113),Z7834,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3683⟩,⟨⟨(R u8 Z1221 8),(R Z6246 u16 16),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7335 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2886,(R (R Z4940 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),(R (R Z5297 u63 63) u127 127),(R (R (R Z350 u69 69) u72 72) u87 87),(R (R (R Z350 u69 69) u72 72) u87 87)⟩,⟨Z1468,Z6554,Z1468,Z1468⟩,⟨(R u109 Z2325 109),(R Z7535 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3178⟩,⟨⟨Z602,(R (R Z5692 u63 63) u127 127),Z602,Z602⟩,⟨(R Z1675 u94 94),(R Z6828 u64 64),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2555 113),(R Z7737 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3467⟩,⟨⟨(R (R (R Z908 u17 17) u22 22) u26 26),Z5980,(R (R (R Z908 u17 17) u22 22) u26 26),(R (R (R Z908 u17 17) u22 22) u26 26)⟩,⟨Z1996,(R Z7162 u64 64),Z1996,Z1996⟩,(R Z2781 u102 102),Z3759⟩,⟨⟨(R u90 Z1335 90),Z6334,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2206,(R Z7357 u16 16),Z2206,Z2206⟩,Z2946,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5046 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1383,Z6404,Z1383,Z1383⟩,⟨(R u107 Z2238 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z459,(R (R Z5366 u20 20) u84 84),Z459,Z459⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z6650 u64 64),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7612,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3306⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5759,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1837,(R (R Z6855 u64 64) u94 94),Z1837,Z1837⟩,⟨Z2626,(R Z7776 u94 94),Z2626,Z2626⟩,Z3589⟩,⟨⟨(R u86 (R u70 Z1133 70) 86),Z6124,(R u86 (R u70 Z1133 70) 86),(R u86 (R u70 Z1133 70) 86)⟩,⟨Z2049,(R Z7294 u16 16),Z2049,Z2049⟩,Z2847,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5202 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1404,Z6442,Z1404,Z1404⟩,⟨(R u107 Z2270 107),(R Z7402 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3083⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5385 u20 20) u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1619 u87 87),(R Z6765 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2490 49),(R Z7657 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨(R Z749 u16 16),(R (R Z5815 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1874,(R Z7054 u16 16),Z1874,Z1874⟩,⟨(R Z2676 u84 84),(R (R Z7795 u64 64) u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3642⟩,⟨⟨(R u23 Z1160 23),Z6180,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u8 Z2068 8),(R (R Z7319 u16 16) u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2874,Z3874⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5266,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1442 90),Z6480,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2312 45),(R Z7488 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3111 45)⟩,⟨⟨Z568,(R (R Z5413 u20 20) u84 84),Z568,Z568⟩,⟨Z1657,Z6796,Z1657,Z1657⟩,⟨(R u49 Z2527 49),(R Z7684 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3417⟩,⟨⟨Z809,(R (R Z5862 u63 63) u127 127),Z809,Z809⟩,⟨Z1890,Z7108,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z7841 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3707⟩,⟨⟨(R (R Z1275 u17 17) u26 26),(R (R Z6260 u16 16) u94 94),(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨Z2155,(R Z7339 u16 16),Z2155,Z2155⟩,Z2890,(R (R Z4946 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 Z363 8),Z5301,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1490,(R Z6574 u94 94),Z1490,Z1490⟩,⟨(R u45 Z2330 45),(R Z7545 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z608,Z5699,Z608,Z608⟩,⟨(R u38 Z1749 38),Z6833,(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨Z2575,Z7744,Z2575,Z2575⟩,Z3493⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5990,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z2020,(R Z7180 u16 16),Z2020,Z2020⟩,(R u23 Z2797 23),Z3763⟩,⟨⟨(R u90 Z1342 90),Z6352,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2218 43),(R (R Z7362 u16 16) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2973,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5050 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1388,(R Z6414 u94 94),Z1388,Z1388⟩,⟨Z2242,(R Z7386 u16 16),Z2242,Z2242⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z5370 u20 20) u84 84),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1575,(R Z6686 u64 64),Z1575,Z1575⟩,⟨(R Z2457 u16 16),(R Z7643 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3310⟩,⟨⟨(R u109 Z663 109),(R (R Z5778 u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1853,(R Z6862 u64 64),Z1853,Z1853⟩,⟨Z2642,(R (R Z7781 u64 64) u94 94),Z2642,Z2642⟩,Z3602⟩,⟨⟨(R (R u86 Z1143 86) u94 94),(R Z6134 u94 94),(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨(R u38 (R u8 Z2053 8) 38),(R Z7299 u16 16),(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,Z2856,Z3848⟩⟩,⟨⟨⟨Z139,(R (R Z5206 u20 20) u84 84),Z139,Z139⟩,⟨Z1410,Z6450,Z1410,Z1410⟩,⟨(R u107 Z2274 107),(R Z7433 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3093⟩,⟨⟨(R u43 Z525 43),(R (R Z5400 u20 20) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6769 u16 16),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7666 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3335⟩,⟨⟨Z756,(R (R Z5842 u63 63) u127 127),Z756,Z756⟩,⟨Z1878,(R Z7058 u16 16),Z1878,Z1878⟩,⟨(R Z2680 u84 84),Z7803,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3653⟩,⟨⟨(R u23 Z1164 23),(R Z6198 u94 94),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2083,(R (R Z7323 u16 16) u94 94),Z2083,Z2083⟩,Z2878,Z3879⟩⟩,⟨⟨⟨(R u23 (R u8 Z308 8) 23),Z5274,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1449,(R Z6490 u64 64),Z1449,Z1449⟩,⟨(R u109 Z2316 109),(R Z7503 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z588 u16 16),(R (R (R (R Z5417 u20 20) u63 63) u84 84) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1661,(R Z6809 u94 94),Z1661,Z1661⟩,⟨(R u49 Z2531 49),Z7689,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩,⟨⟨(R u78 Z816 78),(R (R Z5868 u63 63) u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u38 Z1949 38),(R Z7136 u64 64),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u38 Z2748 38),(R Z7848 u64 64),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3713⟩,⟨⟨(R u90 Z1281 90),(R Z6274 u16 16),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2178,(R (R Z7344 u16 16) u94 94),Z2178,Z2178⟩,(R u49 Z2902 49),(R (R Z4950 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R Z5309 u63 63) u127 127),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1507,(R Z6588 u94 94),Z1507,Z1507⟩,⟨(R u45 Z2335 45),(R Z7577 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3189⟩,⟨⟨Z612,(R (R Z5706 u63 63) u127 127),Z612,Z612⟩,⟨(R (R (R Z1779 u66 66) u97 97) u102 102),Z6841,(R (R (R Z1779 u66 66) u97 97) u102 102),(R (R (R Z1779 u66 66) u97 97) u102 102)⟩,⟨(R u49 Z2579 49),(R Z7753 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3500⟩,⟨⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R Z5996 u94 94),(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨Z2026,(R Z7206 u94 94),Z2026,Z2026⟩,Z2819,Z3773⟩,⟨⟨(R u90 Z1349 90),(R Z6366 u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2225 43),(R (R Z7366 u16 16) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2983,(R (R Z5020 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5054,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1392,Z6422,Z1392,Z1392⟩,⟨(R u43 Z2246 43),(R Z7390 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z486 78),(R (R Z5375 u20 20) u84 84),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u23 Z1583 23),(R Z6732 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨Z2478,Z7648,Z2478,Z2478⟩,(R Z3314 u127 127)⟩,⟨⟨(R u78 Z710 78),(R (R Z5787 u63 63) u127 127),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1862,Z6870,Z1862,Z1862⟩,⟨(R Z2652 u20 20),(R Z7785 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3616⟩,⟨⟨(R u23 Z1152 23),Z6148,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u38 Z2060 38),(R (R Z7306 u16 16) u64 64),(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R Z2865 u64 64),Z3859⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5252,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1419,(R Z6460 u94 94),Z1419,Z1419⟩,⟨(R u107 Z2278 107),(R Z7455 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3097⟩,⟨⟨(R u107 Z547 107),(R (R Z5404 u20 20) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1627,(R Z6773 u16 16),Z1627,Z1627⟩,⟨(R u113 Z2511 113),Z7673,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3392⟩,⟨⟨Z772,(R (R Z5851 u63 63) u127 127),Z772,Z772⟩,⟨Z1882,(R Z7063 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2708 113),Z7819,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3672⟩,⟨⟨Z1201,(R Z6230 u64 64),Z1201,Z1201⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z7329 u16 16),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,Z2882,Z4932⟩⟩,⟨⟨⟨Z344,Z5283,Z344,Z344⟩,⟨Z1458,Z6518,Z1458,Z1458⟩,⟨(R u109 Z2321 109),(R Z7531 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3158⟩,⟨⟨Z593,(R (R Z5662 u63 63) u127 127),Z593,Z593⟩,⟨Z1671,(R Z6820 u94 94),Z1671,Z1671⟩,⟨(R u113 Z2551 113),(R Z7711 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩,⟨⟨Z883,Z5960,Z883,Z883⟩,⟨(R u38 (R Z1966 u6 6) 38),(R (R Z7144 u64 64) u94 94),(R u38 (R Z1966 u6 6) 38),(R u38 (R Z1966 u6 6) 38)⟩,(R u86 Z2769 86),Z3735⟩,⟨⟨(R u90 Z1287 90),Z6298,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2202,(R (R Z7352 u16 16) u64 64),Z2202,Z2202⟩,(R u113 Z2930 113),Z4995⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5353 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1514 u94 94),(R (R Z6597 u64 64) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7596 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3208 u94 94)⟩,⟨⟨Z616,(R (R Z5737 u63 63) u127 127),Z616,Z616⟩,⟨(R u43 Z1789 43),Z6845,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z7759,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3557⟩,⟨⟨(R u86 Z1077 86),(R Z6026 u64 64),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2035,Z7253,Z2035,Z2035⟩,(R (R Z2837 u87 87) u127 127),Z3811⟩,⟨⟨(R (R u90 Z1356 90) u94 94),Z6380,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2229 107),(R Z7371 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2990 90),Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5043,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1362,(R Z6398 u64 64),Z1362,Z1362⟩,⟨(R u107 Z2235 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5362 u20 20) u63 63) u84 84) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z6628 u64 64),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7604 u64 64) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3303⟩,⟨⟨(R u45 Z634 45),(R (R Z5752 u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1827 107),(R Z6851 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),(R Z7768 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3581⟩,⟨⟨(R u86 (R u70 Z1127 70) 86),Z6118,(R u86 (R u70 Z1127 70) 86),(R u86 (R u70 Z1127 70) 86)⟩,⟨Z2046,Z7272,Z2046,Z2046⟩,Z2843,Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5198 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1398,Z6436,Z1398,Z1398⟩,⟨(R u43 Z2251 43),(R Z7395 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3079⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z5380 u20 20) u84 84),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1601,Z6754,Z1601,Z1601⟩,⟨Z2484,(R Z7654 u94 94),Z2484,Z2484⟩,Z3321⟩,⟨⟨(R Z746 u16 16),(R (R Z5806 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1869,(R Z6880 u64 64),Z1869,Z1869⟩,⟨Z2666,(R Z7791 u94 94),Z2666,Z2666⟩,Z3637⟩,⟨⟨(R u23 Z1157 23),Z6162,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u38 (R u8 Z2065 8) 38),(R Z7312 u16 16),(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,Z2871,Z3866⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),Z5262,(R (R (R Z193 u66 66) u72 72) u84 84),(R (R (R Z193 u66 66) u72 72) u84 84)⟩,⟨(R (R Z1435 u20 20) u26 26),Z6474,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2309 45),Z7468,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3103⟩,⟨⟨(R u107 Z557 107),(R (R Z5409 u20 20) u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6778 u16 16) u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z7679,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3412⟩,⟨⟨(R u78 Z804 78),(R (R Z5859 u63 63) u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1887,(R Z7086 u94 94),Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z7836 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3684⟩,⟨⟨(R u86 Z1242 86),(R Z6248 u16 16),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7336 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2887,(R (R Z4941 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u87 87),Z5298,(R (R Z352 u69 69) u87 87),(R (R Z352 u69 69) u87 87)⟩,⟨Z1471,Z6558,Z1471,Z1471⟩,⟨(R u109 Z2326 109),(R Z7536 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z603,Z5693,Z603,Z603⟩,⟨(R Z1677 u94 94),Z6829,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2556 113),(R Z7739 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3488⟩,⟨⟨(R u90 (R u86 Z927 86) 90),Z5982,(R u90 (R u86 Z927 86) 90),(R u90 (R u86 Z927 86) 90)⟩,⟨Z2006,(R Z7166 u64 64),Z2006,Z2006⟩,Z2787,Z3760⟩,⟨⟨(R u90 Z1336 90),Z6342,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2212 43),(R Z7358 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2958,(R (R Z5001 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5047,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1384,Z6406,Z1384,Z1384⟩,⟨(R u107 Z2239 107),(R Z7383 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z463,(R (R Z5367 u20 20) u84 84),Z463,Z463⟩,⟨Z1572,(R Z6670 u64 64),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7633,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3307⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5760 u63 63) u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1847,Z6856,Z1847,Z1847⟩,⟨Z2628,(R Z7777 u94 94),Z2628,Z2628⟩,Z3598⟩,⟨⟨(R u86 Z1134 86),Z6128,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u38 Z2050 38),(R Z7295 u16 16),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2850,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5203 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1407,Z6444,Z1407,Z1407⟩,⟨(R u107 Z2271 107),(R Z7414 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3085⟩,⟨⟨Z512,(R (R Z5387 u20 20) u84 84),Z512,Z512⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6766 u16 16),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2495 49),(R Z7658 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3326⟩,⟨⟨Z750,(R (R Z5816 u63 63) u127 127),Z750,Z750⟩,⟨Z1875,(R Z7055 u16 16),Z1875,Z1875⟩,⟨(R Z2677 u84 84),Z7797,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3644⟩,⟨⟨(R u23 Z1161 23),Z6182,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u8 Z2069 8),(R Z7320 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2875,Z3875⟩⟩,⟨⟨⟨Z300,(R (R Z5267 u63 63) u127 127),Z300,Z300⟩,⟨(R u90 Z1443 90),Z6484,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2313 109),(R Z7492 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z579,(R (R (R (R Z5414 u20 20) u63 63) u84 84) u127 127),Z579,Z579⟩,⟨Z1658,(R Z6797 u94 94),Z1658,Z1658⟩,⟨(R u49 Z2528 49),(R Z7686 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3418⟩,⟨⟨Z810,(R (R Z5865 u63 63) u127 127),Z810,Z810⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z7109 u94 94),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2731,Z7843,Z2731,Z2731⟩,Z3708⟩,⟨⟨(R (R Z1276 u17 17) u26 26),(R Z6262 u16 16),(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨Z2175,(R Z7340 u16 16),Z2175,Z2175⟩,Z2891,(R (R Z4947 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 Z372 8),(R (R Z5302 u63 63) u127 127),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1503,(R Z6578 u94 94),Z1503,Z1503⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7568,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R Z3184 u64 64)⟩,⟨⟨Z609,Z5700,Z609,Z609⟩,⟨(R Z1755 u33 33),Z6834,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u49 Z2576 49),(R Z7747 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩,⟨⟨Z982,Z5991,Z982,Z982⟩,⟨Z2021,(R Z7182 u16 16),Z2021,Z2021⟩,(R u23 Z2806 23),Z3764⟩,⟨⟨(R u90 Z1343 90),Z6356,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2222 43),(R (R Z7363 u16 16) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2976 90),(R (R Z5011 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5051,Z88,Z88⟩,⟨Z1389,(R Z6416 u94 94),Z1389,Z1389⟩,⟨(R u43 Z2243 43),(R (R Z7387 u16 16) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3047 u127 127)⟩,⟨⟨(R Z483 u26 26),(R (R Z5371 u20 20) u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u23 Z1577 23),Z6690,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7644,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3311 u127 127)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5780,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1856,Z6863,Z1856,Z1856⟩,⟨Z2645,(R Z7782 u94 94),Z2645,Z2645⟩,Z3613⟩,⟨⟨(R u23 Z1149 23),(R Z6136 u94 94),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u8 Z2056 8),(R Z7301 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2859,Z3849⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5207 u20 20) u63 63) u84 84) u127 127),Z141,Z141⟩,⟨Z1411,Z6452,Z1411,Z1411⟩,⟨(R u107 Z2275 107),Z7449,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3094⟩,⟨⟨(R u43 Z531 43),(R (R Z5401 u20 20) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z6770 u16 16) u94 94),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2506 113),Z7667,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨Z758,Z5843,Z758,Z758⟩,⟨Z1879,(R (R Z7059 u16 16) u94 94),Z1879,Z1879⟩,⟨Z2681,(R Z7807 u64 64),Z2681,Z2681⟩,Z3654⟩,⟨⟨(R u23 Z1165 23),Z6218,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2092,(R Z7324 u16 16),Z2092,Z2092⟩,Z2879,Z3881⟩⟩,⟨⟨⟨(R u8 Z309 8),Z5275,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1451 90),(R Z6492 u64 64),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2317 109),(R Z7511 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z589,Z5653,Z589,Z589⟩,⟨Z1668,Z6810,Z1668,Z1668⟩,⟨(R u49 Z2532 49),Z7693,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3437⟩,⟨⟨(R u78 Z819 78),(R (R Z5870 u63 63) u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u38 Z1955 38),(R Z7139 u94 94),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u38 Z2751 38),(R Z7850 u64 64),(R u38 Z2751 38),(R u38 Z2751 38)⟩,Z3716⟩,⟨⟨(R u90 Z1283 90),(R Z6284 u16 16),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2195,(R Z7345 u16 16),Z2195,Z2195⟩,(R u113 Z2921 113),(R (R (R (R Z4951 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5311 u63 63) u127 127),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1509,(R Z6590 u94 94),Z1509,Z1509⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7587 u64 64),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3195⟩,⟨⟨Z613,(R (R Z5707 u63 63) u127 127),Z613,Z613⟩,⟨(R (R (R Z1780 u66 66) u97 97) u102 102),Z6842,(R (R (R Z1780 u66 66) u97 97) u102 102),(R (R (R Z1780 u66 66) u97 97) u102 102)⟩,⟨(R u49 Z2588 49),Z7755,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3517⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z6016,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z2029,(R Z7229 u94 94),Z2029,Z2029⟩,(R Z2834 u127 127),Z3793⟩,⟨⟨(R u90 Z1353 90),(R Z6368 u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2226 107),(R (R Z7367 u16 16) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2985 90),Z5022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z5055 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1393,Z6426,Z1393,Z1393⟩,⟨(R u43 Z2247 43),(R (R Z7391 u16 16) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u90 Z488 90),(R (R Z5376 u20 20) u84 84),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1584,Z6738,Z1584,Z1584⟩,⟨Z2480,Z7649,Z2480,Z2480⟩,(R Z3315 u127 127)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R Z5788 u63 63) u127 127),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1863,Z6871,Z1863,Z1863⟩,⟨(R Z2653 u20 20),(R (R Z7786 u64 64) u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3617⟩,⟨⟨(R u23 Z1153 23),Z6152,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u38 Z2061 38),(R Z7307 u16 16),(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R Z2866 u64 64),Z3860⟩⟩,⟨⟨⟨Z176,Z5255,Z176,Z176⟩,⟨Z1420,Z6464,Z1420,Z1420⟩,⟨Z2294,(R Z7457 u94 94),Z2294,Z2294⟩,Z3099⟩,⟨⟨(R u107 Z548 107),(R (R Z5405 u20 20) u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1630,(R Z6774 u16 16),Z1630,Z1630⟩,⟨(R u113 Z2512 113),Z7674,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3393⟩,⟨⟨Z773,(R (R Z5852 u63 63) u127 127),Z773,Z773⟩,⟨Z1883,(R Z7064 u16 16),Z1883,Z1883⟩,⟨(R u113 Z2712 113),(R Z7822 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3675⟩,⟨⟨(R u23 (R u8 Z1209 8) 23),(R Z6240 u16 16),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R Z2100 u72 72),(R (R Z7331 u16 16) u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2883,Z4933⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),(R (R Z5284 u63 63) u127 127),(R (R (R Z347 u69 69) u72 72) u87 87),(R (R (R Z347 u69 69) u72 72) u87 87)⟩,⟨(R Z1464 u84 84),Z6526,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u109 Z2322 109),(R Z7532 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3165⟩,⟨⟨Z596,(R (R Z5671 u63 63) u127 127),Z596,Z596⟩,⟨(R Z1672 u94 94),Z6822,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2552 113),(R Z7729 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩,⟨⟨(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),Z5974,(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u38 (R Z1967 u6 6) 38),(R Z7151 u64 64),(R u38 (R Z1967 u6 6) 38),(R u38 (R Z1967 u6 6) 38)⟩,(R u86 Z2773 86),Z3738⟩,⟨⟨(R u90 Z1290 90),Z6302,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2203,(R (R Z7353 u16 16) u94 94),Z2203,Z2203⟩,(R u113 Z2934 113),Z4996⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z5357 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1515 u94 94),(R (R Z6598 u64 64) u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2361 109),(R Z7599 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z617,(R (R Z5742 u63 63) u127 127),Z617,Z617⟩,⟨(R Z1807 u33 33),Z6846,(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u113 Z2604 113),(R Z7762 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3560⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u87 87),Z6102,(R (R (R Z1094 u69 69) u81 81) u87 87),(R (R (R Z1094 u69 69) u81 81) u87 87)⟩,⟨Z2038,(R Z7256 u64 64),Z2038,Z2038⟩,(R (R Z2838 u87 87) u127 127),Z3813⟩,⟨⟨(R (R u90 Z1358 90) u94 94),Z6382,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2230 107),(R Z7372 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2991 90),Z5039⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24759 ok24759)
